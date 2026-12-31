#!/usr/bin/env python3
# /// script
# requires-python = ">=3.9"
# dependencies = [
#   "requests",
#   "feedgen",
# ]
# ///

"""job2rss: daily job feeds.

    uv run job2rss.py   # writes docs/{ml,crypto,quant,remote}.xml, updates state.json

ml.xml    ML/search/data roles from Ashby/Greenhouse/Lever boards (companies.txt),
          Apple, HN "Who is hiring?", nlppeople and Built In (SF + remote ML / data science
          lists). Only Bay Area, US/global remote and
          Greater China jobs (onsite US outside the Bay is dropped); title is prefixed
          [Bay] / [Remote] / [China] and a role category, ordered by region then role.
crypto.xml engineering/data/research roles from crypto ATS boards (companies.txt),
          cryptocurrencyjobs.co, jobsincrypto.net and the hashtagweb3 sheet (deduped).
          Remote (US/global) > Bay > other US > China.
quant.xml jobs from kadoa-org/quant-jobs (89 quant firms) in the US, remote or China,
          prefixed [Remote|US|China] [roleCategory].
remote.xml every job from the job channels listed in greatghoul/remote-working (Telegram,
          V2EX, eleduck, remote boards, We Work Remotely, Remote OK) that is remote in the US, China or worldwide;
          no role filter. Prefixed [US] / [CN] / [Global] (or combinations).

state.json remembers every job already seen, so a job appears in the feed once,
dated by its posting date (or the day found, if undated), for FEED_DAYS (10) days.
"""

import html
import json
import math
import os
import re
import sys
import time
import xml.etree.ElementTree as ET
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime

import requests
from feedgen.feed import FeedGenerator

FEED_DAYS = 10
KEEP_DAYS = 30  # keep state for vanished jobs this long (rides out source outages)
STATE = "state.json"
UA = {"User-Agent": "Mozilla/5.0 (job2rss)"}

# --- filters (tuned to cv: staff MLE search/ranking, LLM, data platform, PhD stats) ---

ROLE = re.compile(
    r"machine learning|\bml\b|\bmle\b|\bai\b|artificial intelligence|\bnlp\b|\bllm|"
    r"deep learning|applied (ai|scien)|research (engineer|scientist)|data scien|"
    r"\bsearch|ranking|relevance|retrieval|recommend|recsys|personali[sz]|"
    r"query understanding|\bads\b|advertis|monetiz|discovery|\bfeeds?\b|homefeed|auction|bidding|"
    r"mlops|inference|model serving|data engineer|data platform|"
    r"data infra|ml infra|ai infra|analytics engineer|statistic|fraud|risk model",
    re.I,
)
# Leadership roles, dropped from the ml feed only (IC titles like Staff / Principal / Lead X Engineer stay).
LEADERSHIP = re.compile(
    r"manager|management|director|head of|\bhead\b|\bvp\b|vice president|president|chief|"
    r"officer|\bcto\b|\bceo\b|team lead|managing",
    re.I,
)
NOT_ROLE = re.compile(
    r"intern\b|internship|new grad|university grad|junior|\bsales|account (exec|manager)|"
    r"recruit|marketing|solutions? (engineer|architect|consultant)|customer|support|"
    r"legal|counsel|finance|accountant|go.to.market|\bgtm\b|partner(ship)? manager|"
    r"designer|product manager|program manager|executive assistant|writer|policy|"
    r"front.?end|android|\bios\b|mobile|\bux\b|\bui\b|user experience|ads? experience|"
    r"coordinator|ad ops|client|ads solutions|early career|tutor|temporary|revenue|operations|partnerships|product management|"
    r"business|regional director|strategist|evangelist|advocate|enablement|transformation|architect|"
    r"(outcomes|success|operations|business|community|deployment) (manager|lead)",
    re.I,
)

CRYPTO_ROLE = re.compile(
    ROLE.pattern + r"|engineer|developer|\bdata\b|quant|research|scientist|protocol|"
    r"smart contract|solidity|rust|backend|infrastructure",
    re.I,
)

BAY = re.compile(
    r"san francisco|bay area|palo alto|mountain view|sunnyvale|san jose|menlo park|"
    r"redwood city|santa clara|cupertino|san mateo|oakland|berkeley|foster city|"
    r"burlingame|emeryville|san bruno|milpitas|los gatos|fremont|\bsf\b",
    re.I,
)
CHINA = re.compile(
    r"china|shanghai|beijing|shenzhen|hangzhou|guangzhou|chengdu|suzhou|nanjing|wuhan|"
    r"hong kong|macau|macao",
    re.I,
)
US = re.compile(
    r"\bus\b|\busa\b|united states|u\.s\.|americas|north america|anywhere(?! in)|worldwide|global",
    re.I,
)
NON_US = re.compile(
    r"canada|toronto|vancouver|\buk\b|united kingdom|london|europe|emea|germany|berlin|"
    r"france|paris|india|ireland|dublin|netherlands|amsterdam|spain|poland|brazil|latam|"
    r"mexico|israel|switzerland|zurich|asia|apac|singapore|japan|tokyo|korea|seoul|"
    r"taiwan|taipei|australia|sydney|melbourne|new zealand|auckland|"
    r"china|shanghai|beijing|shenzhen|hong kong|macau|aisa|dubai|uae|tel aviv|"
    r"uruguay|montevideo|argentina|colombia|vietnam|ho chi minh|hanoi|philippines|manila|"
    r"malaysia|armenia|yerevan|bulgaria|sofia|hungary|budapest|romania|portugal|lisbon",
    re.I,
)


# Onsite US locations (Bay Area is matched separately by BAY).
US_ONSITE = re.compile(
    r"united states|\busa\b|\bu\.s\.|\bus\b|new york|\bnyc\b|chicago|boston|seattle|bellevue|"
    r"austin|dallas|houston|miami|los angeles|san diego|santa monica|irvine|newport beach|"
    r"philadelphia|bala cynwyd|radnor|baltimore|owings mills|washington|greenwich|stamford|"
    r"norwalk|westport|white plains|jersey city|princeton|florham park|east setauket|"
    r"west palm beach|jupiter|wilmington|denver|boulder|colorado springs|atlanta|wayzata|"
    r"pittsburgh|portland|salt lake|phoenix|raleigh|minneapolis|detroit|nashville|"
    r"massachusetts|new jersey|connecticut|california|texas|florida|illinois|"
    r",\s*(?:AL|AK|AZ|AR|CA|CO|CT|DE|FL|GA|HI|ID|IN|IA|KS|KY|LA|ME|MD|MA|MI|MN|MS|MO|"
    r"MT|NE|NV|NH|NJ|NM|NY|NC|ND|OH|OK|OR|PA|RI|SC|SD|TN|TX|UT|VT|VA|WA|WV|WI|WY|DC)\b",
    re.I,
)


def places(where, remote=False):
    """Which allowed location kinds a job matches: Bay, US (onsite, incl. Bay), Remote, China.

    Remote = remote job open to the US (or global); a China-only remote job counts as China.
    """
    found = set()
    if BAY.search(where):
        found |= {"Bay", "US"}
    if US_ONSITE.search(where):
        found.add("US")
    if CHINA.search(where):
        found.add("China")
    if (remote or re.search(r"remote", where, re.I)) and (
        US.search(where) or not NON_US.search(where)
    ):
        found.add("Remote")
    return found


def place_picker(order):
    """Tag by the first kind in `order` the job matches; kinds not listed are dropped."""
    def pick(where, remote=False):
        found = places(where, remote)
        return next((kind for kind in order if kind in found), None)
    return pick


# HighPayCN.xml: Chinese titles. Same idea as ROLE / NOT_ROLE + LEADERSHIP, in one regex.
CN_ROLE = re.compile(
    r"^(?!.*(?:实习|校招|校园|应届|届|管培|产品经理|运营|销售|商务|市场营销|设计师|美术|招聘|法务|财务|"
    r"测试(开发)?工程师|前端|客户端|iOS|Android|安卓|标注员|策划|嵌入式|运维|主管|总监|负责人|经理|leader|BP\b))"
    r".*(?:" + ROLE.pattern + r"|算法|机器学习|深度学习|大模型|自然语言|多模态|人工智能|数据科学|数据挖掘|"
    r"推荐|搜索|广告|排序|召回|研究员|科学家|(?<![a-z])(?:AI|ML|LLM|NLP|AGI|AIGC)(?![a-z]))",  # \b fails next to 汉字
    re.I,
)
CN_FOREIGN = re.compile(
    r"新加坡|美国|日本|东京|韩国|首尔|英国|伦敦|德国|法国|巴黎|澳大利亚|悉尼|加拿大|印度|巴西|墨西哥|阿联酋|"
    r"迪拜|沙特|利雅得|马来西亚|吉隆坡|印尼|雅加达|泰国|曼谷|越南|菲律宾|荷兰|爱尔兰|西班牙|波兰|土耳其|"
    r"以色列|硅谷|圣何塞|西雅图|洛杉矶|旧金山|纽约|海外",
)


def cn_city(where, remote=False):
    """HighPayCN tag: first mainland / HK city of the job (e.g. 北京); jobs only abroad are dropped."""
    cities = [c for c in re.split(r"[、,，;|/]+\s*", where) if c.strip()]
    if not cities:
        return "China"
    home = [c.strip() for c in cities if not (CN_FOREIGN.search(c) or BAY.search(c) or US_ONSITE.search(c)
                                            or NON_US.search(c) and not CHINA.search(c))]
    return home[0].removesuffix("市") if home else None


# Allowed locations: US, remote (US/China), China. ML is stricter: onsite only in the Bay Area.
region = place_picker(["Bay", "Remote", "China"])  # ml
crypto_region = place_picker(["Remote", "Bay", "US", "China"])
quant_region = place_picker(["Remote", "US", "China"])


# Role category by preference: Search/Rec/Ads > ML/NLP > LLM (applied) > Data/SWE > Infra
# > Research (pre/post-training, RL, researcher roles: kept, but shown last).
# Checked in list order; anything unmatched (plain SWE) falls back to Data/SWE.
CATEGORIES = [
    ("Search/Rec/Ads", re.compile(
        r"\bsearch|ranking|relevance|retrieval|recommend|recsys|personali[sz]|query understanding|"
        r"\bads\b|advertis|monetiz|discovery|\bfeeds?\b|homefeed|auction|bidding|matching", re.I)),
    ("Research", re.compile(
        r"post.?training|pre.?training|fine.?tun|\brl\b|reinforcement|foundation model|"
        r"researcher|research (engineer|scientist)|evals?\b|"
        r"alignment|interpretability", re.I)),
    ("ML", re.compile(
        r"machine learning|\bml\b|\bmle\b|\bnlp\b|natural language|applied scien|"
        r"data scien|statistic|fraud|deep learning|computer vision", re.I)),
    ("LLM", re.compile(r"\bllm|\bai\b|genai|generative|agent", re.I)),
    ("Data/SWE", re.compile(r"data (engineer|platform|infra)|analytics engineer|\betl\b|pipeline", re.I)),
    ("Infra", re.compile(
        r"infra|inference|serving|mlops|\bgpu|distributed|\bsre\b|devops|reliability|"
        r"security|network|kernel|compiler|cloud|platform", re.I)),
]
CAT_RANK = {"Search/Rec/Ads": 0, "ML": 1, "LLM": 2, "Data/SWE": 3, "Infra": 4, "Research": 5}

# CV keywords scored against title + job description: (label, weight, regex). ★ in the cv = 2, else 1.
# (?-i:...) marks case-sensitive acronyms.
SKILLS = [(label, w, re.compile(rx, re.I)) for label, w, rx in [
    # Search / Ranking / Recommendation
    ("Search Ranking", 2, r"search ranking|ranking (model|system|algorithm)s?|learning.to.rank|排序|精排|粗排|重排"),
    ("Relevance", 2, r"relevan(ce|cy)|相关性"),
    ("Query Understanding", 2, r"query understanding|query (intent|rewrit|expansion)|query ?理解|意图识别|query ?改写"),
    ("Semantic Retrieval", 2, r"semantic (retrieval|search)|语义(检索|搜索)"),
    ("Information Retrieval", 2, r"information retrieval|信息检索|召回"),
    ("Product Search", 2, r"product search|商品搜索|电商搜索"),
    ("Vector Search", 2, r"vector (search|database|db|index)|\bANN\b|approximate nearest|向量(检索|数据库)"),
    ("Dense Retrieval", 2, r"dense retrieval"),
    ("Hybrid Retrieval", 2, r"hybrid (retrieval|search)"),
    ("Cross-encoder", 2, r"cross.?encoder"),
    ("Dual-encoder", 2, r"(dual|two|bi).?(encoder|tower)"),
    ("Personalization", 2, r"personali[sz]|个性化"),
    ("Recommendation Systems", 1, r"recommend(ation|er) (system|engine|model)|recommenders?\b|recsys|推荐(系统|算法|模型)"),
    ("p13n", 1, r"\bp13n\b"),
    ("Cold-Start", 1, r"cold.?start|冷启动"),
    ("CTR/Conversion Prediction", 1, r"(?-i:\bCTR\b)|click.?through|conversion (rate )?predict|\bCVR\b|点击率|转化率预估"),
    ("Multi-Task Learning", 1, r"multi.?task|多任务|多目标"),
    ("Uplift Modeling", 1, r"uplift"),
    ("Ad Relevance", 1, r"ads? relevance"),
    ("Bidding", 1, r"\bbidding|auto.?bid|出价|竞价"),
    ("Entity Resolution", 1, r"entity (resolution|matching|linking)"),
    ("Knowledge Graph", 1, r"knowledge graph|知识图谱"),
    ("Item Understanding", 1, r"item understanding"),
    ("Diversity-aware Ranking", 1, r"diversity.{0,30}(rank|recommend|retriev|result)|(rank|recommend)\w*.{0,30}diversity|多样性"),
    # LLM / GenAI / Agents
    ("LLM", 2, r"\bLLMs?\b|large language model|大模型|大语言模型"),
    ("RAG", 2, r"(?-i:\bRAG\b)|retrieval.augmented|检索增强"),
    ("LLM-as-a-judge", 2, r"llm.as.a.judge|llm.judge"),
    ("Prompting", 2, r"prompt(ing| engineering| design| tuning|s\b)|提示词"),
    ("Fine-tuning", 2, r"fine.?tun|微调|\bSFT\b"),
    ("Knowledge Distillation", 2, r"distillation|蒸馏"),
    ("Mixture of Experts", 1, r"mixture.of.experts|(?-i:\bMoE\b)|混合专家"),
    ("Golden Datasets", 1, r"golden (data|set)"),
    ("LLM-Assisted Labeling", 1, r"(llm|ai|model).assisted (label|annotat)|auto.?label"),
    # Multimodal / Models
    ("Transformer", 2, r"transformer"),
    ("Contrastive Learning", 2, r"contrastive|对比学习"),
    ("Embeddings", 2, r"embedding|向量表示"),
    ("Representation Learning", 2, r"representation learning|表征学习|表示学习"),
    ("Multimodal", 2, r"multi.?modal|多模态"),
    ("VLM", 1, r"\bVLMs?\b|vision.language|视觉语言"),
    ("Gemma", 1, r"\bgemma\b"),
    ("CLIP", 1, r"(?-i:\bCLIP\b)"),
    ("GNN", 1, r"\bGNNs?\b|graph neural|图神经网络"),
    # Infra / MLOps
    ("Low-latency Serving", 2, r"low.?latency|(model|online) serving|低延迟|在线推理"),
    ("Feature Pipelines", 2, r"feature (pipeline|store|engineering)|特征(工程|平台)"),
    ("Drift Detection", 2, r"drift|漂移"),
    # Statistics / Data Science
    ("NDCG", 2, r"\bNDCG\b"),
    ("Ph.D. Statistics", 2, r"ph\.?d\.?[^.]{0,40}statistic|statistic[^.]{0,40}ph\.?d|统计学?博士|博士[^。]{0,20}统计"),
    ("Statistical Modeling", 2, r"statistical model|统计建模"),
    ("Bayesian", 1, r"bayesian|贝叶斯"),
    ("Time-Series", 1, r"time.?series|forecasting|时间序列|时序预测"),
    ("Causal", 1, r"causal|因果"),
    ("LTV", 1, r"(?-i:\bLTV\b)|lifetime value|生命周期价值"),
    ("R", 1, r"(?-i:\bR\b)(?![&/-])"),
    # Safety / Fraud / Moderation
    ("Fraud Detection", 2, r"fraud|欺诈|反作弊"),
    ("Anomaly Detection", 2, r"anomal|异常检测"),
]]


def skill_score(text):
    """(score, [matched labels]) of the CV keywords found in text."""
    hits = [(label, w) for label, w, rx in SKILLS if rx.search(text)]
    return sum(w for _, w in hits), [label for label, _ in hits]


# Bag of words: TF-IDF cosine (0-100) of the text against the SKILLS labels as one document
# (★ words twice). Only breaks ties between equal ★ scores. IDF of the label words comes from
# 802 ML JDs (Dec 2026); any other word gets their median IDF, 6.3 (rank agreement with full TF-IDF 0.99).
BOW_IDF = {
    "ad": 4.02, "anomaly": 4.8, "bayesian": 5.9, "bidding": 5.05, "causal": 3.51, "clip": 7.69,
    "cold-start": 6.08, "contrastive": 6.59, "conversion": 4.25, "cross-encoder": 7.69, "ctr": 6.59,
    "datasets": 2.64, "dense": 5.61, "detection": 3.15, "distillation": 4.39, "diversity-aware": 7.69,
    "drift": 4.47, "dual-encoder": 6.59, "embeddings": 4.6, "entity": 4.29, "experts": 2.9, "feature": 2.81,
    "fine-tuning": 2.92, "fraud": 3.88, "gemma": 7.69, "gnn": 7.0, "golden": 5.05, "graph": 4.05,
    "hybrid": 2.41, "information": 1.47, "item": 7.0, "knowledge": 1.93, "labeling": 4.86, "learning": 1.45,
    "llm": 2.36, "llm-as-a-judge": 5.74, "llm-assisted": 6.59, "low-latency": 3.27, "ltv": 5.74,
    "mixture": 6.59, "modeling": 2.4, "multi-task": 5.74, "multimodal": 2.65, "ndcg": 7.69, "p13n": 7.69,
    "personalization": 4.05, "ph.d": 4.22, "pipelines": 1.99, "prediction": 4.1, "product": 1.32,
    "prompting": 4.6, "query": 3.84, "r": 3.74, "rag": 3.76, "ranking": 3.38, "recommendation": 3.58,
    "relevance": 4.22, "representation": 3.0, "resolution": 3.97, "retrieval": 2.84, "search": 2.93,
    "semantic": 4.05, "serving": 2.41, "statistical": 3.45, "statistics": 3.17, "systems": 1.12,
    "time-series": 5.39, "transformer": 4.69, "understanding": 1.89, "uplift": 6.08, "vector": 4.22,
    "vlm": 6.08,
}
BOW_STOP = set("a an and the of to in for with on at by or is are be as we you our your this that will from".split())


def bow_tokens(text):
    return [w for w in re.findall(r"[a-z][a-z0-9+#.-]*[a-z0-9+#]|[a-z]", text.lower()) if w not in BOW_STOP]


def bow_vector(counts):
    return {t: (1 + math.log(n)) * BOW_IDF.get(t, 6.3) for t, n in counts.items()}


BOW_QUERY = bow_vector(Counter(t for label, w, _ in SKILLS for t in bow_tokens(label) for _ in range(w)))


def bow_score(text):
    doc = bow_vector(Counter(bow_tokens(text)))
    norm = math.sqrt(sum(v * v for v in doc.values()) * sum(v * v for v in BOW_QUERY.values()))
    return round(100 * sum(v * doc.get(t, 0) for t, v in BOW_QUERY.items()) / norm, 1) if norm else 0.0


def category(title):
    """title is the stored item title '[Region] Company — Role (where)'; classify the role part."""
    role = re.sub(r"\s*\([^()]*\)$", "", title.split(" — ", 1)[-1])
    return next((name for name, rx in CATEGORIES if rx.search(role)), "Data/SWE")


# Order of tags within a day, per feed.
RANK = {
    "ml": {"[Bay]": 0, "[Remote]": 1, "[China]": 2},
    "crypto": {"[Remote]": 0, "[Bay]": 1, "[US]": 2, "[China]": 3},
}
RANK["HighPayUS"] = RANK["ml"]

# HighPayUS.xml = ml jobs (Bay / Remote) at the levels.fyi staff SWE top-50 pay companies (Dec 23, 2026).
HIGH_PAY = re.compile(
    r"(databricks|openai|ramp|anthropic|stripe|snowflake|linkedin|coupang|moloco|valon|plaid|"
    r"pinterest|snap|uber|notion|stubhub|netflix|meta|cloudkitchens|waymo|coreweave|roblox|"
    r"airbnb|dropbox|harvey|scale ?ai|figma|rippling|google|broadcom|reddit|datadog|tesla|nuro|"
    r"airtable|zoox|applovin|whatnot|bytedance|vercel|robinhood|coinbase|faire|brex|confluent|"
    r"credit ?karma|mongodb|houzz|apple|thumbtack)\b",
    re.I,
)


# --- sources: each yields dicts {guid, title, company, where, remote, date, extra} ---


def get(url, **kw):
    for attempt in range(3):
        if attempt:
            time.sleep(5 * attempt)
        try:
            r = requests.get(url, timeout=30, **{"headers": UA, **kw})
            if r.ok:
                return r
        except requests.RequestException as error:
            r = error
    raise RuntimeError(f"GET {url} failed: {r}")


def ashby(slug):
    data = get(f"https://api.ashbyhq.com/posting-api/job-board/{slug}?includeCompensation=true").json()
    for j in data.get("jobs", []):
        if not j.get("isListed", True):
            continue
        locs = [j.get("location") or ""] + [s.get("location", "") for s in j.get("secondaryLocations") or []]
        yield dict(
            guid=j["jobUrl"], title=j["title"], company=slug,
            where=" | ".join(filter(None, locs)), remote=bool(j.get("isRemote")),
            date=(j.get("publishedAt") or "")[:10],
            extra=((j.get("compensation") or {}).get("compensationTierSummary") or ""),
            text=j.get("descriptionPlain") or "",
        )


def greenhouse(slug):
    data = get(f"https://boards-api.greenhouse.io/v1/boards/{slug}/jobs?content=true").json()
    for j in data.get("jobs", []):
        yield dict(
            guid=j["absolute_url"], title=j["title"], company=j.get("company_name") or slug,
            where=(j.get("location") or {}).get("name", ""), remote=False,
            date=(j.get("first_published") or j.get("updated_at") or "")[:10], extra="",
            text=strip_html(html.unescape(j.get("content") or "")),
        )


def lever(slug):
    for j in get(f"https://api.lever.co/v0/postings/{slug}?mode=json").json():
        cat = j.get("categories") or {}
        locs = cat.get("allLocations") or [cat.get("location") or ""]
        yield dict(
            guid=j["hostedUrl"], title=j["text"], company=slug,
            where=" | ".join(filter(None, locs)), remote=j.get("workplaceType") == "remote",
            date=datetime.fromtimestamp(j["createdAt"] / 1000, timezone.utc).strftime("%Y-%m-%d"),
            extra=cat.get("team") or "",
            text=" ".join([j.get("descriptionPlain") or "", j.get("additionalPlain") or ""]
                          + [strip_html(x.get("content") or "") for x in j.get("lists") or []]),
        )


def hn():
    """Top-level comments of the latest 'Ask HN: Who is hiring?' thread."""
    hits = get("https://hn.algolia.com/api/v1/search_by_date",
               params={"tags": "story,author_whoishiring", "hitsPerPage": 5}).json()["hits"]
    story = next(h for h in hits if "who is hiring" in h["title"].lower())
    thread = get(f"https://hn.algolia.com/api/v1/items/{story['objectID']}").json()
    for c in thread.get("children", []):
        text = c.get("text") or ""
        first = html.unescape(re.sub(r"<[^>]+>", "", re.split(r"<p>", text)[0]))
        first = " ".join(first.split("\n")[0].split())
        if not first:
            continue
        company = first.split("|")[0].strip()[:60]
        yield dict(
            guid=f"https://news.ycombinator.com/item?id={c['id']}", title=first[:160],
            company=company, where=first, remote=False,
            date=datetime.fromtimestamp(c["created_at_i"], timezone.utc).strftime("%Y-%m-%d"),
            extra=html.unescape(re.sub(r"<[^>]+>", " ", text))[:1500],
        )


NLP_CATEGORIES = ["AI and LLM Engineers", "Machine Learning Engineers",
                  "Data Scientists", "AI Researchers and Scientists"]


def nlppeople(seen):
    """List pages -> job URLs; fetch JSON-LD only for jobs not seen before."""
    for cat in NLP_CATEGORIES:
        page = get("https://nlppeople.com/jobs", params={"category": cat, "page": 1}).text
        for path in sorted(set(re.findall(r'href="(/jobs/[^"?#]+)"', page))):
            url = "https://nlppeople.com" + path
            if url in seen:
                yield dict(guid=url)  # still listed; keep state alive
                continue
            time.sleep(1)
            m = re.search(r'<script type="application/ld\+json">(.*?)</script>', get(url).text, re.S)
            if not m:
                continue
            d = json.loads(m.group(1))
            addr = ((d.get("jobLocation") or {}).get("address") or {})
            yield dict(
                guid=url, title=d.get("title", ""),
                company=(d.get("hiringOrganization") or {}).get("name", ""),
                where=f"{addr.get('addressLocality', '')}, {addr.get('addressCountry', '')}",
                remote=d.get("jobLocationType") == "TELECOMMUTE",
                date=(d.get("datePosted") or "")[:10], extra=cat,
                text=strip_html(d.get("description") or ""),
            )


ANTI = "https://www.theantijobboard.com"


def antijobs(seen, days=2):
    """anti.jobs (The Anti Job Board, ~150k startup jobs): sitemaps -> job pages updated in the
    last `days` whose slug title passes the ml filters; JSON-LD of the page only for new ones."""
    cutoff = (datetime.now(timezone.utc) - timedelta(days=days)).date().isoformat()
    todo = []
    for part in "0123456789abcdef":
        for url, slug, mod in re.findall(r"<loc>(%s/startups/job/([a-z0-9-]+))</loc><lastmod>([\d-]{10})" % ANTI,
                                         get(f"{ANTI}/sitemaps/jobs/{part}.xml").text):
            if url in seen:
                yield dict(guid=url)  # still listed; keep state alive
                continue
            title = re.sub(r"-[0-9a-f]{12}$", "", slug).rsplit("-at-", 1)[0].replace("-", " ")
            if mod >= cutoff and ROLE.search(title) and not NOT_ROLE.search(title) and not LEADERSHIP.search(title):
                todo.append(url)
    with ThreadPoolExecutor(8) as pool:  # a few hundred pages a day
        yield from filter(None, pool.map(jobposting_page, todo))


def jobspresso(seen, days=2):
    """jobspresso.co (remote jobs, ~100 a day; its RSS keeps only the latest 10): sitemaps ->
    job pages updated in the last `days` whose slug (title + company) passes the ml filters."""
    cutoff = (datetime.now(timezone.utc) - timedelta(days=days)).date().isoformat()
    todo = []
    for sitemap in re.findall(r"<loc>(https://jobspresso\.co/job_listing-sitemap\d*\.xml)",
                              get("https://jobspresso.co/sitemap_index.xml").text):
        for url, slug, mod in re.findall(r"<loc>(https://jobspresso\.co/job/([a-z0-9-]+)/)</loc>\s*<lastmod>([\d-]{10})",
                                         get(sitemap).text):
            if url in seen:
                yield dict(guid=url)  # still listed; keep state alive
                continue
            title = slug.replace("-", " ")
            if mod >= cutoff and ROLE.search(title) and not NOT_ROLE.search(title) and not LEADERSHIP.search(title):
                todo.append(url)
    with ThreadPoolExecutor(4) as pool:
        yield from filter(None, pool.map(jobposting_page, todo))


def jobposting_page(url):
    """Job dict from the schema.org JobPosting in a job page (anti.jobs, jobspresso)."""
    try:
        d = next(x for b in re.findall(r"<script[^>]*application/ld\+json[^>]*>(.*?)</script>", get(url).text, re.S)
                 for x in json.loads(b).get("@graph", [json.loads(b)]) if x.get("@type") == "JobPosting")
    except Exception as error:  # one broken page should not fail the source
        print(f"jobposting {url}: {error}", file=sys.stderr)
        return None
    places = d.get("jobLocation") or []
    addresses = (x.get("address") or {} for x in (places if isinstance(places, list) else [places]))
    where = " | ".join(", ".join(filter(None, [a.get("addressLocality"), a.get("addressRegion"),
                                               a.get("addressCountry")])) for a in addresses)
    if not where:  # remote postings name the countries applicants may live in instead
        allowed = d.get("applicantLocationRequirements") or []
        where = " | ".join(x.get("name", "") for x in (allowed if isinstance(allowed, list) else [allowed]))
    return dict(
        guid=url, title=html.unescape(d.get("title", "")),
        company=html.unescape((d.get("hiringOrganization") or {}).get("name", "")), where=where,
        remote=d.get("jobLocationType") == "TELECOMMUTE",
        date=(d.get("datePosted") or "")[:10], extra="", text=strip_html(d.get("description") or ""),
    )


GETRO_QUERIES = ["machine learning", "data scientist", "applied scientist", "search", "ranking",
                 "recommendation", "llm", "ai engineer", "data engineer"]


def getro(network):
    """VC portfolio job board on Getro (network id: props.pageProps.network.id in the board page's
    __NEXT_DATA__). Search results are newest first: page each query until jobs are FEED_DAYS old."""
    cutoff = time.time() - FEED_DAYS * 86400
    for q in GETRO_QUERIES:
        for page in range(50):
            jobs = getro_page(network, q, page)
            for j in jobs:
                if int(j["created_at"]) >= cutoff:
                    yield dict(
                        guid=j["url"], title=j["title"], company=(j.get("organization") or {}).get("name", ""),
                        where=" | ".join(j.get("locations") or []), remote=j.get("work_mode") == "remote",
                        date=datetime.fromtimestamp(int(j["created_at"]), timezone.utc).strftime("%Y-%m-%d"),
                        extra="",
                    )
            if len(jobs) < 20 or int(jobs[-1]["created_at"]) < cutoff:
                break


def getro_page(network, query, page):
    """One page of 20; paced and retried, as Getro drops the connection on bursts."""
    for attempt in range(4):
        time.sleep(1 + 10 * attempt)
        try:
            r = requests.post(f"https://api.getro.com/api/v2/collections/{network}/search/jobs",
                              json={"hitsPerPage": 20, "page": page, "filters": "", "query": query},
                              headers={**BROWSER_UA, "Accept": "application/json"}, timeout=30)
            r.raise_for_status()  # 406 with a non-browser User-Agent
            return r.json()["results"]["jobs"]
        except requests.RequestException as error:
            last = error
    raise RuntimeError(f"getro {network} {query!r} page {page}: {last}")


def workable(slug):
    for j in get(f"https://apply.workable.com/api/v1/widget/accounts/{slug}?details=true").json().get("jobs", []):
        yield dict(
            guid=j["url"], title=j["title"], company=slug,
            where=", ".join(filter(None, [j.get("city"), j.get("state"), j.get("country")])),
            remote=bool(j.get("telecommuting")), date=(j.get("published_on") or "")[:10], extra="",
            text=strip_html(j.get("description") or ""),
        )


def smartrecruiters(company):
    offset = 0
    while True:
        data = get(f"https://api.smartrecruiters.com/v1/companies/{company}/postings",
                   params={"limit": 100, "offset": offset}).json()
        for j in data.get("content", []):
            loc = j.get("location") or {}
            yield dict(
                guid=f"https://jobs.smartrecruiters.com/{company}/{j['id']}", title=j["name"],
                company=company, where=loc.get("fullLocation") or "", remote=bool(loc.get("remote")),
                date=(j.get("releasedDate") or "")[:10], extra="",
                fetch_jd=lambda i=j["id"]: " ".join(
                    strip_html(x.get("text") or "") for x in get(
                        f"https://api.smartrecruiters.com/v1/companies/{company}/postings/{i}"
                    ).json()["jobAd"]["sections"].values()),
            )
        offset += 100
        if offset >= data.get("totalFound", 0):
            return


def apple(pages=5):
    """Newest 'machine learning' postings in the US (sorted newest first)."""
    for page in range(1, pages + 1):
        text = get("https://jobs.apple.com/en-us/search",
                   params={"search": "machine learning", "location": "united-states-USA", "page": page}).text
        m = re.search(r'window\.__staticRouterHydrationData = JSON\.parse\("(.*?)"\);', text, re.S)
        data = json.loads(json.loads(f'"{m.group(1)}"'))
        for j in data["loaderData"]["search"]["searchResults"]:
            yield dict(
                guid=f"https://jobs.apple.com/en-us/details/{j['positionId']}/{j['transformedPostingTitle']}",
                title=j["postingTitle"], company="Apple",
                where=" | ".join(loc.get("name", "") for loc in j.get("locations") or []),
                remote=bool(j.get("homeOffice")), date=(j.get("postDateInGMT") or "")[:10],
                extra=(j.get("team") or {}).get("teamName", ""), text=j.get("jobSummary") or "",
                fetch_jd=lambda u=f"https://jobs.apple.com/en-us/details/{j['positionId']}/"
                                  f"{j['transformedPostingTitle']}": apple_jd(u),
            )


BUILTIN_LISTS = [  # Built In list pages, roughly newest first, 25 cards each
    "https://www.builtinsf.com/jobs/ai-machine-learning/search/machine-learning",
    "https://www.builtinsf.com/jobs/data-analytics/data-science",
    "https://builtin.com/jobs/remote/data-analytics/machine-learning",
    "https://builtin.com/jobs/remote/data-analytics/data-science",
]


def builtin_date(age):
    """'Yesterday' / '3 Hours Ago' / 'Reposted 5 Days Ago' / 'One Month Ago' -> YYYY-MM-DD."""
    m = re.search(r"(\d+|One|An?) (Minute|Hour|Day|Week|Month)s? Ago|Yesterday", age, re.I)
    if not m:
        return ""
    n = 1 if not m.group(1) or not m.group(1).isdigit() else int(m.group(1))
    days = {"minute": 0, "hour": 0, "day": n, "week": 7 * n, "month": 30 * n}[(m.group(2) or "day").lower()]
    return (datetime.now(timezone.utc).date() - timedelta(days=days)).isoformat()


def builtin(pages=3):
    for url in BUILTIN_LISTS:
        for page in range(1, pages + 1):
            for card in get(url, params={"page": page}).text.split('data-id="job-card"')[1:]:
                a = re.search(r'href="(/job/[^"]+)"[^>]*data-id="job-card-title"[^>]*>(.*?)</a>', card)
                if not a:
                    continue
                company = re.search(r'data-id="company-title"[^>]*><span>(.*?)</span>', card)
                age = re.search(r'fa-clock[^>]*></i>([^<]*)<', card)
                work = re.search(r'fa-house-building.*?<span[^>]*>([^<]*)</span>', card, re.S)
                loc = re.search(r'fa-location-dot.*?<span([^>]*)>([^<]*)</span>', card, re.S)
                where = ""
                if loc:  # "4 Locations" keeps the list in its tooltip
                    tip = re.search(r'data-bs-title="([^"]*)"', loc.group(1))
                    where = " | ".join(re.findall(r">([^<]+)<", html.unescape(tip.group(1)))) if tip \
                        else loc.group(2).strip()
                summary = re.search(r'class="fs-sm fw-regular mb-md text-gray-04">(.*?)</div>', card, re.S)
                yield dict(
                    guid="https://builtin.com" + a.group(1), title=html.unescape(a.group(2)).strip(),
                    company=html.unescape(company.group(1)) if company else "", where=where,
                    remote=bool(work and "remote" in work.group(1).lower()),
                    date=builtin_date(age.group(1)) if age else "", extra="via Built In",
                    text=strip_html(summary.group(1)) if summary else "",
                )


def apple_jd(url):
    m = re.search(r'window\.__staticRouterHydrationData = JSON\.parse\("(.*?)"\);', get(url).text, re.S)
    d = json.loads(json.loads(f'"{m.group(1)}"'))["loaderData"]["jobDetails"]["jobsData"]
    return " ".join(strip_html(str(d.get(k) or "")) for k in
                    ("description", "minimumQualifications", "preferredQualifications"))


def ld_description(url):
    """description of the schema.org JobPosting embedded in a job page."""
    for block in re.findall(r'<script[^>]*application/ld\+json[^>]*>(.*?)</script>', get(url).text, re.S):
        d = json.loads(block)
        for x in d if isinstance(d, list) else d.get("@graph", [d]):
            if x.get("@type") == "JobPosting":
                return strip_html(x.get("description") or "")
    return ""


def rss_jobs(url):
    """Crypto boards whose RSS titles are 'Role at Company'."""
    root = ET.fromstring(get(url).content)
    for it in root.iter("item"):
        title, _, company = (it.findtext("title") or "").rpartition(" at ")
        desc = it.findtext("description") or ""
        date = it.findtext("pubDate") or ""
        # jobsincrypto: "Role at Co, <where>. posted ..."; cryptocurrencyjobs: "... position that is <where>."
        m = re.search(r", ([^,]*?)\. posted|position that (?:is|can be done|can be) (.*?)\.(?: |$)", desc)
        where = (m.group(1) or m.group(2)) if m else ""
        yield dict(
            guid=it.findtext("guid") or it.findtext("link"), title=title or it.findtext("title"),
            company=company, where=where, remote=False,
            date=parsedate_to_datetime(date).strftime("%Y-%m-%d") if date else "", extra="",
            fetch_jd=lambda u=it.findtext("link"): ld_description(u),
        )


def hashtagweb3():
    """hashtagweb3.com's own job data (listed in its openapi.json): apply links, dates, locations."""
    for j in get("https://hashtagweb3.com/data/jobs-runtime.json").json():
        if str(j.get("active", True)).lower() != "false" and j.get("link"):
            yield dict(
                guid=j["link"], title=j.get("title", ""), company=j.get("company", ""),
                where=j.get("location") or "", remote=False, date=(j.get("date") or "")[:10],
                extra=" · ".join(str(x) for x in (j.get("department"), j.get("salary")) if x and isinstance(x, str)),
            )


FREEHIRE_QUERIES = [  # at most 5 OR alternatives per query
    'title:"machine learning" OR title:"data scientist" OR title:"applied scientist" OR title:search OR title:llm',
    'title:ranking OR title:recommendation OR title:relevance OR title:"ai engineer" OR title:"research engineer"',
]


def freehire(days=2):
    """freehire.me public API (free for personal, non-commercial use; 300 req/min per IP):
    US / China / worldwide jobs first recorded in the last `days`, with the description."""
    for q in FREEHIRE_QUERIES:
        offset = 0
        while True:
            d = get("https://freehire.me/api/v1/agent/jobs/search",
                    params={"q": q, "countries": "US,CN", "regions": "global", "open_within_days": days,
                            "limit": 100, "offset": offset},
                    headers={"User-Agent": "job2rss/1.0 (personal RSS feed)"}).json()
            for j in d["data"]:
                yield dict(
                    guid=f"https://freehire.me/jobs/{j['public_slug']}", title=j.get("title", ""),
                    company=j.get("company", ""), where=j.get("location") or "",
                    remote=(j.get("work_mode") == "remote"), date=(j.get("posted_at") or "")[:10],
                    extra="", text=strip_html(j.get("description") or ""),
                )
            offset += 100
            if offset >= min(d["meta"].get("total", 0), 10000) or not d["data"]:
                break


def aicareeratlas(days=2):
    """aicareeratlas.com/jobs/: 50 rows a page, newest first (cursor `before`); stop past `days`."""
    cutoff = (datetime.now(timezone.utc) - timedelta(days=days)).date().isoformat()
    url = "https://aicareeratlas.com/jobs/"
    for _ in range(40):
        page = get(url, headers=BROWSER_UA).text
        rows = re.findall(r'<a href="(https?://[^"]+)" data-umami-event="posting_click"[^>]*>(.*?)</a><div[^>]*>(.*?)</div>', page)
        for link, title, info in rows:
            parts = [html.unescape(x).strip() for x in info.replace("<!-- -->", "").split(" · ")]
            seen = re.search(r"first seen (\d{4}-\d\d-\d\d)", info)
            yield dict(
                guid=html.unescape(link), title=html.unescape(title), company=parts[0],
                where=parts[1] if len(parts) > 1 else "", remote=False,
                date=seen.group(1) if seen else "", extra="",
            )
        more = re.findall(r'href="(/jobs/\?before=[^"]+)"', page)
        dates = re.findall(r"first seen <!-- -->(\d{4}-\d\d-\d\d)", page)
        if not more or not dates or min(dates) < cutoff:
            return
        url = "https://aicareeratlas.com" + html.unescape(more[-1])


def linkedin_alerts():
    """LinkedIn job alert emails, forwarded into a kill-the-newsletter.com Atom feed.

    The feed URL is the LINKEDIN_FEED secret (it is readable by anyone who has it). Each
    email holds ~6 cards: title link, then "Company · Location [$pay] ...". Title only, no JD.
    """
    feed = os.environ.get("LINKEDIN_FEED")
    if not feed:
        return
    ns = {"a": "http://www.w3.org/2005/Atom"}
    for entry in ET.fromstring(get(feed).content).findall("a:entry", ns):
        if "linkedin.com" not in (entry.findtext("a:author/a:email", "", ns) + entry.findtext("a:author/a:name", "", ns)):
            continue
        body = re.sub(r"<style.*?</style>", "", entry.findtext("a:content", "", ns), flags=re.S)
        cards = []  # (offset, job id), first link of each job
        for m in re.finditer(r"linkedin\.com/comm/jobs/view/(\d+)", body):
            if m.group(1) not in {i for _, i in cards}:
                cards.append((m.start(), m.group(1)))
        for (start, jid), (end, _) in zip(cards, cards[1:] + [(len(body), None)]):
            seg = body[body.rfind("<", 0, start):end]
            title = next((t for t in (" ".join(strip_html(x).split()) for x in re.findall(
                rf'jobs/view/{jid}[^"]*"[^>]*>(.*?)</a>', seg, re.S)) if t), "")
            rest = " ".join(strip_html(seg).split()).split(title, 1)[-1].strip() if title else ""
            if not title or " · " not in rest:
                continue
            company, info = rest.split(" · ", 1)
            where = re.split(r"\s+(?:\$|Actively recruiting|Easy Apply|\d+ (?:school )?alumni|\d+ connections?|View jobs|<)", info)[0]
            pay = re.search(r"\$[\d.,]+K?\s*-\s*\$[\d.,]+K?\s*/\s*\w+", info)
            yield dict(
                guid=f"https://www.linkedin.com/jobs/view/{jid}/",  # no email tracking / login tokens
                title=html.unescape(title), company=html.unescape(company.strip()), where=where.strip(),
                remote="(Remote)" in where, date=entry.findtext("a:published", "", ns)[:10],
                extra=pay.group(0) if pay else "",
            )


def kadoa_quant():
    url = "https://raw.githubusercontent.com/kadoa-org/quant-jobs/main/public/data/jobs.json"
    for j in get(url).json():
        if not j.get("url"):
            continue
        extra = " · ".join(filter(None, [
            j.get("seniorityLevel"), j.get("workMode"),
            ", ".join(j.get("programmingLanguages") or []),
            f"${j['salary']:,.0f}" if j.get("salary") else "",
        ]))
        yield dict(
            guid=j["url"], title=j.get("jobTitle") or "", company=j.get("firmName") or "",
            where=", ".join(j.get("locations") or []), remote=j.get("workMode") == "remote",
            date=j.get("dateAdded") or j.get("datePosted") or "", extra=extra,
            tag=j.get("roleCategory") or "other",
            text=" ".join(str(x) for k in ("technologies", "skills", "programmingLanguages", "aiTools")
                          for x in j.get(k) or []),
        )


# --- HighPayCN.xml: own career sites of the "worth it" companies in the 最难进的公司 chart ---
# Not reachable: DeepSeek / 智谱 (Feishu forms only), 月之暗面 (empty board), DJI / 携程 / quant
# firms (Moka, encrypted responses), 华为, state-owned firms. Keyword searches, deduped by guid.

CN_QUERIES = ["算法", "机器学习", "大模型", "数据科学"]


def ms_date(ms):
    return datetime.fromtimestamp(int(ms) / 1000, timezone.utc).strftime("%Y-%m-%d") if ms else ""


def cn_post(url, session=requests, **kw):
    return session.post(url, timeout=30, **{"headers": BROWSER_UA, **kw}).json()


def feishu(host, path, company):
    """ByteDance-style Feishu career sites (jobs.bytedance.com, *.jobs.feishu.cn)."""
    s = requests.Session()
    s.headers.update({**BROWSER_UA, "Portal-Channel": "saas-career", "Portal-Platform": "pc", "website-path": path})
    s.post(f"https://{host}/api/v1/csrf/token", json={"portal_entrance": 1}, timeout=30)
    s.headers["x-csrf-token"] = requests.utils.unquote(s.cookies.get("atsx-csrf-token", ""))
    site = "experienced" if host == "jobs.bytedance.com" else path
    for q in CN_QUERIES:
        for offset in range(0, 3000, 100):
            d = s.post(f"https://{host}/api/v1/search/job/posts", timeout=30, json=dict(
                keyword=q, limit=100, offset=offset, portal_type=2, portal_entrance=1)).json()["data"]
            for p in d["job_post_list"]:
                cities = [c.get("name", "") for c in p.get("city_list") or []] or [(p.get("city_info") or {}).get("name", "")]
                yield dict(guid=f"https://{host}/{site}/position/{p['id']}/detail", title=p["title"], company=company,
                           where="、".join(filter(None, cities)), remote=False, date=ms_date(p.get("publish_time")),
                           extra=(p.get("job_category") or {}).get("name", ""),
                           text=f"{p.get('description') or ''} {p.get('requirement') or ''}")
            if offset + 100 >= d["count"]:
                break
            time.sleep(0.5)


def tencent():
    for q in CN_QUERIES:
        for page in range(1, 40):
            d = get("https://careers.tencent.com/tencentcareer/api/post/Query", headers=BROWSER_UA, params=dict(
                timestamp=int(time.time() * 1000), keyword=q, pageIndex=page, pageSize=100,
                language="zh-cn", area="cn", attrId=1)).json()["Data"]  # attrId 1 = 社招
            for p in d.get("Posts") or []:
                yield dict(guid=f"https://careers.tencent.com/jobdesc.html?postId={p['PostId']}", title=p["RecruitPostName"],
                           company="腾讯", where=p.get("LocationName") or "", remote=False,
                           date=re.sub(r"(\d+)年(\d+)月(\d+)日", r"\1-\2-\3", p.get("LastUpdateTime") or ""),
                           extra=p.get("BGName") or "", text=p.get("Responsibility") or "")
            if page * 100 >= d["Count"]:
                break


def alibaba():
    s = requests.Session()
    s.headers.update(BROWSER_UA)
    ref = "https://talent.alibaba.com/off-campus/position-list?lang=zh"  # off-campus = 社招
    s.get(ref, timeout=30)
    for q in CN_QUERIES:
        for page in range(1, 40):
            d = cn_post(f"https://talent.alibaba.com/position/search?_csrf={s.cookies.get('XSRF-TOKEN')}", s,
                        headers={"Referer": ref}, json=dict(channel="group_official_site", language="zh",
                                                            key=q, pageIndex=page, pageSize=100))["content"]
            for p in d["datas"]:
                yield dict(guid=f"https://talent.alibaba.com/off-campus/position-detail?positionId={p['id']}",
                           title=p["name"], company="阿里巴巴", where="、".join(p.get("workLocations") or []),
                           remote=False, date=ms_date(p.get("publishTime")), extra="",
                           text=f"{p.get('description') or ''} {p.get('requirement') or ''}")
            if page * 100 >= d["totalCount"]:
                break


def netease():
    for q in CN_QUERIES:
        for page in range(1, 40):
            d = cn_post("https://hr.163.com/api/hr163/position/queryPage",
                        json=dict(currentPage=page, pageSize=100, keyword=q))["data"]
            for p in d["list"]:
                yield dict(guid=f"https://hr.163.com/job-detail.html?id={p['id']}", title=p["name"], company="网易",
                           where="、".join(p.get("workPlaceNameList") or []), remote=False,
                           date=ms_date(p.get("updateTime")), extra=p.get("productName") or "",
                           text=f"{p.get('description') or ''} {p.get('requirement') or ''}")
            if page >= d["pages"]:
                break


def xiaohongshu():
    for q in CN_QUERIES:
        for page in range(1, 40):
            d = cn_post("https://job.xiaohongshu.com/websiterecruit/position/pageQueryPosition",
                        json=dict(pageNum=page, pageSize=100, recruitType="social", positionName=q))["data"]
            for p in d["list"]:
                yield dict(guid=f"https://job.xiaohongshu.com/social/position/{p['positionId']}", title=p["positionName"],
                           company="小红书", where=p.get("workplace") or "", remote=False, date=p.get("publishTime") or "",
                           extra=p.get("subDirectionName") or "", text=f"{p.get('duty') or ''} {p.get('qualification') or ''}")
            if page >= d["totalPage"]:
                break


def jd():
    for q in CN_QUERIES:
        for page in range(1, 40):
            rows = requests.post("https://zhaopin.jd.com/web/job/job_list", headers=BROWSER_UA, timeout=30, data=dict(
                pageIndex=page, pageSize=100, workCityJson="[]", jobTypeJson="[]", jobSearch=q)).json()
            for p in rows:
                yield dict(guid=f"https://zhaopin.jd.com/web/job/job_info_list/3#{p['positionId']}",  # no per-job page
                           title=p.get("positionNameOpen") or p["positionName"], company="京东",
                           where=p.get("workCity") or "", remote=False, date=p.get("formatPublishTime") or "",
                           extra=p.get("positionDeptName") or "",
                           text=f"{p.get('workContent') or ''} {p.get('qualification') or ''}")
            if len(rows) < 100:
                break


def mihoyo():
    """Whole 社招 list (hireType 0; ~650 jobs, its keyword filter is ignored); JD fetched for new jobs."""
    api = "https://ats.openout.mihoyo.com/ats-portal/v1/job"
    for page in range(1, 20):
        d = cn_post(f"{api}/list", json=dict(channelDetailIds=[1], pageNo=page, pageSize=100, hireType=0))["data"]
        for p in d["list"]:
            if p.get("jobNature") != "全职":
                continue
            yield dict(guid=f"https://jobs.mihoyo.com/#/position/{p['id']}", title=p["title"], company="米哈游",
                       where="、".join(a["addressDetail"] for a in p.get("addressDetailList") or []), remote=False,
                       date="", extra=p.get("competencyType") or "",
                       fetch_jd=lambda i=p["id"]: " ".join(str(v) for k, v in cn_post(
                           f"{api}/info", json=dict(id=i, channelDetailIds=[1]))["data"].items()
                           if k in ("description", "jobRequire")))
        if page * 100 >= int(d["total"]):
            break


def bilibili():
    s = requests.Session()
    s.headers.update({**BROWSER_UA, "X-AppKey": "ops.ehr-api.auth", "X-UserType": "2"})  # the site's public app key
    s.headers["X-Csrf"] = s.get("https://jobs.bilibili.com/api/auth/v1/csrf/token", timeout=30).json()["data"]
    for q in CN_QUERIES:
        for page in range(1, 40):
            d = s.post("https://jobs.bilibili.com/api/srs/position/positionList", timeout=30,
                       json=dict(pageSize=100, pageNum=page, positionName=q)).json()["data"]
            for p in d["list"]:
                if p.get("positionTypeName") not in (None, "全职"):
                    continue
                yield dict(guid=f"https://jobs.bilibili.com/social/positions/{p['id']}", title=p["positionName"],
                           company="哔哩哔哩", where=p.get("workLocation") or "", remote=False,
                           date=(p.get("pushTime") or "")[:10], extra=p.get("postCodeName") or "",
                           text=p.get("positionDescription") or "")
            if page >= d["pages"]:
                break


# --- remote.xml: job channels listed in greatghoul/remote-working, location filter only ---


def strip_html(s):
    s = re.sub(r"<[^>]+>", " ", re.sub(r"<br\s*/?>", "\n", s))
    return re.sub(r"[ \t\r\f\v]+", " ", html.unescape(s)).strip()


def remote_job(source, url, title, text, date="", jd=""):
    """text decides the region (remote_region); jd is extra job text used only for CV scoring."""
    title = re.sub(r"\s+", " ", title).strip()
    return dict(guid=url, title=title[:120], company="", where="", remote=True,
                date=date, extra=f"{source} · {text[:600]}", text=f"{title} {text}", source=source, jd=jd)


def telegram(channel, days=10):
    """Public channel preview pages, paged back until older than `days`."""
    cutoff = (datetime.now(timezone.utc) - timedelta(days=days)).date().isoformat()
    before = ""
    for _ in range(10):
        page = get(f"https://t.me/s/{channel}" + (f"?before={before}" if before else "")).text
        posts = re.findall(r'data-post="[^/]+/(\d+)".*?(?:tgme_widget_message_text[^>]*>(.*?)</div>)'
                           r'.*?<time datetime="([^"]+)"', page, re.S)
        if not posts:
            return
        for pid, body, when in posts:
            text = strip_html(body)
            yield remote_job(f"tg:{channel}", f"https://t.me/{channel}/{pid}", text.split("\n")[0], text, when[:10])
        if min(p[2] for p in posts)[:10] < cutoff:
            return
        before = min(int(p[0]) for p in posts)


def v2ex(feed):
    root = get(f"https://www.v2ex.com/feed/{feed}.xml").text
    for e in re.findall(r"<entry>(.*?)</entry>", root, re.S):
        content = re.search(r"<content[^>]*>(.*?)</content>", e, re.S)
        yield remote_job(f"v2ex:{feed}", re.search(r'<link[^>]*href="([^"#]+)', e).group(1),
                         strip_html(re.search(r"<title[^>]*>(.*?)</title>", e, re.S).group(1)),
                         strip_html(strip_html(content.group(1))) if content else "",
                         re.search(r"<published>(.*?)</published>", e).group(1)[:10])


def eleduck(pages=4):
    # all list pages first: the per-post JD requests made later (add_jd) can trip its rate limit
    posts = [p for page in range(1, pages + 1)
             for p in get("https://svc.eleduck.com/api/v1/posts", params={"category": 5, "page": page}).json()["posts"]]
    for p in posts:
        tags = " ".join(t["name"] for t in p.get("tags", []))
        job = remote_job("eleduck", f"https://eleduck.com/posts/{p['id']}", p["title"],
                         f"{tags} | {p.get('summary') or ''}", p["published_at"][:10])
        job["fetch_jd"] = lambda i=p["id"]: time.sleep(1) or strip_html(
            get(f"https://svc.eleduck.com/api/v1/posts/{i}").json()["post"].get("content") or "")
        yield job


def ruanyf(months=2):
    """ruanyf/weekly monthly "谁在招人" issue: one comment = one team's post. This month's and last
    month's issues (posts there stay valid). 3-4 unauthenticated GitHub API calls."""
    api = "https://api.github.com"
    issues = get(f"{api}/search/issues", params={"q": "repo:ruanyf/weekly 谁在招人 in:title author:ruanyf",
                                                 "sort": "created", "order": "desc", "per_page": months}).json()["items"]
    for issue in issues:
        for page in range(1, 10):
            comments = get(f"{api}/repos/ruanyf/weekly/issues/{issue['number']}/comments",
                           params={"per_page": 100, "page": page}).json()
            for c in comments:
                body = c.get("body") or ""
                first = next((line for line in body.splitlines() if line.strip()), "")
                yield remote_job("ruanyf", c["html_url"], re.sub(r"^[#*\s]+|[*\s]+$", "", first),
                                 strip_html(body), c["created_at"][:10])
            if len(comments) < 100:
                break


def weworkremotely():
    """Region field ('Anywhere in the World', 'USA Only', ...) decides the tag."""
    for it in ET.fromstring(get("https://weworkremotely.com/remote-jobs.rss").content).iter("item"):
        region = " ".join(filter(None, [it.findtext("region"), it.findtext("country")]))
        yield remote_job("weworkremotely", it.findtext("guid"), it.findtext("title") or "",
                         f"{region} · {it.findtext('category') or ''}",
                         parsedate_to_datetime(it.findtext("pubDate")).strftime("%Y-%m-%d"),
                         jd=strip_html(it.findtext("description") or ""))


def remoteok():
    """Location field ('US Only', 'Worldwide', 'Europe', ...) decides the tag."""
    for j in get("https://remoteok.com/api").json()[1:]:
        yield remote_job("remoteok", j["url"], f"{j.get('company', '')}: {j.get('position', '')}",
                         j.get("location") or "", (j.get("date") or "")[:10],
                         jd=strip_html(j.get("description") or ""))


# Boards without an API: each job is a card around a link matching the pattern.
CARD_SITES = [  # (source, list page, base for relative links, job link pattern)
    ("remotecn", "https://remotecn.com/", "https://remotecn.com", r"/jobs/\d+"),
    ("yuanchengdao", "https://yuanchengdao.com/", "https://yuanchengdao.com", r"/job/[a-z0-9-]+"),
    ("remotejobscn", "https://remotejobscn.com/", "https://remotejobscn.com", r"/jobs/[0-9a-f-]{36}"),
    ("wujiework", "https://www.wujiework.com/", "https://www.wujiework.com", r"/jobs/[A-Za-z0-9-]+/"),
    ("libnomad", "https://libnomad.com/", "https://libnomad.com", r"/job/detail/\d+/"),
    ("yuancheng.work", "http://yuancheng.work/", "", r"https://yuancheng\.work/\d+\.html"),
    ("learnku", "https://learnku.com/laravel/c/php-jobs", "", r"https://learnku\.com/laravel/t/\d+"),
    ("freshremoteroles", "https://freshremoteroles.com/", "https://freshremoteroles.com", r"/jobs/[a-z0-9-]+"),
    ("heyrole", "https://heyrole.ai/", "https://heyrole.ai", r"/job/[0-9a-f-]{36}"),
    ("findremote", "https://findremote.online/", "https://findremote.online", r"/\?job=[0-9a-f-]{36}"),
    ("job.careers", "https://job.careers/", "https://job.careers", r"/job/[0-9a-f]{32}/"),
    ("cookllm", "https://cookllm.com/jobs/board", "",
     r"https?://[a-z0-9.-]+/[^\"]*(?:job|careers|position|application)[^\"]*"),
]
BROWSER_UA = {"User-Agent": "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
                            "(KHTML, like Gecko) Chrome/130 Safari/537.36"}


def cards(source, url, base, pattern):
    r = requests.get(url, timeout=30, headers=BROWSER_UA)  # some boards reject the short UA
    r.raise_for_status()
    page = r.text
    hits = [(m.start(), m.group(1)) for m in re.finditer(r'<a\b[^>]*?href="(' + pattern + r')"', page)]
    best = {}
    for i, (pos, link) in enumerate(hits):
        if i + 1 < len(hits) and hits[i + 1][1] == link:
            continue  # card links to the same job again: take the text up to its last link
        j = i
        while j > 0 and hits[j - 1][1] == link:
            j -= 1
        end = hits[i + 1][0] if i + 1 < len(hits) else pos + 3000
        text = strip_html(page[hits[j][0]:min(end, hits[j][0] + 4000)])[:1200]
        if len(text) > len(best.get(link, "")):
            best[link] = text
    for link, text in best.items():
        title = re.split(r" (?:Sign in|原文|该职位|About this|Posted|·|薪资|来源|招聘 •|🔥|🇺🇸|🇬🇧|🌍)|-->", text)[0]
        yield remote_job(source, link if link.startswith("http") else base + link, title, text, guess_date(text))


MONTHS = {m: i + 1 for i, m in enumerate("Jan Feb Mar Apr May Jun Jul Aug Sep Oct Nov Dec".split())}


def guess_date(t):
    today = datetime.now(timezone.utc).date()
    if m := re.search(r"(20\d\d)[-/](\d{1,2})[-/](\d{1,2})", t):
        return "%s-%02d-%02d" % (m.group(1), int(m.group(2)), int(m.group(3)))
    if m := re.search(r"(\d{1,2}) (Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec)[a-z]* (20\d\d)", t):
        return "%s-%02d-%02d" % (m.group(3), MONTHS[m.group(2)], int(m.group(1)))
    if m := re.search(r"\b(Jan|Feb|Mar|Apr|May|Jun|Jul|Aug|Sep|Oct|Nov|Dec) (\d{1,2})\b", t):
        return "%d-%02d-%02d" % (today.year, MONTHS[m.group(1)], int(m.group(2)))
    if m := re.search(r"(\d+)\s*(天|周|个月|月|年)前", t):
        return (today - timedelta(days=int(m.group(1)) * {"天": 1, "周": 7, "个月": 30, "月": 30, "年": 365}[m.group(2)])).isoformat()
    if re.search(r"\d+\s*(小时|分钟)前|今日新增|今天|hours? ago|today", t):
        return today.isoformat()
    return ""


REMOTE_ONLY_SOURCES = {"tg:remote_cn", "tg:remote_job_cn", "tg:RemoteJobsCN", "v2ex:remote", "remotecn",
                       "yuanchengdao", "remotejobscn", "wujiework", "freshremoteroles", "findremote",
                       "weworkremotely", "remoteok"}
R_REMOTE = re.compile(r"远程|居家|在家办公|remote|work from home|wfh|anywhere|全球|worldwide|distributed", re.I)
R_ONSITE = re.compile(r"不支持远程|不接受远程|不可远程|非远程|无远程|不远程|需坐班|驻场|on-?site only|hybrid|混合办公", re.I)
R_US = re.compile(r"United States|\bUSA\b|\bU\.S\.|\bUS\b|美国|北美|North America|Americas", re.I)
R_CN = re.compile(r"中国|China|国内|大陆|PRC|北京|上海|深圳|广州|杭州|成都|武汉|南京|西安|苏州|长沙|厦门|天津|重庆", re.I)
R_WW = re.compile(r"全球|Worldwide|Anywhere|\bGlobal\b|不限地区|地区不限|任何地点", re.I)
R_OTHER = re.compile(r"Europe|EMEA|\bEU\b|\bUK\b|United Kingdom|Germany|France|Spain|Poland|Netherlands|Portugal|"
                     r"Ireland|LATAM|Latin America|Brazil|Mexico|Argentina|Colombia|India|Philippines|Vietnam|"
                     r"Pakistan|Nigeria|Kenya|South Africa|Canada|Australia|Japan|Tokyo|Singapore|Korea|Zürich|"
                     r"Zurich|London|Berlin|Paris|Toronto|Israel|Turkey|Egypt|APAC|欧洲|英国|日本|新加坡|印度|"
                     r"菲律宾|越南|加拿大|澳洲|澳大利亚|香港|台湾", re.I)


def remote_region(job):
    """'US' / 'CN' / 'Global' (joined by '/') for US/China/worldwide remote jobs, else None."""
    t, src = job["text"], job["source"]
    if R_ONSITE.search(t) or not (src in REMOTE_ONLY_SOURCES or R_REMOTE.search(t)):
        return None
    tags = [tag for tag, rx in (("US", R_US), ("CN", R_CN), ("Global", R_WW)) if rx.search(t)]
    # Chinese-language remote post naming no other region is China-targeted
    # (findremote / yuanchengdao translate overseas jobs, so not for them).
    if not tags and re.search(r"[一-鿿]", job["title"]) and not R_OTHER.search(t) \
            and src not in ("findremote", "yuanchengdao"):
        tags = ["CN"]
    return "/".join(tags) or None


def collect_remote(seen):
    sources = [(f"tg:{c}", lambda c=c: telegram(c)) for c in ("remote_cn", "remote_job_cn", "RemoteJobsCN")]
    sources += [("v2ex:remote", lambda: v2ex("remote")), ("v2ex:jobs", lambda: v2ex("tab/jobs")),
                ("eleduck", eleduck), ("ruanyf", ruanyf), ("weworkremotely", weworkremotely), ("remoteok", remoteok)]
    sources += [(s, lambda a=(s, u, b, p): cards(*a)) for s, u, b, p in CARD_SITES]
    items, alive, failed = {}, set(), []
    keys = {it.get("key") for it in seen.values()}
    for name, fetch in sources:
        start, before = time.time(), len(items)
        try:
            for job in fetch():
                alive.add(job["guid"])
                tag = remote_region(job)
                key = job_key(job)
                if not tag or (job["guid"] not in seen and key in keys):
                    continue  # same title already posted by another channel
                keys.add(key)
                if not add_jd(job, seen):
                    continue
                items[job["guid"]] = item_from(job, tag)
        except Exception as error:
            failed.append(name)
            print(f"remote/{name}: FAILED {error}", file=sys.stderr)
        print(f"remote/{name}: {len(items) - before} matching, {time.time() - start:.0f}s", flush=True)
    return items, alive, failed


# --- feed ---


def add_jd(job, seen):
    """Fetch the JD of sources that need one request per job (fetch_jd), new jobs only.
    False for already stored ones: their score was set with the JD, so skip rescoring them."""
    if "fetch_jd" not in job:
        return True
    if job["guid"] in seen:
        return False
    try:
        job["jd"] = job["fetch_jd"]()
    except Exception as error:
        print(f"jd {job['guid']}: {error}", file=sys.stderr)
    return True


def item_from(job, tag):
    title = f"[{tag}] {job['title']}"
    if job["company"] and not job["title"].startswith(job["company"]):
        title = f"[{tag}] {job['company']} — {job['title']}"
    if job["where"] and job["where"] != job["title"]:
        title += f" ({job['where'][:80]})"
    text = " ".join([job["title"], job["extra"], job.get("text", ""), job.get("jd", "")])
    score, hits = skill_score(text)
    desc = "".join(
        f"<p>{html.escape(x)}</p>" for x in (job["company"], job["where"], job["extra"]) if x
    )
    return dict(title=title, link=job["guid"], desc=desc, posted=job["date"], key=job_key(job), score=score, hits=len(hits),
                bow=bow_score(text))


def job_key(job):
    """Same job from two sources (e.g. ATS + board): company + title, alphanumerics only."""
    return re.sub(r"[^a-z0-9]", "", f"{job['company']}|{job['title']}".lower())


ATS = {"ashby": ashby, "greenhouse": greenhouse, "lever": lever,
       "workable": workable, "smartrecruiters": smartrecruiters, "getro": getro}


def collect(feed, seen, sources, role, where_tag):
    """{guid: item} for matching jobs, set of every guid seen in sources, failed sources.

    sources: [(name, fetch, check_role)]; check_role=False for already-filtered boards.
    """
    items, alive, failed = {}, set(), []
    keys = {it.get("key") for it in seen.values()}
    with open("companies.txt") as f:
        boards = [line.split() for line in f if line.strip() and not line.startswith("#")]
    sources = [(f"{ats}/{slug}", lambda a=ats, s=slug: ATS[a](s), True)
               for name, ats, slug in boards if name == feed] + sources
    for name, fetch, check_role in sources:
        start, before = time.time(), len(items)
        try:
            for job in fetch():
                alive.add(job["guid"])
                if "title" not in job or NOT_ROLE.search(job["title"]):
                    continue
                if feed == "ml" and LEADERSHIP.search(job["title"]):
                    continue
                if check_role and not role.search(job["title"]):
                    continue
                tag = where_tag(job["where"], job["remote"])
                if not tag:
                    continue
                # ATS boards run first, so their copy wins over board duplicates.
                if job["guid"] not in seen and job_key(job) in keys:
                    continue
                keys.add(job_key(job))
                if not add_jd(job, seen):
                    continue
                items[job["guid"]] = item_from(job, tag)
        except Exception as error:
            failed.append(name)
            print(f"{feed}/{name}: FAILED {error}", file=sys.stderr)
        print(f"{feed}/{name}: {len(items) - before} matching, {time.time() - start:.0f}s", flush=True)
    return items, alive, failed


def collect_ml(seen):
    return collect("ml", seen, [
        ("apple", apple, True),
        ("hn", hn, True),  # first line of each comment
        ("nlppeople", lambda: nlppeople(seen), False),
        ("antijobs", lambda: antijobs(seen), True),
        ("jobspresso", lambda: jobspresso(seen), True),
        ("builtin", builtin, True),
        ("freehire", freehire, True),
        ("aicareeratlas", aicareeratlas, True),
        ("linkedin", linkedin_alerts, True),
    ], ROLE, region)


def collect_crypto(seen):
    return collect("crypto", seen, [
        ("cryptocurrencyjobs", lambda: rss_jobs("https://cryptocurrencyjobs.co/index.xml"), True),
        ("jobsincrypto", lambda: rss_jobs("https://jobsincrypto.net/feed.xml"), True),
        ("hashtagweb3", hashtagweb3, True),
    ], CRYPTO_ROLE, crypto_region)


def collect_quant():
    items, alive = {}, set()
    for job in kadoa_quant():
        alive.add(job["guid"])
        where = quant_region(job["where"], job["remote"])
        if where:
            items[job["guid"]] = item_from(job, f"{where}] [{job['tag']}")
    return items, alive


def collect_cn(seen):
    return collect("HighPayCN", seen, [
        ("bytedance", lambda: feishu("jobs.bytedance.com", "society", "字节跳动"), True),
        ("xiaomi", lambda: feishu("xiaomi.jobs.f.mioffice.cn", "index", "小米"), True),
        ("lixiang", lambda: feishu("li.jobs.feishu.cn", "index", "理想汽车"), True),
        ("tencent", tencent, True),
        ("alibaba", alibaba, True),
        ("netease", netease, True),
        ("xiaohongshu", xiaohongshu, True),
        ("jd", jd, True),
        ("mihoyo", mihoyo, True),
        ("bilibili", bilibili, True),
    ], CN_ROLE, cn_city)


def merge(state, items, alive, today, first_run, prune=True):
    """Add new jobs to state, drop vanished old ones (skipped if a source failed)."""
    for guid, item in items.items():
        if guid in state:  # rescore jobs stored before CV scoring existed / after SKILLS edits
            state[guid].update(score=item["score"], hits=item["hits"], bow=item["bow"])
        else:
            # Date by posting date, so the backlog of a first run or a newly added
            # company does not flood the feed; only undated jobs count as today.
            posted = item["posted"][:10] or ("1970-01-01" if first_run else today)
            item["first_seen"] = min(posted, today)
            state[guid] = item
    if not prune:
        return
    cutoff = (datetime.fromisoformat(today) - timedelta(days=KEEP_DAYS)).date().isoformat()
    for guid in [g for g, it in state.items() if g not in alive and it["first_seen"] < cutoff]:
        del state[guid]


def write_feed(name, title, state, today):
    cutoff = (datetime.fromisoformat(today) - timedelta(days=FEED_DAYS)).date().isoformat()
    rank = RANK.get(name)

    def shown(it):
        """'[3] ' (CV keywords hit, if any) + ml/crypto: '[Bay] [ML] Company — Role'; others unchanged."""
        hits = f"[{it['score']}] " if "score" in it else ""  # ★-weighted CV score; [0] too
        if not rank:
            return hits + it["title"]
        region, rest = it["title"].split(" ", 1)
        return f"{hits}{region} [{category(it['title'])}] {rest}"

    def order(x):
        fit = (-x[1].get("score", 0), -x[1].get("bow", 0))  # ★-weighted CV score, bag of words breaks ties
        if not rank:
            return (*fit, 0, 0, x[1]["title"], x[0])
        return (*fit, rank.get(x[1]["title"].split(" ")[0], 9), CAT_RANK[category(x[1]["title"])], x[1]["title"], x[0])

    recent = sorted(((g, it) for g, it in state.items() if it["first_seen"] >= cutoff), key=order)
    feed = FeedGenerator()
    feed.title(title)
    feed.link(href="https://github.com/")
    feed.description(title)
    # No date grouping: the whole window is ranked by CV fit. Readers sort by pubDate only,
    # so the top item gets today 23:59 and each next one a minute earlier.
    top = datetime.fromisoformat(today).replace(tzinfo=timezone.utc) + timedelta(minutes=24 * 60 - 1)
    dates = [top - timedelta(minutes=i) for i in range(len(recent))]
    for (guid, it), date in zip(recent, dates):
        e = feed.add_entry(order="append")
        e.id(guid)
        e.link(href=it["link"])
        e.title(shown(it))
        e.description(it["desc"])
        e.pubDate(date)
    if recent:
        feed.lastBuildDate(dates[0])
    feed.rss_file(f"docs/{name}.xml", pretty=True)
    return len(recent)


def main():
    today = datetime.now(timezone.utc).date().isoformat()
    try:
        with open(STATE) as f:
            state = json.load(f)
    except FileNotFoundError:
        state = {}
    errors = []

    for name, title, collect in (
        ("ml", "ML / search / data jobs", collect_ml),
        ("crypto", "Crypto jobs (remote / Bay Area)", collect_crypto),
        ("quant", "Quant firm jobs", lambda s: (*collect_quant(), [])),
        ("remote", "Remote jobs (US / China / worldwide)", collect_remote),
        ("HighPayCN", "HighPayCN", collect_cn),
    ):
        sub = state.setdefault(name, {})
        for guid in [g for g, it in sub.items()
                     if name == "ml" and LEADERSHIP.search(it["title"].split("] ", 1)[-1])
                     or name == "quant" and not it["title"].startswith(("[Remote]", "[US]", "[China]"))]:
            del sub[guid]  # purge items stored before the leadership / location filters existed
        try:
            items, alive, failed = collect(sub)
        except Exception as error:
            errors.append(name)
            print(f"{name}: FAILED, old state kept. {error}", file=sys.stderr)
            continue
        errors += failed
        # remote: many boards are undated, so show the current listing on the first run too
        merge(sub, items, alive, today, first_run=not sub and name != "remote", prune=not failed)
        count = write_feed(name, title, sub, today)
        print(f"{name}: {len(items)} matching, wrote {count} items to docs/{name}.xml", flush=True)
        if name == "ml":
            high = {g: it for g, it in sub.items() if it["title"].startswith(("[Bay] ", "[Remote] "))
                    and HIGH_PAY.match(it["title"].split("] ", 1)[1])}
            count = write_feed("HighPayUS", "HighPayUS", high, today)
            print(f"HighPayUS: wrote {count} items to docs/HighPayUS.xml", flush=True)

    with open(STATE, "w") as f:
        json.dump(state, f, indent=0, sort_keys=True, ensure_ascii=False)
    if errors:
        print(f"failed sources: {', '.join(errors)}", file=sys.stderr)
        if {"ml", "crypto", "quant"} <= set(errors):
            sys.exit(1)


if __name__ == "__main__":
    main()
