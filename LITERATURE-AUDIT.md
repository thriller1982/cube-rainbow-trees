# 文献边界与可复核查新｜2026-12-07

## 主张及筛查标准

T(r,a) 有 r 条长二腿和 a 条长一腿，k=2r+a。主结果须同时比较：(i) 有限简单、禁普通 K₃ 和 K₂,₃（或至少任意 Q_n 子图），(ii) 任意正常边染色，(iii) 严格平均度 > k−1，(iv) 普通彩虹嵌入，(v) 全体参数或足以推出所称新范围。仅同名“彩虹 Turán”、无色、每色图层稠密、最小度、坐标着色、全立方体或个别小参数都不构成同一结论。新意在上界，不在坐标匹配下界。

## 原文逐项覆盖

原文 [Crawford–King–Spiro v1](https://arxiv.org/html/2502.00135v1)；[版本记录](https://arxiv.org/abs/2502.00135)。公开记录仅 v1（2025-01-31），[King 作者页](https://dking.people.caltech.edu/)仍列 submitted；截至检索日期未定位另外的正式版本或已发布勘误。
1. 定义：ex*(G,F) 是可正常染色且避免彩虹普通 F 的宿主子图的最大边数；颜色允许任意取值，宿主子图可删点删边。P_j 在该文按 j 条边记。
2. Proposition 1(1) 是星的度数上界；(2) 是用不交完美匹配限制颜色数的通用下界。Q_n 的前 min(n,k−1) 个坐标方向恰有 min(n,k−1)·2^(n−1) 条边（n≥1）；下界方案已知。n≤k−1 时整个 Q_n 即达到平凡上界；非平凡上界区 n≥k。
3. Conjecture 2 是所有 k 边树的相对极值等式，不是单独的最小度结论；只声称解决 T(r,a) 子族。局部更强的平均度命题给出其上界：若宿主子图边数超过 (k−1)·2^(n−1)，其顶点数至多 2^n，实际平均度便 >k−1。严格号不可改为 ≥k−1。Conjecture 3 另管 δ*，在 n<k−1 时必须考虑维数限制；本稿不以直接抄录该显示等式替代最小度论题。
4. Theorem 2(1)：P₃ 即 T(1,1)，已覆盖。Theorem 2(2)：P₄ 即 T(2,0)，已覆盖。Theorem 2(3)：一个顶点接严格多于 3k/4 个叶；对本族等价于 a>6r，其他顶点至多接一个叶，无任何遗漏的替代根。等号 a=6r 不在该条。Theorem 2(4) 仅一般粗上界，不能得精确门槛。
5. Theorem 3(1)：路径或足够长悬挂路；(2)：至少 (k−1)/2 个叶，本族总叶数 a+r，整族均符合；(3)：全偶腿蜘蛛，覆盖 a=0；(4)：全三边腿，与本族无一般重合。四条统统是最小度 δ*，不能作为严格平均度结论。提及具体重合时不要只说全偶腿，遗漏 3(2)。
6. Theorem 6(1) 一般粗上界；(2) 无三角图 P₃；(3) 无 K₃ 与 K₂,₃ 图 P₄，已有同宿主同阈值；(4) 禁 K₂,s，s≥3，要求某点邻接叶 ℓ>3k/4+(s−3)/2。取 s=3 已覆盖 a>6r，仍非整族。§4.2 证明开头中把平均度写到至少 k 不能从严格 >k−1 得到（例如 Q_k 删一边，且 k≥2）；现有叶数界实际只需整数最小度 ≥ceil(k/2) 和某根度 ≥k，原定理的适用范围不受这个文字问题影响。此处不是已发布勘误。

第二篇 [Crawford–Sankar–Schildkraut–Spiro v1](https://arxiv.org/html/2508.14186v1)、[版本记录](https://arxiv.org/abs/2508.14186)、[Crawford 作者页](https://sites.google.com/view/nicholascrawfordmath/research)：仅 v1（2025-08-19），作者页列 submitted；未定位正式版或勘误。Conjecture 1.1 是整立方体命题；Theorem 1.2 对最小度 ≥d 的子图和至多 d 条边的树成立，并推出 Conjecture 1.1；§3.2 的技术定理没有改用平均度。Theorem 4.2 扩到 matching-separable 等宿主，仍以最小度为前提。末节明确问能否换平均度；Conj. 4.3 仅关于 d 边路径且阈值 avg≥d，本稿不解决其一般路径主张。

## 前向引文（实际读回索引结果）

OpenAlex 按 DOI 确认两个条目；反向引文过滤分别返回 1 条和 1 条，没有第二页：
- [W4407123265 的被引清单](https://api.openalex.org/works?filter=cites:W4407123265&select=id,doi,display_name,publication_date) → arXiv:2508.14186。
- [W4415238287 的被引清单](https://api.openalex.org/works?filter=cites:W4415238287&select=id,doi,display_name,publication_date) → [On the Graham–Sloane harmonious labelling conjecture, arXiv:2509.05280](https://arxiv.org/html/2509.05280)，其参考文献 [11] 与收尾段实际引用的是一般正常染色图的最小度方向；主问题为有限阿贝尔群和谐标号，不给本族平均度极值。
- Google Scholar 两篇题名均触发反自动化页，Semantic Scholar API 限流，SciX 文本入口要求验证，不能据此称三库清单均完整。以两篇精确题名、两 arXiv 编号、作者与主题检索做独立补充，未定位更直接的引用。OpenAlex 的一层两条已逐篇查原文；索引滞后或漏收仍可能。

## 回溯参考文献和近两年主题检索

时间窗 2024-12-07 至 2026-12-07（包含早稿近两年修订/正式发表）。以 rainbow Turán / Erdős–Sós、hypercube / cube、average degree / discharging、subdivided star / one-subdivision、spider / short broom / radius two、proper edge coloring 并配合两编号／作者分组检索。两个母文参考文献逐项按问题筛标题与主题：2502.00135 的 [4],[18],[20] 是无色树嵌入，[7],[13],[14],[16] 是最相关的彩虹路径/树/扫帚，其余是立方体无色极值/饱和、Hamilton、一般树嵌入或其他基础；2508.14186 的 [4] 即母文，[3],[13],[15] 近邻为彩虹路径、重排和综述，[1],[5],[7],[16] 偏圈/细分，[6],[9],[11],[14] 为横截，[2],[10] 为 Hamilton 历史，[8],[12] 为源头/综述。不把这份题录分流写成每篇已通读。

| 核对原文 | 最接近点 | 覆盖判定 |
|---|---|---|
| [Johnston–Rombach](https://arxiv.org/html/1901.03308), §4 Lemma 4.1；[Halfpap 2512.15978](https://arxiv.org/html/2512.15978), Theorem 1.2 和 §2 | B(k,2)=T(1,k−2)，Halfpap 更正早稿 k=2,4 的数值与其偶数 k 构造 | **此前应补的重合：所有 r=1 均非新上界。** Halfpap §2 的高根邻点若接根的非邻点立即成彩虹扫帚；在无三角宿主里，故每个含度 ≥k 点的避免成分只能是星。k≥3 时星平均度 <2≤k−1，其余成分最大度 ≤k−1；k=2 根度 ≥2 即得。故已有论证直接推出本稿 r=1 在甚至只禁三角宿主的上界。此外 k=4 的一般宿主紧上界也可读出。勘误是针对 Johnston–Rombach，不是针对两篇 Crawford 母文。|
| [Byrne 等 2502.16057](https://arxiv.org/html/2502.16057) | 正常边染色的短扫帚，主结果为三边柄；引用二边柄旧边界 | 不覆盖多条长二腿参数族；引用二边柄以 Halfpap 更正为准。|
| [Bednar–Bushaw](https://arxiv.org/html/2203.13765)，[AJC 91(2) 正式版](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p266.pdf#page=1) | 一般宿主双星、毛毛虫等上界，部分依赖无色 Erdős–Sós。 | 含三条及以上两边腿的本族不是毛毛虫；该文给的毛毛虫界也不是多腿宿主的同一紧阈值。|
| [McLennan](https://onlinelibrary.wiley.com/doi/abs/10.1002/jgt.20083)；[Fan–Hong–Liu v3](https://arxiv.org/abs/1804.06567v3) | 小直径树与根植蜘蛛，后者近两年修订 | 无色嵌入不推出彩虹。|
| [On Rainbow Turán Densities of Trees](https://arxiv.org/html/2312.15956)，[期刊版](https://doi.org/10.1002/rsa.70005) | 星极值、树；每色图层的稠密图系统 | 不等于正常染色稀疏宿主中的总平均度。|
| [Bucić 等 2503.01825](https://arxiv.org/abs/2503.01825)；[Sudakov 2412.13945](https://arxiv.org/html/2412.13945) | 群重排/彩虹路径；边染色综述 | 不给本族精确上界。|
| [Kuang–Wang 2602.08390](https://arxiv.org/abs/2602.08390)；[Hou–Xiong 2606.00976](https://arxiv.org/abs/2606.00976) | 前者平均度与彩虹团细分，后者扇/轮精确 Turán | 目标分别是团细分和含圈的图；不推出树族的 k−1 门槛。|
| [Aigner-Horev 等 2609.30304v2](https://arxiv.org/abs/2609.30304v2) | 彩虹生成结构、调色板 | 密集拟随机图上的独立随机着色，不是任意正常边染色。|

## 论文采用的结论边界

建议明确已知/可由先行论证推出的本族区间：r=1，(r,a)=(2,0)，以及 a>6r；另外 n≤k−1 时精确值平凡。可突出剩余的多腿区间 r≥2、0≤a≤6r、排除 (2,0)，尤其 a=0,r≥3 的无限族。在上述公开检索范围内，未发现给出或推出这一多腿范围同一严格平均度结论的先行一手文献。不是绝对全球首发声明，也不是整个猜想的解决。上界与独立 Lean 证明可作为结果，坐标下界须归引既有匹配构造。

