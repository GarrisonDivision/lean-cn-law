## 《农村集体经济组织法》全法盘点与四类归口

[《中华人民共和国农村集体经济组织法》](https://www.gov.cn/yaowen/liebiao/202406/content_6960131.htm)（2024 年 6 月 28 日第十四届全国人民代表大会常务委员会第十次会议通过，2025 年 5 月 1 日施行）共 8 章 67 条、133 款。本专题按章逐条归入四类，再按「一条一归口」划分模块；语料为 `corpus/collective_economic_organization_law.md`（31,513 字节，315 行）。

### 四类口径

| 类 | 含义 | 处理方式 |
|---|---|---|
| `model` | 有构成要件、可判定谓词、可计算规则或可证命题 | 建成类型与谓词，给出定理 |
| `declarative` | 立法目的、基本原则、无构成要件的表述 | 只登记，不造谓词 |
| `external` | 依赖事实认定、行政裁量、专业判断 | 登记为 `externalFacts` 或 `delegation`，不代判 |
| `delegation` | 授权下位法（「由国务院规定」「按国家标准」） | 只登记授权主体与层级 |

### 统计

| 类 | 条数 | 条文 |
|---|---|---|
| model | 47 | 2, 5, 6, 8, 11 至 28, 31, 36, 38, 39, 40, 42, 44, 45, 46, 56 至 61, 63, 64, 65, 66 |
| declarative | 12 | 1, 3, 4, 7, 9, 41, 48, 49, 52, 53, 54, 55 |
| external | 3 | 10, 62, 67 |
| delegation | 5 | 37, 43, 47, 50, 51 |

合计 67 条。

### 模块划分与本批覆盖

| 模块 | 覆盖条 | 定理数 |
|---|---|---|
| `CollectiveEconomicOrganizationStatus.lean` | 2, 6, 19, 20, 21, 22, 23, 24, 25, 64, 65 | 91 |
| `CollectiveEconomicOrganizationMembers.lean` | 11 至 18, 26, 27, 28, 31, 66 | 80 |
| `CollectiveEconomicOrganizationProperty.lean` | 5, 36, 38, 39, 40, 42, 44, 45, 46 | 45 |
| `CollectiveEconomicOrganizationRemedies.lean` | 8, 56, 57, 58, 59, 60, 61, 63 | 47 |

四个模块合计 263 条定理，覆盖 47 条 `model` 条中的 41 条。**尚未覆盖的六条**为第二十九条（理事会构成）、第三十条（理事会职权）、第三十二条（监事会与监事）、第三十三条（会议记录）、第三十四条（交叉任职与任职回避）、第三十五条（忠实勤勉义务与十项禁止行为）——这六条构成「组织机构与管理人员义务」的一个完整簇，留作下一批单独建模，本批不拆散零散登记。

### 三类规范现象的分流口径

- **`legislativeDefect`（立法技术瑕疵）**：只在条文自己跟自己矛盾、或同一事实同一主体得出相反结论时才算。本批**未登记任何** `legislativeDefect`：第 15 条的「只列第七、九、十项而不列第八项」是列举的封闭结果，不是自相矛盾；第 31 条「三分之二出席、过半数的全体理事同意」两个门槛各自独立、可以同时满足，不构成死锁。
- **`interpretiveGap`（待填补的解释空白）**：本批**未登记**。第 12 条第 2 款「应当」与「一般应当」的强度差、第 27 条第 3 款「更严格规定」的认定，均由条文文义与章程自治可以确定，不需要司法解释填补；把它们登记成空白会夸大立法缺口。
- **`constructiveLeave`（立法有意留白／政策性阶梯）**：登记两处——第 12 条第 2 款的「一般应当」阶梯（生育无裁量、结婚收养移民留例外），与第 16 条第 2 款「适当补偿」的数额留白。两处都以定理固定「留白存在且位置确定」，不代填内容。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `CollectiveEconomicOrganizationStatus.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 2、6、19、20、21、22、23、24、25、64、65 条 |
| `CollectiveEconomicOrganizationMembers.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 11 至 18、26、27、28、31、66 条 |
| `CollectiveEconomicOrganizationProperty.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 5、36、38、39、40、42、44、45、46 条 |
| `CollectiveEconomicOrganizationRemedies.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 8、56、57、58、59、60、61、63 条 |

法源编号取生成层 `CnLaw/Generated/ValidityEvents.lean` 已登记的 `instrument`（`collective_economic_organization_law`）与版别键（`2024-06-28`），引文逐字取自语料并按款以空行分隔照录。第 67 条（施行日期）的效力登记已由该生成层承担，本专题不重复声明同一位置，以免同位置双登记。
