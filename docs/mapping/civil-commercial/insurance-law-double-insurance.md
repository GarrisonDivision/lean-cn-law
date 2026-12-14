## 《保险法》第五十六条（重复保险）的四款结构与形式化

[《中华人民共和国保险法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5211796/content.html)（1995 年 6 月 30 日通过，2015 年 4 月 24 日修正，同日施行）第五十六条专条规定重复保险，共四款，四款的规范形式互不相同：第一款是义务，第二款是上限加默认分摊两条规则，第三款是请求权，第四款是定义。本专题只建模这一条，模块为 `InsuranceLawDoubleInsurance.lean`，共 34 条定理（其中 3 条为第二、三款共用的分配算术辅助）。

### 四款各建了什么

| 款 | 规范形式 | 建模的判断 | 定理数 |
|---|---|---|---|
| 第 1 款 | 义务 | `noticeDutyHolds`（义务以重复保险构成为前提）、`noticePerformed`（「通知各保险人」才算法定履行）、`noticeBreachConsequence`（如实登记为 `none`） | 4 |
| 第 2 款 | 上限 + 默认分摊 | `cappedIndemnity`（以保险价值截断应付总额）、`statutoryDenominator`（保险金额总和）、`statutoryShares`（分子／分母形式的精确比例） | 10 |
| 第 3 款 | 请求权 | `excessOverValue`（总和减价值，未超值为零）、`refundShares`（保险费 × 超额部分，分母同上） | 5 |
| 第 4 款 | 定义 | `sameSubjectMatter`、`sameInsurableInterest`、`sameInsuredEvent`、`multipleInsurers`、`exceedsInsuredValue` 合成 `isDoubleInsurance` | 6 |
| 争点 | 解释射程 | `allocationPermitted`、`capWaivableByAgreement`，两种读法并列 | 4 |

四款里唯一不建后果的是第一款。条文只写「应当通知」，没有写未通知的法律效果，本模块因此只把义务的成立条件与履行程度落成可判定谓词，并把「法定后果为空」登记成 `noticeBreachConsequence = none` 这一条定理；不把未通知推成免除赔付、解除合同或加算利息。

### 分摊与返还的精确表示

金额一律是「分」上的 `Nat`。第二款的比例是「保险金额 ÷ 保险金额总和」，在「分」上除不尽是常态，本模块因此把比例保存成「分子／分母」二元组，不做除法，避免舍入。这样「按比例承担」的两条实质结论都能以恒等式给出：

- `shares_conserve_payable`：Σᵢ（应付总额 × 保险金额ᵢ）= 应付总额 × Σᵢ 保险金额ᵢ —— 各保险人应付之和恰等于应付总额，不多付也不少付。
- `aggregate_capped_by_value`：把应付总额先用保险价值截断再分摊，则合计等于截断后的应付额，且该应付额不超过保险价值 —— 第二款第一句在全称意义上成立。

两个直接推论被单独固定：`capped_below_denominator`（重复保险下截断应付额严格小于分摊分母，比例才是真分数）与 `share_strictly_below_own_sum`（**单个保险人的赔付恒小于其自身保险金额**——这是「总和超值」与「按比例」两件事合起来的必然结果，实务上常见的「各保险人各自赔到保险金额」与条文不符）。

第三款沿用同一分母，基数是 `excessOverValue`。它在重复保险成立时必为正（`double_has_positive_excess`），在总和未超值时为零（`excess_zero_when_within_value`），故「请求权」与「构成重复保险」是同一件事的两面。返还的合计等于「超额部分 × 保险费总和」（`refund_total_equals_excess_times_premium`），单个保险人的返还分子不超过「其保险费 × 保险金额总和」（`refund_numerator_le_premium_times_denominator`）。

### 反例台账：五项要件逐项必要

第四款的五项要件不是装饰。模块用五支具体台账逐一证伪「缺一仍构成」：

| 缺的要件 | 定理 |
|---|---|
| 同一保险标的 | `different_subject_matter_is_not_double` |
| 同一保险利益 | `different_interest_is_not_double` |
| 同一保险事故 | `different_insured_event_is_not_double` |
| 两个以上保险人 | `same_insurer_twice_is_not_double` |
| 金额超过保险价值 | `equal_value_is_not_double`、`not_exceeding_is_not_double` |

其中「金额超过」用的是严格大于：「恰好等于」不构成重复保险（`equal_value_is_not_double`）。另有一条台账口径需要在适用前处理：**「两个以上保险人」按保险人数计，不按保单数计**；同一保险人对同一风险的多份保单应先归并为一行（保险金额与保险费分别相加），否则 `multipleInsurers` 会因保险人重复而判否。

### 解释空白：「除合同另有约定外」的射程

第二款两句话——上限（总和不得超过保险价值）与默认分摊（按比例承担）。例外从句位于第二句句首。两种读法：

- 读法甲：从句只修饰第二句，上限是强制规范，约定只能改变「如何分摊」，不能改变「总和上限」。
- 读法乙：从句修饰整款，约定即可突破上限。

模块按读法甲建模（`capWaivableByAgreement = false`），并把两种读法在同一份超值分摊方案上的相反结论显式证成：`interpretiveGap_cap_waiver_diverges`。同时固定分岔的位置——未超值时两读结论一致（`cap_readings_agree_within_value`），分歧恰好出现在超值一侧。

这一项登记为 **`interpretiveGap`（解释空白）**：条文自身并不矛盾，分歧在于「除合同另有约定外」的修饰范围，须由司法解释或法学通说确定射程。按仓库的 No-Hiding Rule 已在模块内以定理显性暴露，交法学复核；**不登记为 `legislativeDefect`**——它不是立法技术瑕疵，也不是逻辑死锁。

此外第一款的「只设义务不设后果」属立法有意留白（`constructiveLeave` 的形态），模块以 `notice_breach_has_no_stipulated_consequence` 如实记为空，不另行填充。

### 法源与模型登记

`@[legal_source]` 的 `statuteText` 与 `@[legal_model]` 的 `statuteModel` 把原文引文、版本日期、解释方法与本模块各项判断（`moduleJudgments`）绑定在同一处，定理陈述因此可回溯到具体条文的某一款。下表列出本专题登记的条文。

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `InsuranceLawDoubleInsurance.lean` | `cn_03_010` | 2015-04-24 | 第五十六条第 1 至 4 款 |

法源编号取自仓库 `reports/national_300_skeleton_index.json` 的 `law_id`，版本日期取 2015 年修正文本的施行日，引文逐字取自 `corpus/insurance_law_2015_article_56.md`，四款以空行分隔照录。`moduleJudgments` 登记 20 项实质判断，覆盖四款的判定谓词、分摊与返还的分子分母、以及两种读法的开关。

### 不建模的部分

保险费率的形成与监管（第一百三十六条以下）、保险价值的事后核定与不足额保险规则（第五十五条）、海上保险的特别规则（第一百八十二条以下）均不在本条射程内，本模块不代建；实际损失与应付保险金的认定属事实问题，作为 `externalFacts` 登记，不由本模块推定。
