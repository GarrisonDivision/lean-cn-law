## 《农村集体经济组织法》的财产范围、收益权份额与收益分配

第三十六条第二款规定集体财产「不得分割到成员个人」，第四十条第一款却允许把经营性财产的**收益权**以份额形式量化到成员。两句不是矛盾，而是所有权与收益权的分工。模块 `CollectiveEconomicOrganizationProperty.lean` 覆盖第 5、36、38、39、40、42、44、45、46 条，共 45 条定理。

### 不可分割的是所有权，可量化的是收益权

`mayDivideCollectivePropertyToIndividuals = false` 与 `incomeRightQuantifiable = true` 同时成立（`shares_are_income_rights_not_ownership`）。这条定理的作用是防止两种相反的错误：把份额当成所有权分割（违反第三十六条第二款），或者把「不得分割」当成「不得量化」（架空第四十条）。

### 可量化财产的范围是封闭列举

第四十条第二款把量化对象限定为第三十六条第一款**第一项中可以依法入市、流转的财产用益物权**，加上第二项、第四项至第七项。模块因此设两层判据：`inQuantifiableBase` 判类别，`landQuantifiable` 判土地类财产是否属于「可依法入市、流转的用益物权」。由此得到三处排除：第三项（教育、科技、文化、卫生、体育、交通等设施与农村人居环境基础设施）不在范围（`public_facilities_not_quantifiable`）、第八项（其他财产）不在范围（`other_property_not_quantifiable`）、不可依法入市流转的土地类财产不在范围（`non_transferable_land_not_quantifiable`）。`quantifiable_categories_count` 固定可量化类别恰为六类（八类减二），`quantifiable_proper_subset` 固定它是真子集。

**第八项不构成兜底**：条文用「第二项、第四项至第七项」的封闭列举，若把第八项读成兜底，第四十条第二款的列举将失去意义。

### 分配的守恒与上限

第四十二条的结构是两步：先从当年收益提取公积公益金，再把剩余的可分配收益按份额分配。模块把提取建成 `extractedReserve = min 应提额 当年收益`，因此提取既不超过收益（`reserve_within_income`）也不超过应提额（`reserve_within_stipulated`）；`distributableIncome = 当年收益 − 提取额` 必不超过当年收益（`distributable_within_income`），亏损时为零（`no_income_no_distribution`），提取额不低于收益时归零（`full_reserve_no_distribution`）。

分配按「分子／分母」保存精确比例，不做除法：分子是 `可分配收益 × 份额`，分母是总份额。`numerators_conserve` 给出守恒式 —— 各成员分子之和等于「可分配收益 × 总份额」，既不多分也不少分；`distribution_capped_by_income` 再把可分配收益的上限传下去：分子总和亦不超过「当年收益 × 总份额」。这是「按份额分配不会超发」的精确表述。

单调性另有两级：份额更多者分子不少于份额更少者（`numerator_monotone_in_units`），可分配收益为正时严格更多（`numerator_strictly_monotone`），故份额为零者不产生分子（`zero_total_shares_no_distribution`）。

### 经营方式的射程

第三十八条只适用于「依法应当实行家庭承包的耕地、林地、草地**以外**的其他农村土地」，故 `directOperationAllowed` 取反：家庭承包地不得由组织直接组织经营（`family_contract_land_not_directly_operated`），这类土地留给第三十七条的承包经营。第三十九条的「优先」是顺序规则而非唯一用途，用于乡村产业与依法有偿出让出租两种用途都被允许（`construction_land_two_uses`）。

### 财务会计与资金账户

第四十四条第三款「集体所有的资金不得存入以个人名义开立的账户」是禁止性规则，`fundAccountCompliant = !个人账户`，存入个人账户即违反（`personal_account_prohibited`）。第二款的会计安排是选择性义务：设会计机构，或者设会计人员并指定会计主管人员，也可以委托代理记账，故 `accountingArrangementOk` 为析取；两者皆无即违反（`no_accounting_arrangement_breaches`）。

### 公布与查阅的期限方向相反

第四十五条要求定期公布财务情况与**及时**公布重大事项，两项都是义务（只做定期公布不构成完整履行，`periodic_only_insufficient`），且理事会须保证真实性（`untruthful_disclosure_breaches`）。第四十六条要求年度经营报告、年度财务会计报告与收益分配方案于会议召开**十日前**提供给成员查阅，模块以 `提供日 + 10 ≤ 会议日` 表达：恰好提前十日仍属及时（`provide_exactly_ten_days_before`），只提前九日即违反（`provide_nine_days_before_late`），当日提供当然违反（`provide_on_meeting_day_late`）。这条期限与第二十七条的会前通知期限同为十日，但方向相反：一个是通知，一个是提供资料。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `CollectiveEconomicOrganizationProperty.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 5、36、38、39、40、42、44、45、46 条 |

`statuteText` 以第三十六条为主法源，其余八条以 `supporting` 登记；`moduleJudgments` 登记 22 项实质判断。

### 不建模的部分

第三十七条（各类财产使用管理所依据的下位法）、第四十一条（探索途径）、第四十三条（省级财产管理具体办法）、第四十七条（审计办法）均为授权下位法，只登记授权主体；第四十四条第一款的财务会计制度主体登记为 `accountingRuleAuthority`。当年收益的核算结果、章程规定的提取比例、各成员持有的份额、集体经营性建设用地的规划用途均属 `externalFacts`。
