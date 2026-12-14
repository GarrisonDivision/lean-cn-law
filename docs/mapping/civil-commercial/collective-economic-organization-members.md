## 《农村集体经济组织法》的成员身份与表决门槛

第十一条用三个要件定义成员，第十二条给出确认程序与两条强度不同的确认规则，第十五条允许非成员取得**部分**权利，第十七条与第十八条分别列举丧失与不丧失身份的情形。模块 `CollectiveEconomicOrganizationMembers.lean` 覆盖第 11 至 18、26、27、28、31、66 条，共 80 条定理。

### 三要件是合取，不是择一

`isMember` 建成「户籍在或者曾经在本组织」「稳定的权利义务关系」「以集体土地等财产为基本生活保障」三项合取，逐项必要性各有定理（`no_household_not_member`、`no_stable_relation_not_member`、`no_basic_livelihood_not_member`），并有反例台账固定「仅户籍一项不足」（`household_alone_insufficient`）。第十一条因此不是户籍单一标准。

### 确认规则的强度阶梯

第十二条第二款两句不同：生育「应当确认」，结婚、收养、政策性移民「一般应当确认」。模块把强度建成有序枚举（`ConfirmationStrength.must` / `.should`）与序位 `strengthRank`，并证明阶梯确实存在且唯一：`birth_stricter_than_marriage`，以及 `birth_strictly_strongest`（生育严格强于其余三类）。这一差异属立法有意留白（`constructiveLeave`），模块**不**把两者拉平成同一条规则，也不把它登记为矛盾。

### 非成员的权利子集是封闭的

第十五条只给非成员三项权利：第十三条第七项（参与分配集体收益）、第九项（享受服务和福利）、第十项（其他权利）。模块用 `nonMemberEntitled` 逐项判定，并以定理固定六处排除（选举权、表决权、查阅权、承包权、宅基地权，以及**土地补偿费分配权**）。其中最能落地的是一条不对称：`non_member_income_but_not_land_compensation` —— 非成员可参与集体收益分配，却**不得**参与土地补偿费分配。第七项与第八项在第十三条里相邻，第十五条只列第七项，按列举封闭性，第八项即被排除。此外 `non_member_rights_count` 固定可选权利恰为三项，`non_member_rights_proper_subset` 固定它是成员权利集合的真子集。

### 自愿退出不是单方形成权

第十六条第一款要求「书面申请**并经**组织同意」，故 `voluntaryExitEffective` 是合取：仅有申请不生效（`application_alone_insufficient`），未申请不发生退出（`no_application_no_exit`）。第二款的「但是不得要求分割集体财产」建成绝对禁止 `mayDemandPropertyDivision = false`，不因协商而开放（`no_property_division_on_exit`）。

### 丧失与不丧失的两套清单

第十七条第一款五项情形建成 `membershipLost`，并把「但是聘任制公务员除外」写进第四项的内部结构（`becameCivilServant && !appointedCivilServant`）。由此得到三条反直觉但正确的结论：聘任制公务员不因第四项丧失身份（`appointed_civil_servant_alone_stays`）、成为公务员且非聘任制即丧失（`civil_servant_loses_membership`）、取得其他组织成员身份即丧失（`other_membership_loses_membership`，身份不重复）。

第二款的保留权益只覆盖第一款第三项与第四项：`retentionAvailableOnLoss` 在死亡与丧失国籍两种情形下为假（`no_retention_on_death`、`no_retention_on_nationality_loss`），在取得其他组织身份时为真（`retention_on_other_membership`）。这是「丧偶、离婚不丧失」与「丧失国籍不得保留」两条规则的分界。

第十八条反向封闭七类事由（就学、服役、务工、经商、离婚、丧偶、服刑），`statusAfterEvent` 恒等映射即「不因这些事由丧失」；第二款另设禁止：结婚而未取得其他组织成员身份的，原组织不得取消（`marriage_cannot_be_cancelled_without_other_membership`）。

### 三个表决分母不可混用

成员大会以「全体成员」为分母（第二十七条第三款），出席门槛是全体具有完全民事行为能力成员的三分之二；成员代表大会以「全体成员代表」为分母（第二十八条第五款）；理事会以「全体理事」为分母，出席门槛另为三分之二（第三十一条）。模块把分母做成显式参数，并证明「以全体为分母」严格强于「以出席为分母」：`all_members_denominator_stricter`，反向不成立有反例（`attending_denominator_weaker`：九名成员四人同意，满足出席分母不满足全体分母）。

三分之二与四分之三两个门槛都以闭区间表达（`quorum_boundary`、`three_quarters_boundary`），并以 `below_quorum_fails`、`below_three_quarters_fails` 固定下端。

### 章程只能加严不能放松

第二十七条第三款「有更严格规定的，从其规定」建成单向性：`charterMayRelaxThreshold = false`（`charter_cannot_relax_assembly_threshold`）。这是把「从其规定」读成单向加严的显式选择，模块不掩藏这一读法。

### 成员代表大会的职权排除与人数结构

第二十八条第四款排除第一、三、八、十、十二项。模块逐项固定五处排除（章程修改、成员确认、收益权份额方案、土地补偿费办法、合并分立），并以 `congress_exercisable_powers_count` 固定可行使职权恰为八项。人数侧另有三条：二十名代表不足（`twenty_reps_insufficient`，条文写「多于二十人」）、二十一名达到（`twenty_one_reps_sufficient`）、十六户只选一名代表即低于「每五户至十五户选一人」的区间（`sixteen_households_one_rep_insufficient`）。

### 理事会的两个门槛可以同时成立，也不互相蕴含

第三十一条「三分之二以上出席」与「全体理事过半数同意」是两个独立条件。`quorum_without_majority` 给出具体情形：九名理事出席六人、四人同意 —— 出席达标而决定不通过。这条定理排除了把两个门槛混成一个的读法；它不是缺陷，是两条规则各自的分母不同所致。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `CollectiveEconomicOrganizationMembers.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 11 至 18、26、27、28、31、66 条 |

`statuteText` 以第十一条为主法源，其余十二条以 `supporting` 登记；`moduleJudgments` 登记 36 项实质判断。第六十六条的过渡另有一条与第十二条的交互：`pre_confirmed_no_reconfirmation`（施行前已确认者不需重新确认）与 `unconfirmed_still_needs_confirmation`（未确认者仍须确认），且过渡不免除第十二条第三款的合法性要求（`transition_does_not_waive_lawfulness`）。

### 不建模的部分

退出补偿的具体数额（第十六条第二款「适当补偿」）、成员名册的格式与备案流程细节、第十二条第五款省级规定的具体内容（只登记授权层级 `memberConfirmationDelegation`）均不在本模块射程；户籍状态、稳定关系、基本生活保障三项事实属 `externalFacts`。
