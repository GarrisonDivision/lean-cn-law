## 《农村集体经济组织法》的法人地位与组织登记

第二条把农村集体经济组织限定为「以土地集体所有为基础、依法代表成员集体行使所有权、实行家庭承包经营为基础统分结合双层经营体制的区域性经济组织」，并闭合列举乡镇级、村级、组级三级；第六条第一款则规定「依照本法登记，取得特别法人资格」。两处合起来决定了一个建模口径：**法人资格不是组织的固有属性，而是登记的后果**。模块 `CollectiveEconomicOrganizationStatus.lean` 覆盖第 2、6、19 至 25、64、65 条，共 91 条定理。

### 登记作为构成要件

`hasSpecialLegalPersonStatus` 建成「设立条件具备」与「已登记」的合取，由此得到三条互为反面的结论：未登记即无资格（`unregistered_no_legal_person_status`）、条件齐备但未登记仍无资格（`qualified_but_unregistered`）、资格成立则登记为真（`legal_person_status_implies_registration`）。第三条是反方向的必要件，不是同义反复——它排除了「条件具备即自动取得资格」的读法。

### 名称规则经由第十九条第四项进入设立条件

第二十一条自设两条规则：名称须标明「集体经济组织」字样与所在行政区划名称；住所为主要办事机构所在地。第十九条第四项只要求「符合本法规定的名称和住所」，不另设标准。模块把这条接缝做成 `formationWith`：把名称与住所的合规性代入第四项，于是跨条依赖变成可证的 —— `noncompliant_name_blocks_establishment`（名称不合第二十一条即设立条件整体不成立）与 `noncompliant_domicile_blocks_establishment`（住所同理）。这不是把两条并成一条，而是把「第四项指向第二十一条」这一结构显性化。

### 出资为限的责任是硬上限

第六条第三款「以其出资为限」建成 `marketEntityLiability = min 债务 出资`，四条定理分别固定：责任恒不超过出资（`liability_within_contribution`）、债务未超出资时责任等于债务（`liability_full_when_debt_within_contribution`）、债务超出时责任恰为出资（`liability_capped_when_debt_exceeds`）、未出资即无责任（`zero_contribution_zero_liability`）。金额一律以「分」的 `Nat` 计。

### 合并的承继守恒与分立的连带默认

第二十三条第四款的概括承继建成加总 `mergedSuccessionClaims`，守恒定理给出「承继总额等于各方之和」，并有 `merger_succession_covers_both`（承继后不少于任一方）。第二十四条第四款采不同结构：默认连带（`jointLiability false = true`），书面协议是**唯一**出口（`written_agreement_excludes_joint`）；无书面协议时债权人可向任一分立后组织主张全额（`joint_liability_full_recovery`）。两条的差异是立法有意的制度分工，模块分别建模，不用一个「承继」概念笼统覆盖。

分立另有一条守恒：清产核资总额减去已分配额为未分配余额（`undistributedProperty`），分配完毕与余额为零等价（`distribution_complete_iff`），分配不足时余额为正（`partial_distribution_leaves_balance`）。

### 十日期限的边界

第二十三条第三款、第二十四条第三款的「十日内」建成 `noticeDay ≤ approvalDay + 10`，并逐点固定：第十日当日通知仍属及时（`notice_on_tenth_day`）、第十一日即逾期（`notice_after_ten_days`）、批准当日通知也在期限内（`notice_on_approval_day`）。起算日是否计入属民法典期间规则的射程，模块把它登记为 `assumptions`，不在此另立规则。

### 代行与成员大会依据的互斥与穷尽

第六十四条第一款以「未设立」为代行前提。模块把「成员大会决定」（第二十六条）与「村民委员会、村民小组代行」（第六十四条）建成两种决定依据，并证明两条性质：**互斥**（`decision_bases_exclusive`，同一设立状态下不可能两者同时可用）与**穷尽**（`decision_basis_exhaustive`，任何设立状态下至少一种可用）。后者排除了「既未设立又无代行主体」的空白，前者排除了「已设立仍由村民委员会代行集体财产事项」的重叠。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `CollectiveEconomicOrganizationStatus.lean` | `collective_economic_organization_law` | 2024-06-28 | 第 2、6、19、20、21、22、23、24、25、64、65 条 |

`statuteText` 以第二条为主法源，其余十条以 `supporting` 逐条登记（每条附射程说明）；`moduleJudgments` 登记 32 项实质判断，覆盖层级、设立条件、名称住所、章程、法人资格、责任上限、登记前置、合并与分立的程序与期限、变更登记与终止、代行与过渡。

### 不建模的部分

第二十条第三款的示范章程、第二十二条第二款的登记办法属授权下位法，只登记制定主体（`modelCharterAuthority`、`registrationRuleAuthority`）；合并分立的清产核资结果、债权人通知的实际送达之日属事实认定，登记为 `externalFacts`。
