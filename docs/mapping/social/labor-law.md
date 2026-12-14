## 《劳动法》的全法结构、可计算条款与跨法差异

[《中华人民共和国劳动法》](https://www.mohrss.gov.cn/xxgk2020/fdzdgknr/zcfg/fl/202011/t20201102_394625.html)（1994 年 7 月 5 日第八届全国人民代表大会常务委员会第八次会议通过，经 2009 年、2018 年两次修正）共 13 章 107 条：第一章总则（第 1 至 9 条）、第二章促进就业（第 10 至 15 条）、第三章劳动合同和集体合同（第 16 至 35 条）、第四章工作时间和休息休假（第 36 至 45 条）、第五章工资（第 46 至 51 条）、第六章劳动安全卫生（第 52 至 57 条）、第七章女职工和未成年工特殊保护（第 58 至 65 条）、第八章职业培训（第 66 至 69 条）、第九章社会保险和福利（第 70 至 76 条）、第十章劳动争议（第 77 至 84 条）、第十一章监督检查（第 85 至 88 条）、第十二章法律责任（第 89 至 105 条）、第十三章附则（第 106 至 107 条）。

107 条中 103 条已建语义模型，第 1、4、5、6 条为立法目的、无门槛的宣示与「提倡鼓励」类条款，不以构成要件形式出现，逐条说明了不建模的理由。

### 模块分工

| 模块 | 条款 | 定理数 |
|---|---|---|
| `LaborLawGeneralProvisions.lean` | 第 2、3、7、8、9 条（第 1、4、5、6 条不建模） | 28 |
| `LaborLawEmploymentPromotion.lean` | 第 10 至 14 条（第 15 条第 2 款指向 `ChildLaborHiring.lean`） | 25 |
| `LaborLawContractFormation.lean` | 第 16 至 27 条 | 86 |
| `LaborLawContractTermination.lean` | 第 28 至 35 条 | 42 |
| `LaborLawWorkingHoursSupplement.lean` | 第 37、40、43、45 条 | 31 |
| `LaborLawWages.lean` | 第 46 至 51 条 | 32 |
| `LaborLawSafety.lean` | 第 52 至 57 条 | 22 |
| `LaborLawWomenMinors.lean` | 第 58 至 65 条 | 20 |
| `LaborLawVocationalTraining.lean` | 第 66 至 69 条 | 23 |
| `LaborLawSocialInsurance.lean` | 第 70 至 76 条 | 40 |
| `LaborLawDisputes.lean` | 第 77 至 81、83、84 条（第 82 条指向 `LaborArbitrationLimitation.lean`） | 45 |
| `LaborLawInspection.lean` | 第 85 至 88 条 | 17 |
| `LaborLawLiability.lean` | 第 89 至 105 条 | 34 |
| `LaborLawSupplementary.lean` | 第 106、107 条 | 16 |
| `LaborWorkingTime.lean`（既有） | 第 36、38、39、42 条 | 14 |
| `OvertimeHoursCap.lean`（既有） | 第 41 条 | — |
| `Overtime.lean`（既有） | 第 44 条 | — |
| `LaborArbitrationLimitation.lean`（既有） | 第 82 条时效与第 43 条裁决期限 | 12 |
| `ChildLaborHiring.lean`（既有） | 第 15 条第 2 款 | — |

### 与《劳动合同法》既有模型的分工

《劳动合同法》方向已有四十余个模块，覆盖试用期分档、经济补偿、违法解除赔偿、裁员门槛、竞业限制、未订书面合同双倍工资等实体后果。本方向的 14 个模块**不重建这些实体**，只做三类事：一是劳动法独有条款（工时上限、计件定额、按月支付、女职工三期排班禁令、监督检查职权、法律责任映射）；二是**两法差异定理**，例如第 21 条「一律六个月」对后法分档上限的支配关系及相等条件（`laborLaw_cap_dominates_lcl`、`cap_equal_iff`）、第 25 条四项与后法第 39 条六项的双向差异（`lcl39_two_extra_grounds`、`art25_breach_scope_wider`）、第 20 条满十年续订与后法第 14 条第（一）项的强弱关系（`laborLaw_renewal_implies_lcl`、`lcl_renewal_strictly_stronger`）、第 27 条「优先录用」与后法「优先留用」（`retention_gap`）；三是把后法 `Basic.lean` 的常量以 `open` 方式复用，不另立一套。

### 两法交叠区的系统对照

`LaborContractLawCross.lean` 把两法在同一事项上的规则差异逐条落到可算判定上，并固定差异方向（18 条定理）。按概念溯源、主体同一、体系消解、有意留白四项自检核过之后，两法交叠区**不存在**「同一事实、主体相同、结论相反、后法未解决」的冲突，也不存在两法都未覆盖而必然发生的环节；全部差异都是后法取代、细化或扩张，属正常代际演进，故本模块不登记任何缺陷。

| 事项 | 劳动法 | 劳动合同法 | 方向 | 定理 |
|---|---|---|---|---|
| 医疗期保护 | 第 29 条第（二）项「患病或者负伤」 | 第 42 条第（三）项「患病或者非因工负伤」 | 限缩 | `art29_protects_where_art42_does_not` |
| 终止事由 | 第 23 条含「当事人约定的终止条件」 | 第 44 条只列六项法定情形 | 约定终止取消 | `agreed_condition_has_no_art44_counterpart` |
| 经济补偿 | 第 28 条仅第 24、26、27 条三类 | 第 46 条七项 | 扩张 | `art46_compensates_worker_resignation`、`art46_never_narrower` |
| 违约金 | 第 19 条第（七）项列为必备条款 | 第 25 条只准服务期与竞业限制 | 限缩 | `other_ground_penalty_forbidden_only_by_later_law` |
| 集体合同下限 | 第 35 条只比集体合同 | 第 55 条另加「不低于当地最低标准」 | 增设 | `collective_below_local_minimum`、`sole_divergence_point` |

两处最值得注意：其一，医疗期保护的射程差落在「因工负伤但未达丧失劳动能力程度、仍在医疗期内」这一片事实——按第 29 条受保护，按第 42 条不在保护范围（`art29_protects_where_art42_does_not`），而后法的保护集是前法保护集的子集（`art42_protects_implies_art29`），限缩方向单向；其二，经济补偿的扩张也是单向的（`no_regression_in_compensation`），前法给补偿的每一类事由后法都给，并新增「劳动者依第 38 条解除」与「固定期限合同期满终止」两类。

### 与三个既有专题的桥接定理

上游对《劳动法》已有三处专题建模，本方向一律不重建，改用桥接定理把两侧的常量钉在一起——任一侧的数值发生漂移，桥接定理即失败：

| 上游模块 | 条文 | 本方向的桥接 | 固定的内容 |
|---|---|---|---|
| `OvertimeHoursCap.lean` | 第 41 条 | `LaborWorkingTime.art41_caps_default`、`art42_does_not_change_monthly_cap`；`LaborLawWorkingHoursSupplement` 直接复用 `assessOvertimeLegality` 三值判定 | 1 小时 / 3 小时 / 36 小时三档上限不移位；第 42 条豁免只停用该上限，不改变月上限本身 |
| `Overtime.lean` | 第 44 条 | `art44_rates_match_overtime_module`、`art44_minimum_amounts_use_declared_rates`、`art44_compensatory_rest_branch_is_zero` | 150 / 200 / 300 与 `rateTwice` 的 3 / 4 / 6 逐一对应；金额层 `minimumFen` 取同一组倍数；休息日可补休分支为 0 也一致 |
| `ChildLaborHiring.lean` | 第 15 条 | 不重建，第 15 条第 2 款直接指向该模块 | 未满十六周岁的招用禁止不在本方向重复建模 |

三处桥接都通过 `by decide` 或直接引用上游定理完成，未引入新公理。第 44 条那条尤其关键：本方向声明的百分比与上游声明的「两倍倍数」是两套表示法，`art44_percent_doubled_rate_cross_check` 用交叉相乘（2 × 150 = 3 × 100）把两套表示法定死，避免用除法产生舍入。

### 第 91 条与《劳动合同法》第 85 条：同一制度的四项差异

`LaborLawWageRemedies.lean`（28 定理）把第 91 条与《劳动合同法》第 85 条的差异逐条落到可算判定上。两条针对同一组情形规定行政责令，但四项都不同：

| 差异 | 劳动法第 91 条 | 劳动合同法第 85 条 | 定理 |
|---|---|---|---|
| 列举顺序 | 加班费第（二）项、最低工资第（三）项 | 最低工资第（二）项、加班费第（三）项 | `item_index_ordering_diverges`、`second_item_is_different_matter` |
| 触发机制 | 认定情形即责令，无「逾期」前置 | 先责令限期支付，逾期不支付才加付 | `overdue_gate_introduced_by_later_law` |
| 赔偿金性质 | 「可以责令支付赔偿金」，裁量无比例 | 「责令……按 50% 以上 100% 以下加付」，强制定区间 | `damages_strength_changes`、`extra_damages_band_is_nondegenerate` |
| 第（四）项范围 | 只写「解除劳动合同」 | 「解除或者终止劳动合同」 | `termination_added_as_covered_exit`、`art85_fourth_never_narrower` |

第一项最容易出错：两法都列四项、都有「加班费」和「最低工资」，但**项号对调**。`second_item_is_different_matter` 证明按项号机械对应会把两件事混为一谈——第 91 条第（二）项是加班费，第 85 条第（二）项是最低工资。

加付赔偿金的区间用交叉相乘表达（`withinExtraDamagesBand`：`2×y ≥ p ∧ y ≤ p`），端点可达、越界不可达四条定理分别固定，不用除法避免舍入。

**与第 44 条的衔接**：第 91 条第（二）项的标的是「延长工作时间工资报酬」，第 44 条三类加班全部落入其射程——但休息日一档以「不能安排补休」为前提，已安排补休时不产生加班费，故这一档的射程带条件（`unconditional_categories_always_pay`、`rest_day_pay_requires_cannot_arrange`、`art91_second_limb_covers_all_art44`）。这正是《劳动合同法》第 85 条第（三）项「安排加班不支付加班费」与《劳动保障监察条例》第 26 条第（一）项「克扣或者无故拖欠工资」发生实质重叠的规范基础——加班费在条例中未单列，但按第 44 条与第 91 条的转致，它属于工资报酬。

### 第 100 条与社会保险法第 63、86 条：一句空壳与六项填实

《劳动法》第 100 条对欠缴社会保险费只有一句：「用人单位无故不缴纳社会保险费的，由劳动行政部门责令其限期缴纳；逾期不缴的，可以加收滞纳金。」全部强制手段由《社会保险法》第 63、86 条补足。`LaborLawSocialInsuranceRemedies.lean`（25 定理）把六项差异落成可算判定：

| 差异 | 劳动法第 100 条 | 社会保险法第 86、63 条 | 定理 |
|---|---|---|---|
| 主管主体 | 劳动行政部门 | 社会保险费征收机构 | `article_tool_assignment` |
| 触发口径 | 「无故」不缴纳，含主观要件 | 「未按时足额」缴纳，纯客观标准 | `objective_trigger_drops_subjective_element` |
| 责令内容 | 限期缴纳 | 限期缴纳**或者补足**（部分缴纳在射程内） | `supplement_added_for_partial_payment`、`art86_order_never_narrower` |
| 滞纳金 | 「可以」加收，无费率、无起算点 | 「自欠缴之日起，按日加收万分之五」，强制 | `art100_leaves_late_fee_open`、`art86_fills_all_three_gaps` |
| 罚款 | 无 | 逾期仍不缴纳的，处欠缴数额一倍以上三倍以下 | `fine_added_by_later_law`、`fine_band_nondegenerate` |
| 强制执行 | 无 | 第 63 条三层：查询账户与申请划拨 → 要求担保或延期协议 → 申请法院扣押查封拍卖 | `enforcement_chain_added_by_later_law`、`enforcement_order_fixed` |

**触发口径那一项最容易被忽略**：第 100 条写「无故」，是要问原因的主观要件；第 86 条写「未按时足额」，只看客观状态。同一事实「有正当理由但未按时足额缴纳」，按前法不落入射程，按后法落入——`objective_trigger_drops_subjective_element` 把这一点固定下来。

滞纳金的算术用分子等式表达而不做除法：`lateFeeExact p n = p * n * 5`，因此 `one_year_fee_numerator` 直接给出「365 天的分子恰为 1825 倍本金」，即年化 18.25%。`fee_strictly_increases_with_days` 证明滞纳金对天数严格单调（本金非零时），这是「欠得越久越贵」的形式表述。

第 63 条的三层手段用顺序依赖刻画（`enforcement_order_fixed`：查询早于划拨、划拨早于担保、担保早于拍卖），且第 63 条与第 86 条分属两种不同工具——前者管「怎么收上来」，后者管「收不上来罚多少」（`two_burdens_are_cumulative`）。第 100 条两者都没有。

**前法未被明示废止**，两法并存，本模块按「后法填实前法空壳」处理，不登记为法条冲突。

### 第 95 条与《女职工劳动保护特别规定》第 13、15 条：四项结构差异

`LaborLawWomenProtectionRemedies.lean`（21 定理）只做跨法结构对照，**不重算罚则金额**——第 13 条的按人计算与定额区间已由上游 `WomenWorkerPenalty.lean` 完整建模（`per_person_band`、`fixed_band`、`sum_bounds`、`amount_iff`），本模块不重复其算术。

| 差异 | 劳动法第 95 条 | 特别规定第 13、15 条 | 定理 |
|---|---|---|---|
| 要素编排 | 责令改正、罚款、赔偿**合于一条** | 罚则入第 13 条、赔偿入第 15 条，**分置两条** | `measures_split_across_two_articles`、`compensation_moved_to_art15` |
| 主管机关 | 劳动行政部门，**一个** | 人社部门／安全生产监督管理部门，**按违法行为分属两个** | `authority_splits_in_two`、`both_authorities_have_jurisdiction` |
| 罚款金额 | **未规定金额** | 按人 1000 至 5000 元／人；定额 5 万至 30 万元 | `fine_amount_added_by_regulation`、`both_fine_bases_used` |
| 责令内容与阶梯 | 「责令改正」 | 「责令限期改正」「责令限期治理」，情节严重的可责令停止作业或提请关闭 | `deadline_written_into_later_law`、`escalation_three_tiers` |

分置不改变覆盖面：`coverage_preserved` 证明两法覆盖的措施集合相同，差别只在编排位置——前法一条装三样，后法拆成两条。

主管机关那项是关键：第 95 条只写「劳动行政部门」，而第 13 条按违法行为把管辖分给人社部门与安全生产监督管理部门（`competentAuthority` 以违法类别为参数），两个机关都有管辖（`both_authorities_have_jurisdiction`），所以「劳动行政部门」这一单一表述在后法下已经必须拆开。

**本模块刻意不做的两件事**：一是不把按人档与定额档的金额放在同一尺度上比较——两档针对不同违法行为（`basis_is_function_of_violation` 固定「基准由违法类别决定」这一函数性），同一行为只落入一个档；二是不重算任何金额求和。

### 第 72 条与社保法第 57、58 条：实体义务与程序义务的分层

`LaborLawSocialInsuranceRegistration.lean`（21 定理）把三层义务分开：实体缴费义务（劳动法第 72 条第 2 款）、单位主体登记义务（社保法第 57 条第 1 款）、职工参保登记义务（社保法第 58 条第 1 款）。三者各有独立来源与触发事实（`three_layers_have_distinct_sources`、`registration_triggers_differ`）。

**核心定理是 `non_registration_does_not_excuse_contribution`**：同一用工事实下，无论登记与否，缴费义务都成立。这正是第 58 条第 1 款后半那个兜底核定的规范意义——「未办理社会保险登记的，由社会保险经办机构核定其应当缴纳的社会保险费」说明程序设计不是为了给不缴留出口，而是为了在程序缺失时仍能把数额定下来。配套三条固定边界：

- `registration_is_not_necessary`：有用工而未登记，义务仍成立
- `registration_is_not_sufficient`：已登记但无用工，义务不成立
- `duty_and_determination_are_independent`：登记状态改变**数额的确定方式**（已登记按申报、未登记按核定），不改变义务是否成立（`determination_differs`）

两个「三十日」的起算点不同：单位是「成立之日」、职工是「用工之日」，故到期日随各自起算点平移（`employee_deadline_follows_first_work_day`），不能合并计算（`windows_cannot_be_merged`）。

强制与自愿的射程也分开了：第 72 条的「必须」只及于用人单位与其劳动者，第 58 条第 2 款对无雇工个体户、非全日制从业人员、其他灵活就业人员是「自愿」（`mandatory_class_is_singleton` 证强制类恰为职工一类）。

**一处刻意的克制**：实务上单位通常先取得登记证件再为职工办理登记，但第 57、58 条**都没有写这个依赖**。所以本模块只建 `articlesStipulatePrecedence = false`，不推定条文未写的先后关系——把操作顺序写进规范会产生一个原文没有的前置条件。

产假一项需特别区分层次：劳动法第 62 条是**不少于九十日**的法律下限，《女职工劳动保护特别规定》第七条第一款给出**九十八日**的行政法规基准，两者不是同一规则的不同表述（`ninety_days_gap`：九十日满足前者不满足后者，差八日）。

### 几处结构性结论

- **第 36 条两个上限相容**：周上限 2640 分钟的两倍等于日上限 480 分钟的十一倍，故四十四小时恰为每日标准工时乘五点五日，不触碰第 38 条「至少休息一日」的底线；但第 37 条的计件定额一致性本身不保证周平均合规（`art37_six_full_days_breach_weekly_cap`）。
- **第 43 条的作用范围**：即便第 41 条要件齐备、并有第 42 条豁免，对第 61 条第 2 款、第 63 条禁止延长工时的劳动者延长仍然违法（`art43_special_protection_blocks_extension`），故第 43 条不是第四章内部的重申。
- **第 45 条「连续工作」的资格口径由外部规范确定**：条文只说「连续」，未说是否限于同一用人单位，故本方向只建门槛（`art45_threshold_boundary`）与间断重新起算的后果（`art45_interruption_resets_clock`），不建该口径。该口径见人力资源和社会保障部《关于〈企业职工带薪年休假实施办法〉有关问题的复函》（人社厅函〔2009〕149 号）：既包括在同一用人单位连续满 12 个月，也包括在不同用人单位连续满 12 个月。
- **第 79 条程序路径**：任何到诉讼的合法路径都经过仲裁（`litigation_requires_arbitration`），但存在不经调解直接仲裁再起诉的路径（`mediation_is_not_prerequisite`）；第 84 条集体合同争议的协商则是法定前置（`negotiation_required_for_collective_only`）。
- **第 105 条兜底**：其他法律、行政法规已规定处罚时一律转致外部规定，同一行为不得同时依本法与外部法处罚（`external_priority`、`single_source`）。
- **第 107 条不溯及**：1995 年 1 月 1 日当日适用，施行前不适用，适用范围随日期单调扩展（`governed_on_effective_day`、`no_retroactivity`、`governed_monotone`）。

### 与《工会法》的联动

《劳动法》107 条中提及工会的 8 条（第 7、27、30、33、41、80、81、88 条）与《工会法》的逐条比对见 `CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean`：适格主体（劳动法「劳动者」对工会法「以工资收入为主要生活来源」）、意见权覆盖（第 30 条只管解除，工会法第 22 条两款合起来覆盖全部处置类型）、事前通知与答复义务（只见于工会法）、程序时点（劳动法的裁员说明与加班协商是事前程序，工会法第 23 条是事后交涉），以及两处须回落劳动法的空白（未建会时集体合同签订主体、劳动争议调解委员会组成）。

### 建模边界

劳动关系与劳动合同关系的事实认定、严重违纪与严重失职的认定、医疗期与劳动能力鉴定、最低工资的具体标准、社保费率与待遇计发办法、体力劳动强度分级与禁忌劳动目录、特殊工时与年休假天数、罚款幅度、情节严重与重大事故的认定，均由外部规范或事实核定，本方向各模块以参数或布尔事实承载，不内置数值与判准。第 34 条十五日的起算有通用规则可依——《民法通则》第一百五十四条与《民法典》第二百零一条均规定按日计算期间「开始的当日不计入，自下一日开始计算」——本方向以两值参数并列记录两种起算法的算术后果（`art34_counting_convention_diverges`），不据此主张条文缺陷。

### 法源与模型登记

本专题各模块把所依据的条文登记为法源（`@[legal_source]` 的 `statuteText`），并建立完整法律模型
（`@[legal_model]` 的 `statuteModel`）：原文引文、版本日期、解释方法与本模块各项判断
（`moduleJudgments`）绑定在同一处，定理陈述因此可回溯到具体条文的某一款。下表列出各模块登记的条文。

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `LaborArbitrationLimitation.lean` | `cn_06_010` | 2018-12-29 | 第 82 条第 1 款 |
| `LaborContractLawCross.lean` | `cn_06_010` | 2018-12-29 | 第 28 条第 1 款 |
| `LaborLawContractFormation.lean` | `cn_06_010` | 2018-12-29 | 第 19 条第 1 款 |
| `LaborLawContractTermination.lean` | `cn_06_010` | 2018-12-29 | 第 30 条第 1 款 |
| `LaborLawDisputes.lean` | `cn_06_010` | 2018-12-29 | 第 79 条第 1 款 |
| `LaborLawEmploymentPromotion.lean` | `cn_06_010` | 2018-12-29 | 第 12 条第 1 款 |
| `LaborLawGeneralProvisions.lean` | `cn_06_010` | 2018-12-29 | 第 3 条第 1 款 |
| `LaborLawInspection.lean` | `cn_06_010` | 2018-12-29 | 第 86 条第 1 款 |
| `LaborLawLiability.lean` | `cn_06_010` | 2018-12-29 | 第 91 条第 1 款 |
| `LaborLawSafety.lean` | `cn_06_010` | 2018-12-29 | 第 52 条第 1 款 |
| `LaborLawSocialInsurance.lean` | `cn_06_010` | 2018-12-29 | 第 72 条第 1 款 |
| `LaborLawSocialInsuranceRegistration.lean` | `cn_06_010` | 2018-12-29 | 第 72 条第 1 款 |
| `LaborLawSocialInsuranceRemedies.lean` | `cn_06_010` | 2018-12-29 | 第 100 条第 1 款 |
| `LaborLawSupplementary.lean` | `cn_06_010` | 2018-12-29 | 第 106 条第 1 款 |
| `LaborLawVocationalTraining.lean` | `cn_06_010` | 2018-12-29 | 第 66 条第 1 款 |
| `LaborLawWageRemedies.lean` | `cn_06_010` | 2018-12-29 | 第 91 条第 1 款 |
| `LaborLawWages.lean` | `cn_06_010` | 2018-12-29 | 第 46 条第 1 款 |
| `LaborLawWomenMinors.lean` | `cn_06_010` | 2018-12-29 | 第 58 条第 1 款 |
| `LaborLawWomenProtectionRemedies.lean` | `cn_06_010` | 2018-12-29 | 第 95 条第 1 款 |
| `LaborLawWorkingHoursSupplement.lean` | `cn_06_010` | 2018-12-29 | 第 41 条第 1 款 |
| `LaborWorkingTime.lean` | `cn_06_010` | 2018-12-29 | 第 36 条第 1 款 |

未列入本表的模块若涉及其他法规，其法源仍按所引条文在对应专题文档登记；本表只覆盖本专题在本轮
登记为 `@[legal_source]` 的条文。法源编号取自仓库 `reports/national_300_skeleton_index.json` 的
`law_id`，版本日期取该模块建模所依据的修正文本，引文逐字取自 `corpus/` 对应语料。
