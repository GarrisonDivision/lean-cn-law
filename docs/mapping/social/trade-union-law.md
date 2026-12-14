## 工会法的全法结构与组织规模门槛

[《工会法》](https://www.mohrss.gov.cn/xxgk2020/fdzdgknr/zcfg/fl/202011/t20201102_394624.html)（1992 年 4 月 3 日第七届全国人民代表大会第五次会议通过，经 2001 年、2009 年、2021 年三次修正，2021 年修正文本自 2022 年 1 月 1 日起施行）共 7 章 58 条。第一章总则（第 1 至 9 条）、第二章工会组织（第 10 至 19 条）、第三章工会的权利和义务（第 20 至 35 条）、第四章基层工会组织（第 36 至 42 条）、第五章工会的经费和财产（第 43 至 49 条）、第六章法律责任（第 50 至 56 条）、第七章附则（第 57 至 58 条）。

[`TradeUnionLawFull.lean`](../../../CnLaw/Semantics/Social/TradeUnions/TradeUnionLawFull.lean) 把七章的条号区间写成可计算结构，证明条号 1 至 58 与章区间一一对应、无缺口无重叠（`articles_covered`、`chapters_contiguous`、`every_article_has_chapter`、`boundary_articles`），并把自动生成的 58 个结构骨架接入形态证明（`skeleton_endpoints`、`all_sections_single_source`、`all_sections_article_numbers`）。

### 与既有专题模块的分工

`CnLaw/Semantics/Social/TradeUnions/` 下五个模块处理具体条款，本模块补齐全法结构与其余可计算条款：

| 模块 | 处理条款 |
|---|---|
| `Committee.lean` | 第 11 条第 1 款（会员人数与建会形式） |
| `Transfer.lean` | 第 18 条第 1 款、第 52 条第 1 款（工作调动与打击报复） |
| `Funds.lean` | 第 43 条第 1 款第（一）（二）项（会费与百分之二拨缴） |
| `PaymentOrder.lean` | 第 44 条（支付令与强制执行） |
| `Remedies.lean` | 第 53 条第（一）（二）项（责令恢复工作与年收入二倍赔偿） |
| 本模块 | 第 14、16、17、18 条第 2 款、19、41、51、55 条及全法结构 |

上述五个模块只导入 `CnLaw.Kernel.Basic`，条号此前仅由文件头注释声明。本模块用骨架的款数与项数把定位钉成可核验事实：第 11 条五款且带裁量标记（`committee_module_article_shape`）、第 18 与 52 条各两款（`transfer_module_article_shape`）、第 43 条三款且第一款下五项（`funds_module_article_shape`）、第 44 条单款带裁量标记（`payment_order_module_article_shape`）、第 53 条单款下两项（`remedies_module_article_shape`）。六个被覆盖条号分处第二、五、六章（`covered_articles_chapters`），其余 52 条尚无专题语义模型（`uncovered_article_count`）。

### 两处基数不可互换

第 11 条的门槛基数是**会员人数**（二十五人），第 14 条的门槛基数是**职工人数**（二百人）。会员是职工中自愿加入的部分，职工二百人并不推出会员二十五人；第 14 条的原文是"职工二百人以上的企业、事业单位、社会组织的**工会**，可以设专职工会主席"，前提是该单位已建立工会，未建会时该条不适用。

因此"职工二百人、会员二十四人"这一组合同时成立：第 14 条的规模条件满足，第 11 条的"应当建立基层工会委员会"义务却未触发（`two_hundred_staff_twenty_four_members`、`member_base_is_not_staff_base`）。第 11 条在会员不足二十五人时给的是"可以单独建立、可以联合建立、也可以选举组织员一人"三种并列选择，不是义务；两个分支互斥且穷尽（`committee_regime_exhaustive`、`committee_regime_exclusive`），二十四人不触发义务（`committee_not_required_at_24`），二十五人触发（`committee_required_at_25`）。第 14 条的"可以"是授权而非义务，一百九十九人不满足规模条件（`chair_not_at_199`），未建会时规模再大也不触发（`chair_requires_union`）。

### 任期、提议与罢免的门槛算术

第 16 条的任期是**枚举**而非区间：基层工会委员会每届三年或者五年（`grassroots_terms_are_two`），四年不是法定任期（`grassroots_term_four_not_listed`）；地方总工会与产业工会每届五年（`higher_term_is_five`），该数值恰是基层可选任期之一（`higher_term_is_a_grassroots_option`），两处重合不构成冲突。

第 17 条给临时会员大会或会员代表大会设了两条并列的提议路径：基层工会委员会本身，或者"三分之一以上的工会会员"。本模块只对会员提议这一支建模：该门槛含本数，故为向上取整（`proposalThreshold`）——三人时一人即可（`proposal_at_3`），四人时需两人（`proposal_at_4`），一百人时需三十四人（`proposal_at_100`）。门槛确实够三分之一（`proposal_threshold_suffices`），且是最小的——再少一人即不足（`proposal_threshold_tight`）；会员总数恰为三的倍数时整除（`proposal_threshold_exact_on_multiples`）。委员会提议是独立路径，不受会员人数门槛约束。

第 18 条第 2 款"过半数通过"不含半数本身，门槛为半数加一（`recallThreshold`）：一人时需一人（`recall_at_1`），两人时需两人（`recall_at_2`），一百人时需五十一人（`recall_at_100`）。门槛确为过半（`recall_is_strict_majority`）且最小（`recall_is_minimal`）。

### 第 19 条：延长起算日的两种口径

第 19 条对专职与非专职人员给了两种表述：专职"延长期限相当于其任职期间"，非专职"自动延长至任期期满"。法条只写"自任职之日起"，未写延长期限的起算日；最高人民法院《关于在民事审判工作中适用〈中华人民共和国工会法〉若干问题的解释》（法释〔2003〕11 号，法释〔2020〕17 号修正）第二条把专职分支的起算日补为"自上述人员工会职务任职期限届满之日起计算"，延长的期限等于其任职期间。

本模块并列两种口径。**口径 A（法条字面）** 把延长期限接续任职之日尚未履行的合同期限，终点为原合同剩余加实际任职期间（`fullTimeExtendedTerm`），净增恰为实际任职期间（`full_time_net_increase`）。**口径 B（司法解释）** 自任职期限届满日起算，终点为任期剩余加实际任职期间，且不缩短原合同（`judicialExtendedTerm`、`judicial_never_shortens`），净增为届满日加任职期间再减原合同剩余（`judicial_net_increase`）。

设原合同剩余 `c`、任期剩余 `t`、实际任职 `s`，同以任职之日为零点。两口径净增之差恰为 `t - c`，即"任期届满日与原合同到期日之差"（`bases_differ_by_term_gap`）。原合同余 12 个月、任期 36 个月、任满 36 个月且无除外事由时，口径 A 净增 36 个月（总期限 48 个月），口径 B 净增 60 个月（总期限 72 个月），终点分别为第 48 与第 72 个月（`bases_diverge_on_same_facts`、`ends_differ_on_same_facts`）。两者相等当且仅当原合同剩余恰等于任期剩余，即合同到期日与任职届满日重合（`net_increases_agree_iff`）。

非专职分支的完整刻画是：原合同剩余短于任期时延至任期期满（`part_time_extends_when_shorter`），否则保持原期限（`part_time_keeps_when_longer`），任何情形下延后期限都不早于原期限（`part_time_never_shortens`）；同一组事实下专职（口径 B）与非专职的终止时点也不同（`full_time_and_part_time_ends_differ_on_same_facts`）。但书另设两类除外事由——任职期间个人严重过失、达到法定退休年龄（`ExtensionExclusion`）——有除外事由时三种算法算出的延长都不生效，合同期限停在任职之日的剩余月数（`exclusion_blocks_extension`、`exclusion_overrides_both_bases`）。第 19 条语料本身未写起算日，司法解释口径与法条字面读法的差异按两口径并列呈现并登记为待复核事项（`interpretiveGap`），不登记为立法缺陷。

### 与《劳动法》的联动

《劳动法》（1994 年通过，2018 年修正）全文 107 条，其中提及工会的共 8 条：第 7、27、30、33、41、80、81、88 条。与本法逐条比对后，可由原文直接核实的差异有三类（`CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean`）：

| 差异 | 《劳动法》 | 《工会法》 | 核验定理 |
|---|---|---|---|
| 适格主体 | 第 7 条只写"劳动者" | 第 3 条加"以工资收入为主要生活来源" | 本法主体是劳动法主体的真子集（`union_scope_within_labor`、`union_scope_is_strict`） |
| 意见权覆盖 | 第 30 条只覆盖"解除劳动合同" | 第 22 条第 1 款覆盖"处分职工"，第 2 款覆盖"单方面解除" | 两款合起来对全部处置类型不留缺口，且"解除是否算处分"这一解释取任一侧都成立（`union_articles_cover_all`）；在"不解除合同的处分"上严格更宽（`union_strictly_wider`）；只保留任一款都会留下缺口（`advice_clause_alone_leaves_termination_open`、`notice_clause_alone_leaves_reprimand_open`） |
| 事前通知与答复义务 | 第 30 条只写"有权要求重新处理"，无事前通知、无答复义务 | 第 22 条第 2 款要求事先通知理由、研究工会意见并以书面通知处理结果 | 事前通知与答复义务只见于本法（`prior_notice_is_union_only`、`reply_duty_only_in_union_law`） |

两类程序义务只在《劳动法》一侧：裁减人员须提前三十日说明情况并听取意见（第 27 条）、延长工作时间须与工会和劳动者协商（第 41 条），都属于事前程序；本法第 23 条以"违反劳动法律法规规定……侵犯职工劳动权益情形"为前提，属事后交涉，两者不重叠（`procedures_are_labor_only`、`union_remedy_is_after_the_fact`）。

另有两处本法未覆盖、须回落《劳动法》：未建立工会时集体合同的签订主体（第 33 条第 2 款，`no_union_falls_back_to_labor`）、劳动争议调解委员会的组成与主任（第 80 条规定三方代表齐备且主任由工会代表担任，本法第 29 条第 1 款只写"参加"，`union_clause_alone_insufficient`）。

### 工时、休息与仲裁时效

《劳动法》第 36、38、39、42 条与《劳动争议调解仲裁法》第 27、43 条的可计算部分由两个模块承载。

`LaborWorkingTime.lean`：第 36 条的两个上限彼此相容——周上限 2640 分钟的两倍等于日上限 480 分钟的十一倍，即四十四小时恰为每日标准工时乘以五点五日，因此不触碰第 38 条"每周至少休息一日"的底线（`caps_consistent`、`weekly_cap_leaves_rest_day`）。后段约束的是核算周期内的平均值，单周超过四十四小时本身不违反（`single_week_over_cap_allowed`）。第 38 条以"工作天数不超过六日"表达（`six_working_days_satisfy`、`seven_working_days_violate`），并给出工作天数与休息天数的互补关系（`rest_days_from_worked`）；第 39 条的变通须经劳动行政部门批准（`alternative_needs_approval`）。第 42 条的三类情形与"不属于任何一类"构成穷尽划分，不存在第四类豁免（`art42_grounds_partition`）；援引任一情形时第 41 条上限不再适用（`art42_suspends_caps`），但上限数值本身不变（`art42_does_not_change_monthly_cap`）。

`LaborArbitrationLimitation.lean`：申请仲裁的时效期间由《劳动法》第 82 条的六十日改为《劳动争议调解仲裁法》第 27 条的一年，延长 305 日（`extension_days`）；起算点由"劳动争议发生之日"改为"知道或者应当知道其权利被侵害之日"。按一年期间已过时效的，按六十日期间必然也早已过（`one_year_expired_implies_sixty_days_expired`），反向不成立，第 100 日即为反例（`window_widened`）。第 27 条第 2、3 款的中断与中止都不会缩短可用期间（`interruption_extends_capacity`、`suspension_extends_capacity`）；第 4 款的拖欠劳动报酬争议在劳动关系存续期间不受一年限制（`wage_arrear_exempt_while_employed`），劳动关系终止后回到一年（`termination_starts_one_year_clock`）。裁决期限由第 82 条的一般六十日改为第 43 条的四十五日加延期十五日，上限恰好相同（`award_ceiling_unchanged`、`award_never_exceeds_sixty`）。

### 监督与经费

`UnionSupervisionFinance.lean`：第 20 条的纠正权以存在违反职工代表大会制度为前提（`no_violation_no_correction_right`），第二款的办理义务以法律、法规有规定为前提，法律未规定时不施加义务（`no_statute_no_duty`）。第 24 条的"同时设计、同时施工、同时投产使用"三环节缺一不可（`missing_link_fails`），且对工会意见的回应要求书面通知；第 25 条只要求"及时研究答复"，书面义务不见于该条（`written_notice_only_in_art24`），但危及职工生命安全时义务升为"必须及时作出处理决定"（`imminent_danger_imposes_stronger_duty`）。第 43 条的五项经费来源构成穷尽列举（`funding_sources_exhaustive`），税前列支只适用于用人单位按工资总额百分之二拨缴的部分（`pre_tax_only_for_employer_contribution`）。第 45 条的经费独立、预算、决算、经费审查委员会四要件缺一不可（`missing_any_requirement_unlawful`）。第 47 条的侵占、挪用、任意调拨三类禁止构成穷尽列举（`interference_types_exhaustive`）。

### 跨条援引与其余可计算条款

第 51 条援引第 3 条（参加和组织工会的权利）与第 12 条（建立须报上级批准、上级工会可派员帮助指导），两条被援引的实体条款分处第一章与第二章（`art51_cites_across_chapters`），援引条号都在全文范围内（`art51_cited_in_range`）。第 55 条援引第 47 条（经费和财产不得侵占、挪用、任意调拨），后者属第五章（`art55_cites_art47`）。第 38 条援引第 36、37 条，三者同处第四章（`art38_cites_same_chapter`）。第 19 条的保护与第 53 条的救济分处第二章与第六章（`protection_and_remedy_in_different_chapters`）。

第 41 条第 2 款允许基层工会非专职委员每月占用生产或者工作时间从事工会工作不超过三个工作日（`three_days_within`），四个工作日越界（`four_days_beyond`）。第 58 条明定本法自公布之日起施行、1950 年 6 月 29 日中央人民政府颁布的《工会法》同时废止（`prior_law_predates_current`）；第 57 条把机关工会的实施办法授权给中华全国总工会会同有关国家机关制定（`agency_union_rules_delegated`）。

是否成立工会、会员名册、工资总额、任职期间起止、何为"无正当理由"与"情节严重"，均由外部核定，不在本模块建模。

### 法源与模型登记

本专题各模块把所依据的条文登记为法源（`@[legal_source]` 的 `statuteText`），并建立完整法律模型
（`@[legal_model]` 的 `statuteModel`）：原文引文、版本日期、解释方法与本模块各项判断
（`moduleJudgments`）绑定在同一处，定理陈述因此可回溯到具体条文的某一款。下表列出各模块登记的条文。

| 模块 | 法源编号 | 版本 | 登记条文 |
|---|---|---|---|
| `TradeUnionLawFull.lean` | `cn_06_006` | 2021-12-24 | 第 19 条第 1 款 |
| `UnionLaborLawCross.lean` | `cn_06_006` | 2021-12-24 | 第 22 条第 1 款 |
| `UnionSupervisionFinance.lean` | `cn_06_006` | 2021-12-24 | 第 20 条第 1 款 |

未列入本表的模块若涉及其他法规，其法源仍按所引条文在对应专题文档登记；本表只覆盖本专题在本轮
登记为 `@[legal_source]` 的条文。法源编号取自仓库 `reports/national_300_skeleton_index.json` 的
`law_id`，版本日期取该模块建模所依据的修正文本，引文逐字取自 `corpus/` 对应语料。
