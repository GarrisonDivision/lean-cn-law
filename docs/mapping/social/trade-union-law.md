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

### 跨条援引与其余可计算条款

第 51 条援引第 3 条（参加和组织工会的权利）与第 12 条（建立须报上级批准、上级工会可派员帮助指导），两条被援引的实体条款分处第一章与第二章（`art51_cites_across_chapters`），援引条号都在全文范围内（`art51_cited_in_range`）。第 55 条援引第 47 条（经费和财产不得侵占、挪用、任意调拨），后者属第五章（`art55_cites_art47`）。第 38 条援引第 36、37 条，三者同处第四章（`art38_cites_same_chapter`）。第 19 条的保护与第 53 条的救济分处第二章与第六章（`protection_and_remedy_in_different_chapters`）。

第 41 条第 2 款允许基层工会非专职委员每月占用生产或者工作时间从事工会工作不超过三个工作日（`three_days_within`），四个工作日越界（`four_days_beyond`）。第 58 条明定本法自公布之日起施行、1950 年 6 月 29 日中央人民政府颁布的《工会法》同时废止（`prior_law_predates_current`）；第 57 条把机关工会的实施办法授权给中华全国总工会会同有关国家机关制定（`agency_union_rules_delegated`）。

是否成立工会、会员名册、工资总额、任职期间起止、何为"无正当理由"与"情节严重"，均由外部核定，不在本模块建模。
