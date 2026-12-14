## Structure, computable provisions and cross-statute differences in the Labour Law

The [Labour Law of the People's Republic of China](https://www.mohrss.gov.cn/xxgk2020/fdzdgknr/zcfg/fl/202011/t20201102_394625.html) (adopted 5 July 1994 by the Standing Committee of the Eighth National People's Congress, amended in 2009 and 2018) has 13 chapters and 107 articles: Chapter I General Provisions (Articles 1 to 9), Chapter II Promotion of Employment (Articles 10 to 15), Chapter III Labour Contracts and Collective Contracts (Articles 16 to 35), Chapter IV Working Hours, Rest and Leave (Articles 36 to 45), Chapter V Wages (Articles 46 to 51), Chapter VI Labour Safety and Health (Articles 52 to 57), Chapter VII Special Protection for Female Employees and Underage Workers (Articles 58 to 65), Chapter VIII Vocational Training (Articles 66 to 69), Chapter IX Social Insurance and Welfare (Articles 70 to 76), Chapter X Labour Disputes (Articles 77 to 84), Chapter XI Supervision and Inspection (Articles 85 to 88), Chapter XII Legal Liability (Articles 89 to 105), Chapter XIII Supplementary Provisions (Articles 106 to 107).

Of the 107 articles, 103 have semantic models. Articles 1, 4, 5 and 6 are declaratory — legislative purpose, threshold-free statements and "advocate and encourage" language — and do not take the form of constitutive requirements; the reasons for not modelling them are stated article by article.

### Module allocation

| Module | Articles | Theorems |
|---|---|---|
| `LaborLawGeneralProvisions.lean` | Articles 2, 3, 7, 8, 9 (Articles 1, 4, 5, 6 not modelled) | 28 |
| `LaborLawEmploymentPromotion.lean` | Articles 10 to 14 (Article 15(2) delegates to `ChildLaborHiring.lean`) | 25 |
| `LaborLawContractFormation.lean` | Articles 16 to 27 | 86 |
| `LaborLawContractTermination.lean` | Articles 28 to 35 | 42 |
| `LaborLawWorkingHoursSupplement.lean` | Articles 37, 40, 43, 45 | 31 |
| `LaborLawWages.lean` | Articles 46 to 51 | 32 |
| `LaborLawSafety.lean` | Articles 52 to 57 | 22 |
| `LaborLawWomenMinors.lean` | Articles 58 to 65 | 20 |
| `LaborLawVocationalTraining.lean` | Articles 66 to 69 | 23 |
| `LaborLawSocialInsurance.lean` | Articles 70 to 76 | 40 |
| `LaborLawDisputes.lean` | Articles 77 to 81, 83, 84 (Article 82 delegates to `LaborArbitrationLimitation.lean`) | 45 |
| `LaborLawInspection.lean` | Articles 85 to 88 | 17 |
| `LaborLawLiability.lean` | Articles 89 to 105 | 34 |
| `LaborLawSupplementary.lean` | Articles 106, 107 | 16 |
| `LaborWorkingTime.lean` (existing) | Articles 36, 38, 39, 42 | 14 |
| `OvertimeHoursCap.lean` (existing) | Article 41 | — |
| `Overtime.lean` (existing) | Article 44 | — |
| `LaborArbitrationLimitation.lean` (existing) | Article 82 limitation period and Article 43 award period | 12 |
| `ChildLaborHiring.lean` (existing) | Article 15(2) | — |

### Division of labour with the existing Labour Contract Law models

More than forty modules already exist for the Labour Contract Law, covering probation tiers, economic compensation, compensation for unlawful termination, redundancy thresholds, non-compete restrictions and double wages for failure to conclude a written contract. The 14 modules here **rebuild none of that substance** and do only three things: first, provisions unique to the Labour Law (working-hour caps, piece-rate quotas, monthly payment, shift prohibitions during the three protected periods for female employees, supervision and inspection powers, legal-liability mapping); second, **cross-statute difference theorems**, for example the dominance of Article 21's flat six-month cap over the later statute's tiered caps and the condition for their equality (`laborLaw_cap_dominates_lcl`, `cap_equal_iff`), the two-way difference between Article 25's four grounds and Article 39 of the later statute's six (`lcl39_two_extra_grounds`, `art25_breach_scope_wider`), the strength relation between Article 20's renewal after ten years and Article 14(1) of the later statute (`laborLaw_renewal_implies_lcl`, `lcl_renewal_strictly_stronger`), and "priority in employment" under Article 27 versus "priority in retention" under the later statute (`retention_gap`); third, reuse of constants from the later statute's `Basic.lean` via `open` rather than duplicating them.

### Systematic comparison across the overlapping area

`LaborContractLawCross.lean` reduces each rule difference between the two statutes to a computable decision and fixes the direction of the difference (18 theorems). After running the four self-checks of the anti-manufactured-defect rule, the overlapping area contains **no** case where the same facts, the same subject and the same conclusion are inverted with the later statute silent, and no step that both statutes leave uncovered yet necessarily occurs. Every difference is substitution, refinement or expansion by the later statute — ordinary generational evolution — so the module registers no defect at all.

| Matter | Labour Law | Labour Contract Law | Direction | Theorem |
|---|---|---|---|---|
| Medical-period protection | Article 29(2): "illness or injury" | Article 42(3): "illness or **non-work-related** injury" | narrowed | `art29_protects_where_art42_does_not` |
| Grounds of termination | Article 23 includes "a termination condition agreed by the parties" | Article 44 lists six statutory grounds only | agreed condition dropped | `agreed_condition_has_no_art44_counterpart` |
| Economic compensation | Article 28 covers Articles 24, 26, 27 only | Article 46 lists seven items | expanded | `art46_compensates_worker_resignation`, `art46_never_narrower` |
| Liquidated damages | Article 19(7) makes breach liability a mandatory clause | Article 25 permits only service period and non-compete | narrowed | `other_ground_penalty_forbidden_only_by_later_law` |
| Collective-agreement floor | Article 35 compares only against the collective agreement | Article 55 adds "not below the local minimum standard" | added floor | `collective_below_local_minimum`, `sole_divergence_point` |

Two points deserve attention. First, the gap in medical-period protection falls on work-related injury that has not been assessed as total or partial loss of work capacity and is still within the medical period: protected under Article 29, outside Article 42's scope (`art29_protects_where_art42_does_not`), while the later statute's protected set is a subset of the earlier one (`art42_protects_implies_art29`) — the narrowing is one-directional. Second, the expansion of compensation is likewise one-directional (`no_regression_in_compensation`): every ground the earlier statute compensates the later one compensates too, and it adds "resignation under Article 38" and "expiry of a fixed-term contract".

### Bridge theorems against the three existing topics

Upstream already has three topic models for the Labour Law. This direction never rebuilds them; it pins the constants on both sides with bridge theorems, so that a drift on either side makes the bridge fail:

| Upstream module | Articles | Bridges in this direction | What is pinned |
|---|---|---|---|
| `OvertimeHoursCap.lean` | Article 41 | `LaborWorkingTime.art41_caps_default`, `art42_does_not_change_monthly_cap`; `LaborLawWorkingHoursSupplement` reuses `assessOvertimeLegality` directly | The 1 / 3 / 36 hour caps do not shift; the Article 42 exemption suspends the caps but does not change the monthly cap itself |
| `Overtime.lean` | Article 44 | `art44_rates_match_overtime_module`, `art44_minimum_amounts_use_declared_rates`, `art44_compensatory_rest_branch_is_zero` | 150 / 200 / 300 correspond one-to-one with the 3 / 4 / 6 of `rateTwice`; the amount layer `minimumFen` uses the same multipliers; the compensatory-rest branch being zero also agrees |
| `ChildLaborHiring.lean` | Article 15 | Not rebuilt; Article 15(2) points to that module | The prohibition on hiring under sixteen is not re-modelled here |

All three bridges are closed by `by decide` or by citing upstream theorems directly, with no new axiom. The Article 44 bridge matters most: this direction declares percentages while upstream declares doubled multipliers, two different representations, and `art44_percent_doubled_rate_cross_check` fixes them by cross-multiplication (2 × 150 = 3 × 100) instead of division, so no rounding can enter.

### Article 91 against Labour Contract Law Article 85: four differences in one institution

`LaborLawWageRemedies.lean` (28 theorems) reduces the differences between Article 91 and Article 85 to computable decisions. Both provisions list the same situations and order administrative payment, yet all four of the following differ:

| Difference | Labour Law Article 91 | Labour Contract Law Article 85 | Theorem |
|---|---|---|---|
| Item order | overtime pay at (2), minimum wage at (3) | minimum wage at (2), overtime pay at (3) | `item_index_ordering_diverges`, `second_item_is_different_matter` |
| Trigger | ordering follows the finding, no overdue precondition | order payment within a deadline first; extra damages only on overdue | `overdue_gate_introduced_by_later_law` |
| Nature of damages | "may order damages", discretionary, no rate | "shall order ... fifty to one hundred per cent of the amount due", mandatory with a band | `damages_strength_changes`, `extra_damages_band_is_nondegenerate` |
| Scope of item (4) | only "rescission of the contract" | "rescission **or termination**" | `termination_added_as_covered_exit`, `art85_fourth_never_narrower` |

The first is the easiest to get wrong: both statutes list four items and both mention overtime pay and minimum wage, but **the item numbers are swapped**. `second_item_is_different_matter` proves that mapping by item number conflates two different matters — Article 91(2) is overtime pay while Article 85(2) is minimum wage.

The damages band is expressed by cross-multiplication (`withinExtraDamagesBand`: `2×y ≥ p ∧ y ≤ p`), with four theorems fixing that both endpoints are reachable and both overflows are not, so no division and no rounding enters.

**Link to Article 44**: the subject matter of Article 91(2) is "remuneration for extended working time", and all three overtime categories of Article 44 fall within its scope — though the rest-day category is conditional on "no compensatory rest being arranged", so that category's scope carries a condition (`unconditional_categories_always_pay`, `rest_day_pay_requires_cannot_arrange`, `art91_second_limb_covers_all_art44`). This is precisely the normative basis on which Article 85(3) "arranging overtime without paying overtime pay" overlaps substantively with Article 26(1) of the Labour Security Inspection Regulation "withholding or unjustifiably delaying wages" — overtime pay is not listed separately in the Regulation, but by the reference chain of Articles 44 and 91 it counts as remuneration.

### Article 100 against Social Insurance Law Articles 63 and 86: one hollow shell, six fillings

Article 100 of the Labour Law says only: "Where an employer, without justified reason, fails to pay social insurance contributions, the labour administrative department shall order it to pay within a time limit; where it still fails to pay after the deadline, a late fee may be charged." Every enforcement instrument is supplied by Articles 63 and 86 of the Social Insurance Law. `LaborLawSocialInsuranceRemedies.lean` (25 theorems) reduces the six differences to computable decisions:

| Difference | Labour Law Article 100 | Social Insurance Law Articles 86, 63 | Theorem |
|---|---|---|---|
| Competent authority | labour administrative department | social insurance premium collection agency | `article_tool_assignment` |
| Trigger | "without justified reason", a subjective element | "fails to pay on time and in full", purely objective | `objective_trigger_drops_subjective_element` |
| Order content | pay within a time limit | pay **or make up the shortfall** (partial payment is covered) | `supplement_added_for_partial_payment`, `art86_order_never_narrower` |
| Late fee | "may" charge, no rate, no starting point | "from the date of arrears, five ten-thousandths per day", mandatory | `art100_leaves_late_fee_open`, `art86_fills_all_three_gaps` |
| Fine | none | where still unpaid after the deadline, one to three times the amount in arrears | `fine_added_by_later_law`, `fine_band_nondegenerate` |
| Enforcement | none | Article 63 in three layers: account inquiry and transfer application, then guarantee or deferred-payment agreement, then court seizure and auction | `enforcement_chain_added_by_later_law`, `enforcement_order_fixed` |

**The trigger is the easiest to overlook**: Article 100 says "without justified reason", asking why; Article 86 says "fails to pay on time and in full", looking only at the objective state. On the same facts — a justified reason but late and short payment — the earlier provision does not apply while the later one does, fixed by `objective_trigger_drops_subjective_element`.

The late-fee arithmetic is expressed as a numerator identity rather than a division: `lateFeeExact p n = p * n * 5`, so `one_year_fee_numerator` states directly that 365 days yield 1825 times the principal, i.e. 18.25% annualised. `fee_strictly_increases_with_days` proves the fee is strictly increasing in the number of days when the principal is positive — the formal statement of "the longer the arrears, the dearer".

Article 63's three layers are modelled by ordering dependencies (`enforcement_order_fixed`: inquiry before transfer, transfer before guarantee, guarantee before auction), and Articles 63 and 86 are two different instruments — the former governs how the money is collected, the latter how much is charged when it is not (`two_burdens_are_cumulative`). Article 100 has neither.

**The earlier provision has not been expressly repealed**; both remain in force, and this module treats it as the later statute filling a hollow shell rather than registering a conflict.

### Article 95 against the Special Provisions on Labour Protection for Women Workers, Articles 13 and 15: four structural differences

`LaborLawWomenProtectionRemedies.lean` (21 theorems) does structural comparison only and **recomputes no penalty amount** — the per-person and lump-sum bands of Article 13 are already fully modelled upstream by `WomenWorkerPenalty.lean` (`per_person_band`, `fixed_band`, `sum_bounds`, `amount_iff`), and this module does not duplicate that arithmetic.

| Difference | Labour Law Article 95 | Special Provisions Articles 13, 15 | Theorem |
|---|---|---|---|
| Grouping of elements | correction order, fine and compensation **in one article** | penalty in Article 13, compensation in Article 15, **split across two** | `measures_split_across_two_articles`, `compensation_moved_to_art15` |
| Competent authority | labour administrative department, **one** | human resources and social security / work safety, **split by type of violation** | `authority_splits_in_two`, `both_authorities_have_jurisdiction` |
| Fine amount | **none stated** | 1000 to 5000 yuan per affected worker; 50,000 to 300,000 yuan lump sum | `fine_amount_added_by_regulation`, `both_fine_bases_used` |
| Order content and escalation | "order correction" | "order correction within a time limit", "order treatment within a time limit", plus stopping operations or requesting closure where serious | `deadline_written_into_later_law`, `escalation_three_tiers` |

Splitting does not change coverage: `coverage_preserved` proves both statutes cover the same set of measures, differing only in where they are placed — the earlier packs three into one article, the later spreads them over two.

The authority item is the important one: Article 95 says only "labour administrative department", whereas Article 13 allocates jurisdiction by type of violation between human resources and social security and work safety (`competentAuthority` is parameterised by violation class), and both authorities do have jurisdiction (`both_authorities_have_jurisdiction`), so the single expression "labour administrative department" must already be split under the later statute.

**Two things this module deliberately does not do**: it does not place per-person and lump-sum amounts on one scale — the two bands target different violations (`basis_is_function_of_violation` fixes that the basis is a function of the violation class), and one violation falls into one band only; and it recomputes no amount summation.

### Article 72 against Social Insurance Law Articles 57 and 58: substantive duty against procedural duty

`LaborLawSocialInsuranceRegistration.lean` (21 theorems) separates three layers: the substantive contribution duty (Labour Law Article 72(2)), the entity's own registration duty (Social Insurance Law Article 57(1)), and the duty to register employees (Article 58(1)). Each has its own source and its own triggering fact (`three_layers_have_distinct_sources`, `registration_triggers_differ`).

**The central theorem is `non_registration_does_not_excuse_contribution`**: given the same employment, the contribution duty holds whether or not registration has been made. This is precisely the normative point of the fallback assessment in the second sentence of Article 58(1) — "where social insurance registration has not been made, the social insurance agency shall assess the contributions payable" shows that the procedural design does not open an exit from paying, but secures the amount even when the procedure is missing. Three companion theorems fix the boundaries:

- `registration_is_not_necessary`: employment without registration still creates the duty
- `registration_is_not_sufficient`: registration without employment creates no duty
- `duty_and_determination_are_independent`: the registration state changes **how the amount is determined** (by declaration when registered, by assessment when not), not whether the duty exists (`determination_differs`)

The two thirty-day windows start from different points — the entity's from the date of establishment, the employee's from the first day of work — so each deadline shifts with its own start point (`employee_deadline_follows_first_work_day`) and the two cannot be merged (`windows_cannot_be_merged`).

The mandatory and voluntary scopes are separated as well: the "must" of Article 72 reaches only employers and their workers, while Article 58(2) makes participation "voluntary" for self-employed persons without employees, part-time workers not covered by an employer, and other flexible workers (`mandatory_class_is_singleton` proves the mandatory class is exactly employees).

**One deliberate restraint**: in practice an entity usually obtains its registration certificate before registering employees, but neither Article 57 nor Article 58 states that dependency. The module therefore only records `articlesStipulatePrecedence = false` and does not assume a precedence the text does not state — writing operational order into the norm would create a precondition the source does not contain.

Maternity leave needs to be layered explicitly: Article 62 of the Labour Law sets a statutory **floor of not less than ninety days**, while Article 7(1) of the Special Provisions on Labour Protection for Female Employees gives an administrative-regulation baseline of **ninety-eight days**. These are not two expressions of one rule — ninety days satisfies the former and fails the latter, a gap of eight days (`ninety_days_gap`).

### Structural findings

- **The two caps in Article 36 are consistent**: twice the weekly cap of 2640 minutes equals eleven times the daily cap of 480 minutes, so forty-four hours is exactly the daily standard times five and a half days and does not touch the Article 38 floor of at least one rest day per week; but the piece-rate consistency required by Article 37 does not by itself guarantee compliance with the weekly average (`art37_six_full_days_breach_weekly_cap`).
- **Scope of Article 43**: even with the Article 41 requirements satisfied and an Article 42 exemption available, extending hours for workers covered by the prohibitions in Article 61(2) and Article 63 remains unlawful (`art43_special_protection_blocks_extension`), so Article 43 is not a restatement within Chapter IV.
- **The qualifying standard for "continuous work" under Article 45 is set by external rules**: the article says only "continuous" and does not say whether the same employer is required, so this direction models only the threshold (`art45_threshold_boundary`) and the consequence that a break restarts the clock (`art45_interruption_resets_clock`). The standard itself appears in the Ministry of Human Resources and Social Security reply on the measures for paid annual leave (Ren She Ting Han [2009] No. 149): twelve continuous months with the same employer and twelve continuous months across different employers both count.
- **Procedural path under Article 79**: every lawful route to litigation passes through arbitration (`litigation_requires_arbitration`), yet a route exists from arbitration to suit without mediation (`mediation_is_not_prerequisite`); for collective-contract disputes under Article 84, negotiation is a statutory precondition (`negotiation_required_for_collective_only`).
- **Article 105 as a fallback**: where another statute or administrative regulation already provides a penalty, the reference is external and the same act may not be punished under both this Law and the external rule (`external_priority`, `single_source`).
- **Article 107 is not retroactive**: it applies on 1 January 1995 itself, does not reach conduct before commencement, and the scope of application expands monotonically with the date (`governed_on_effective_day`, `no_retroactivity`, `governed_monotone`).

### Linkage with the Trade Union Law

The eight articles of the Labour Law that mention trade unions (Articles 7, 27, 30, 33, 41, 80, 81, 88) are compared article by article with the Trade Union Law in `CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean`: qualifying subject (the Labour Law's "worker" against the Trade Union Law's "persons whose main source of livelihood is wage income"), the reach of the right to comment (Article 30 covers only termination, whereas the two paragraphs of Article 22 of the Trade Union Law together cover every type of measure), prior notice and the duty to reply (found only in the Trade Union Law), the timing of procedure (the redundancy explanation and overtime consultation in the Labour Law are ex ante, while Article 23 of the Trade Union Law is ex post negotiation), and the two gaps that must fall back to the Labour Law (the party concluding a collective contract where no union is established, and the composition of the labour-dispute mediation committee).

### Modelling boundaries

Fact-finding on labour relations and labour-contract relations, the determination of serious breach of discipline and serious dereliction of duty, medical periods and capacity assessments, specific minimum-wage standards, social-insurance contribution rates and benefit formulas, physical labour intensity grading and the catalogue of prohibited work, special working-hour systems and annual-leave days, fine ranges, and the determination of "serious circumstances" and "major accidents" are all supplied by external rules or fact-finding. Every module in this direction carries them as parameters or Boolean facts and builds in neither values nor criteria. The starting point of the fifteen-day period in Article 34 has a general rule to fall back on — both Article 154 of the General Principles of Civil Law and Article 201 of the Civil Code provide that, for periods counted in days, the opening day is not counted and counting begins the next day — so this direction carries both counting conventions side by side and records their arithmetic consequences (`art34_counting_convention_diverges`) without asserting a textual defect.

### Source and legal-model registration

Each module in this topic registers the provision it relies on as a source
(`statuteText`, tagged `@[legal_source]`) and builds a complete legal model
(`statuteModel`, tagged `@[legal_model]`), binding the verbatim quotation, the
edition date, the interpretive methods and the module's own computed judgments
(`moduleJudgments`) in one place, so every theorem statement resolves to a
specific paragraph of a specific edition. The table lists the registered
provision per module.

| Module | Source ID | Edition | Provision |
|---|---|---|---|
| `LaborArbitrationLimitation.lean` | `cn_06_010` | 2018-12-29 | Art. 82, para. 1 |
| `LaborContractLawCross.lean` | `cn_06_010` | 2018-12-29 | Art. 28, para. 1 |
| `LaborLawContractFormation.lean` | `cn_06_010` | 2018-12-29 | Art. 19, para. 1 |
| `LaborLawContractTermination.lean` | `cn_06_010` | 2018-12-29 | Art. 30, para. 1 |
| `LaborLawDisputes.lean` | `cn_06_010` | 2018-12-29 | Art. 79, para. 1 |
| `LaborLawEmploymentPromotion.lean` | `cn_06_010` | 2018-12-29 | Art. 12, para. 1 |
| `LaborLawGeneralProvisions.lean` | `cn_06_010` | 2018-12-29 | Art. 3, para. 1 |
| `LaborLawInspection.lean` | `cn_06_010` | 2018-12-29 | Art. 86, para. 1 |
| `LaborLawLiability.lean` | `cn_06_010` | 2018-12-29 | Art. 91, para. 1 |
| `LaborLawSafety.lean` | `cn_06_010` | 2018-12-29 | Art. 52, para. 1 |
| `LaborLawSocialInsurance.lean` | `cn_06_010` | 2018-12-29 | Art. 72, para. 1 |
| `LaborLawSocialInsuranceRegistration.lean` | `cn_06_010` | 2018-12-29 | Art. 72, para. 1 |
| `LaborLawSocialInsuranceRemedies.lean` | `cn_06_010` | 2018-12-29 | Art. 100, para. 1 |
| `LaborLawSupplementary.lean` | `cn_06_010` | 2018-12-29 | Art. 106, para. 1 |
| `LaborLawVocationalTraining.lean` | `cn_06_010` | 2018-12-29 | Art. 66, para. 1 |
| `LaborLawWageRemedies.lean` | `cn_06_010` | 2018-12-29 | Art. 91, para. 1 |
| `LaborLawWages.lean` | `cn_06_010` | 2018-12-29 | Art. 46, para. 1 |
| `LaborLawWomenMinors.lean` | `cn_06_010` | 2018-12-29 | Art. 58, para. 1 |
| `LaborLawWomenProtectionRemedies.lean` | `cn_06_010` | 2018-12-29 | Art. 95, para. 1 |
| `LaborLawWorkingHoursSupplement.lean` | `cn_06_010` | 2018-12-29 | Art. 41, para. 1 |
| `LaborWorkingTime.lean` | `cn_06_010` | 2018-12-29 | Art. 36, para. 1 |

Modules that rely on other statutes keep their source registration in the matching
topic document; this table covers only the provisions registered as `@[legal_source]`
in the current round. Source IDs follow `law_id` in
`reports/national_300_skeleton_index.json`; the edition date is that of the amended
text the module models, and every quotation is taken verbatim from the matching
`corpus/` file.
