## Whole-Statute Structure and Organisation-Size Thresholds under the Trade Union Law

The [Trade Union Law](https://www.mohrss.gov.cn/xxgk2020/fdzdgknr/zcfg/fl/202011/t20201102_394624.html) (adopted April 3, 1992 by the Fifth Session of the Seventh National People's Congress, amended in 2001, 2009 and 2021, with the 2021 text in force since January 1, 2022) has 7 chapters and 58 articles. Chapter 1 General Provisions (articles 1 to 9), Chapter 2 Trade Union Organisations (articles 10 to 19), Chapter 3 Rights and Obligations of Trade Unions (articles 20 to 35), Chapter 4 Grassroots Trade Union Organisations (articles 36 to 42), Chapter 5 Funds and Property of Trade Unions (articles 43 to 49), Chapter 6 Legal Liability (articles 50 to 56), Chapter 7 Supplementary Provisions (articles 57 to 58).

[`TradeUnionLawFull.lean`](../../../../CnLaw/Semantics/Social/TradeUnions/TradeUnionLawFull.lean) encodes the article intervals of all seven chapters as computable structure, proving that articles 1 to 58 map one-to-one onto the chapter intervals with no gap and no overlap (`articles_covered`, `chapters_contiguous`, `every_article_has_chapter`, `boundary_articles`), and connects the 58 generated structural skeletons to the shape proofs (`skeleton_endpoints`, `all_sections_single_source`, `all_sections_article_numbers`).

### Division of labour with the existing topical modules

Five modules under `CnLaw/Semantics/Social/TradeUnions/` cover specific provisions; this module supplies the whole-statute structure and the remaining computable provisions:

| Module | Provisions covered |
|---|---|
| `Committee.lean` | Article 11 paragraph 1 (membership numbers and forms of organisation) |
| `Transfer.lean` | Article 18 paragraph 1, Article 52 paragraph 1 (job transfer and retaliation) |
| `Funds.lean` | Article 43 paragraph 1 items (1) and (2) (membership dues and the two-percent contribution) |
| `PaymentOrder.lean` | Article 44 (payment order and enforcement) |
| `Remedies.lean` | Article 53 items (1) and (2) (reinstatement and twice annual income) |
| This module | Articles 14, 16, 17, 18 paragraph 2, 19, 41, 51, 55, plus the whole-statute structure |

Those five modules import only `CnLaw.Kernel.Basic`, so their article numbers were previously asserted by file-header comments alone. This module pins the locations with the skeleton's paragraph and item counts: Article 11 has five paragraphs and carries a discretion tag (`committee_module_article_shape`), Articles 18 and 52 have two paragraphs each (`transfer_module_article_shape`), Article 43 has three paragraphs with five items under paragraph 1 (`funds_module_article_shape`), Article 44 is a single tagged paragraph (`payment_order_module_article_shape`), and Article 53 is a single paragraph with two items (`remedies_module_article_shape`). The six covered articles sit in Chapters 2, 5 and 6 (`covered_articles_chapters`); the remaining 52 articles have no topical semantic model yet (`uncovered_article_count`).

### Two bases that cannot be substituted for each other

Article 11 uses **membership count** (twenty-five) as its threshold base, while Article 14 uses **staff count** (two hundred). Members are the part of the staff that joined voluntarily, so two hundred staff do not imply twenty-five members. Article 14 reads "the **trade union** of an enterprise, public institution or social organisation with two hundred or more staff may appoint a full-time union chair", so an established union is a precondition; where no union exists the article does not apply.

Hence "two hundred staff and twenty-four members" is a consistent combination: the Article 14 size condition is met while the Article 11 duty to establish a grassroots committee is not triggered (`two_hundred_staff_twenty_four_members`, `member_base_is_not_staff_base`). Below twenty-five members Article 11 offers three parallel options — establish separately, establish jointly, or elect one organiser — rather than a duty; the two branches are exclusive and exhaustive (`committee_regime_exhaustive`, `committee_regime_exclusive`), twenty-four members trigger no duty (`committee_not_required_at_24`) and twenty-five do (`committee_required_at_25`). The "may" in Article 14 is an authorisation, not a duty: 199 staff fail the size condition (`chair_not_at_199`), and without an established union no size triggers it (`chair_requires_union`).

### Threshold arithmetic for terms, proposals and recall

Article 16 makes the term an **enumeration** rather than an interval: a grassroots committee serves three or five years (`grassroots_terms_are_two`), four years is not a lawful term (`grassroots_term_four_not_listed`), and local federations and industrial unions serve five years (`higher_term_is_five`), which happens to be one of the grassroots options (`higher_term_is_a_grassroots_option`); the overlap is not a conflict.

Article 17 gives two parallel routes to a temporary members' meeting or delegates' meeting: the grassroots committee itself, or "one third or more" of the members. This module models only the members' route: the threshold is inclusive, so it rounds up (`proposalThreshold`) — one member suffices out of three (`proposal_at_3`), two out of four (`proposal_at_4`), thirty-four out of one hundred (`proposal_at_100`). The threshold really reaches one third (`proposal_threshold_suffices`) and is minimal — one member fewer falls short (`proposal_threshold_tight`); it divides exactly when the membership is a multiple of three (`proposal_threshold_exact_on_multiples`). A proposal by the committee is an independent route and is not subject to the membership threshold.

Article 18 paragraph 2 requires "more than half" of all members or all delegates, which excludes exactly half, so the threshold is half plus one (`recallThreshold`): one out of one (`recall_at_1`), two out of two (`recall_at_2`), fifty-one out of one hundred (`recall_at_100`). The threshold is a strict majority (`recall_is_strict_majority`) and is minimal (`recall_is_minimal`).

### Article 19: two readings of the starting day

Article 19 gives two formulations: for full-time officers the contract is extended "for a period equivalent to the tenure", and for part-time officers "until the term expires". The statute writes only "from the day of taking office" and does not fix the starting day of the extension period; Article 2 of the Supreme People's Court Interpretation on Several Issues Concerning the Application of the Trade Union Law of the People's Republic of China in Civil Trials (Fa Shi [2003] No. 11, amended by Fa Shi [2020] No. 17) supplies it for the full-time branch: "the period shall be counted from the day on which the term of the trade-union post expires, and the extended period shall equal the period of service in that post."

This module states both readings side by side. **Reading A (statutory text)** continues the extension from the contract months still unperformed on the day of taking office, giving the remaining contract plus the months served (`fullTimeExtendedTerm`), with a net increase of exactly the months served (`full_time_net_increase`). **Reading B (judicial interpretation)** counts from the expiry of the post's term, giving the remaining term plus the months served and never shortening the original contract (`judicialExtendedTerm`, `judicial_never_shortens`), with a net increase of the expiry day plus the period served minus the remaining contract (`judicial_net_increase`).

With remaining contract `c`, remaining term `t` and months served `s`, all measured from the day of taking office, the two readings differ by exactly `t - c` — the gap between the expiry of the post's term and the expiry of the original contract (`bases_differ_by_term_gap`). With 12 months left on the contract, a 36-month term served in full and no statutory exclusion, reading A adds 36 months (total 48), reading B adds 60 months (total 72), ending at months 48 and 72 respectively (`bases_diverge_on_same_facts`, `ends_differ_on_same_facts`). They agree exactly when the remaining contract equals the remaining term, that is, when the contract expires on the same day as the post's term (`net_increases_agree_iff`).

The part-time branch is fully characterised as follows: where the remaining contract is shorter than the term it extends to the term's expiry (`part_time_extends_when_shorter`), otherwise the original term stands (`part_time_keeps_when_longer`), and in no case does the extension shorten the original term (`part_time_never_shortens`); on the same facts the full-time end point under reading B and the part-time end point also differ (`full_time_and_part_time_ends_differ_on_same_facts`). The proviso adds two exclusions — serious personal misconduct during the tenure, and reaching the statutory retirement age (`ExtensionExclusion`); when an exclusion applies none of the three computations extends the contract, which stays at the months remaining on the day of taking office (`exclusion_blocks_extension`, `exclusion_overrides_both_bases`). The text of Article 19 does not itself fix the starting day, so the divergence between the judicial reading and the statutory-text reading is presented as two parallel readings and registered as an item awaiting review (`interpretiveGap`) rather than as a legislative defect.

### Cross-check against the Labour Law

The Labour Law (adopted 1994, amended 2018) has 107 articles, of which eight mention trade unions: Articles 7, 27, 30, 33, 41, 80, 81 and 88. Article-by-article comparison with this Law yields three differences that are verifiable from the text alone (`CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean`):

| Difference | Labour Law | Trade Union Law | Theorem |
|---|---|---|---|
| Eligible subject | Article 7 says "worker" | Article 3 adds "whose main source of livelihood is wage income" | This Law's class is a strict subset of the Labour Law's (`union_scope_within_labor`, `union_scope_is_strict`) |
| Scope of the union's right to comment | Article 30 covers only "terminating the labour contract" | Article 22(1) covers "disciplinary measures against employees", Article 22(2) covers "unilateral termination" | The two paragraphs together leave no gap for any kind of measure, and this holds whichever way the interpretive question "is termination a disciplinary measure" is resolved (`union_articles_cover_all`); this Law is strictly wider on measures that do not terminate the contract (`union_strictly_wider`); keeping either paragraph alone leaves a gap (`advice_clause_alone_leaves_termination_open`, `notice_clause_alone_leaves_reprimand_open`) |
| Prior notice and duty to reply | Article 30 only says the union "has the right to demand reconsideration"; no prior notice, no duty to reply | Article 22(2) requires prior notice of the reasons, consideration of the union's opinion, and written notice of the outcome | Prior notice and the duty to reply exist only in this Law (`prior_notice_is_union_only`, `reply_duty_only_in_union_law`) |

Two procedural duties sit on the Labour Law side only: layoffs require thirty days' advance explanation and a hearing of opinions (Article 27), and overtime requires consultation with the union and the workers (Article 41); both are ex ante procedures. Article 23 of this Law is premised on a violation of labour law that has already infringed employees' rights, i.e. an ex post remedy, so the two do not overlap (`procedures_are_labor_only`, `union_remedy_is_after_the_fact`).

Two matters are not covered by this Law and fall back to the Labour Law: the party that signs a collective contract where no union has been established (Labour Law Article 33(2), `no_union_falls_back_to_labor`), and the composition and chair of a labour-dispute mediation committee (Article 80 requires all three representatives and a union chair, while Article 29(1) of this Law says only that the union "participates", `union_clause_alone_insufficient`).

### Working time, rest and arbitration limitation

The computable parts of Labour Law Articles 36, 38, 39 and 42, and of the Labour Dispute Mediation and Arbitration Law Articles 27 and 43, are carried by two modules.

`LaborWorkingTime.lean`: the two caps in Article 36 are mutually consistent — twice the weekly cap of 2640 minutes equals eleven times the daily cap of 480 minutes, i.e. forty-four hours is exactly the daily standard times five and a half days, so the weekly cap does not touch the Article 38 floor of at least one rest day per week (`caps_consistent`, `weekly_cap_leaves_rest_day`). The second sentence constrains the average over a accounting period, so a single week above forty-four hours does not by itself violate it (`single_week_over_cap_allowed`). Article 38 is expressed as "no more than six working days" (`six_working_days_satisfy`, `seven_working_days_violate`), with the complement relation between working and rest days (`rest_days_from_worked`); Article 39 alternative arrangements require approval by the labour administration (`alternative_needs_approval`). Article 42's three grounds plus "none of them" form an exhaustive partition — there is no fourth exemption (`art42_grounds_partition`); invoking any ground suspends the Article 41 caps (`art42_suspends_caps`) without changing the cap values themselves (`art42_does_not_change_monthly_cap`).

`LaborArbitrationLimitation.lean`: the limitation period for applying for arbitration changes from sixty days under Labour Law Article 82 to one year under Article 27 of the Labour Dispute Mediation and Arbitration Law, an extension of 305 days (`extension_days`); the starting point changes from "the day the dispute arose" to "the day the party knew or ought to have known that the right was infringed". Anything already out of time under the one-year period was necessarily out of time under the sixty-day period (`one_year_expired_implies_sixty_days_expired`), while the converse fails — day 100 is a counterexample (`window_widened`). Interruption and suspension under Article 27(2) and 27(3) never shorten the available period (`interruption_extends_capacity`, `suspension_extends_capacity`); the arrears-of-remuneration rule in Article 27(4) removes the one-year limit while the employment relationship subsists (`wage_arrear_exempt_while_employed`) and restores it once the relationship ends (`termination_starts_one_year_clock`). The award period changes from sixty days under Article 82 to forty-five days plus a fifteen-day extension under Article 43, with exactly the same ceiling (`award_ceiling_unchanged`, `award_never_exceeds_sixty`).

### Supervision and funds

`UnionSupervisionFinance.lean`: the right to demand correction under Article 20 presupposes a violation of the workers' congress system (`no_violation_no_correction_right`), and the duty in the second paragraph presupposes that a statute or regulation requires the matter to go to the workers' congress — with no such requirement, no duty arises (`no_statute_no_duty`). Article 24's "designed, constructed and put into operation simultaneously" requires all three links (`missing_link_fails`), and the response to the union's opinion must be in writing; Article 25 requires only timely study and reply, with no written form (`written_notice_only_in_art24`), but where employees' lives are endangered the duty rises to a mandatory timely decision (`imminent_danger_imposes_stronger_duty`). The five funding sources in Article 43 are exhaustive (`funding_sources_exhaustive`), and pre-tax deduction applies only to the employer's two-percent contribution (`pre_tax_only_for_employer_contribution`). Article 45's four requirements — independent funds, budget, final accounts, audit committee — are all necessary (`missing_any_requirement_unlawful`). The three prohibited interferences in Article 47 are exhaustive (`interference_types_exhaustive`).

### Cross-references and remaining computable provisions

Article 51 refers to Article 3 (the right to join and organise unions) and Article 12 (establishment requires approval by the higher union, which may send personnel to assist), and the two referenced substantive provisions sit in Chapters 1 and 2 (`art51_cites_across_chapters`), with all cited numbers inside the statute (`art51_cited_in_range`). Article 55 refers to Article 47 (funds and property may not be misappropriated, diverted or arbitrarily reallocated), which belongs to Chapter 5 (`art55_cites_art47`). Article 38 refers to Articles 36 and 37, all three in Chapter 4 (`art38_cites_same_chapter`). The protection in Article 19 and the remedy in Article 53 sit in Chapters 2 and 6 (`protection_and_remedy_in_different_chapters`).

Article 41 paragraph 2 allows part-time members of a grassroots committee to spend at most three working days per month on union meetings or work (`three_days_within`), and four working days exceed the cap (`four_days_beyond`). Article 58 provides that the Law takes effect on the date of promulgation and repeals the Trade Union Law promulgated by the Central People's Government on June 29, 1950 (`prior_law_predates_current`); Article 57 delegates the implementing rules for agency unions to the All-China Federation of Trade Unions together with the relevant state organs (`agency_union_rules_delegated`).

Whether a union exists, the membership roll, the total wage bill, the start and end of a tenure, and what counts as "without justified reason" or "serious circumstances" are all established externally and are not modelled here.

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
| `TradeUnionLawFull.lean` | `cn_06_006` | 2021-12-24 | Art. 19, para. 1 |
| `UnionLaborLawCross.lean` | `cn_06_006` | 2021-12-24 | Art. 22, para. 1 |
| `UnionSupervisionFinance.lean` | `cn_06_006` | 2021-12-24 | Art. 20, para. 1 |

Modules that rely on other statutes keep their source registration in the matching
topic document; this table covers only the provisions registered as `@[legal_source]`
in the current round. Source IDs follow `law_id` in
`reports/national_300_skeleton_index.json`; the edition date is that of the amended
text the module models, and every quotation is taken verbatim from the matching
`corpus/` file.
