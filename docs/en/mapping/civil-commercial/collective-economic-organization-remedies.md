## Dispute resolution, revocation of decisions and liability under the Rural Collective Economic Organizations Law

Article 56 structures the choice among mediation, arbitration and litigation; Article 57 adds two limitation periods to the action to revoke a decision; Article 58 splits liability into four tiers and adds the invalidity of a guarantee; Article 60's derivative action carries two hard thresholds. `CollectiveEconomicOrganizationRemedies.lean` covers Articles 8, 56 to 61 and 63, with 47 theorems.

### Mediation is not a precondition for arbitration or litigation

`routeAvailable` models "unwilling to mediate" and "mediation failed" as two independent triggers: either one opens arbitration and litigation together (`declined_mediation_opens_both`, `failed_mediation_opens_both`); while neither has occurred, arbitration and litigation are not yet open (`pending_mediation_keeps_routes_closed`). The most decisive result is `arbitration_not_prerequisite_for_litigation`: the text puts arbitration and litigation side by side ("may apply for arbitration, or may directly bring a suit"), so there is no arbitrate-then-litigate hierarchy. That mediation itself is always available (`mediation_always_available`) is a different matter from mediation being a precondition.

### Public-interest litigation is conditioned on public harm

Article 56(2) requires two elements together: infringement of women's lawful rights when confirming membership, **and** harm to the public interest. `procuratorateMayAct` is therefore a conjunction: infringing women's rights without harm to the public interest does not trigger a procuratorial recommendation or public-interest action (`procuratorate_requires_public_interest`), and absent harm to women the provision does not apply at all (`procuratorate_requires_harm_to_women`). The condition prevents reading public-interest litigation as a general supervisory channel over membership disputes.

### Two limitation periods, each independent

Article 57(2) has two periods with different starting points: one year from knowing or being deemed to know the ground for revocation, and five years from the decision; **either** expiry extinguishes the right. The module counts days (`withinOneYear`, `withinFiveYears`) and fixes four boundaries: day 365 still inside, day 366 expired, day 1825 still inside, day 1826 expired. Two independence theorems are what matters in practice: inside one year but beyond five years still extinguishes (`five_year_cap_independent`), and inside five years but beyond one year likewise (`one_year_cap_independent`).

Treating one year as 365 days and five years as 1825 days is a modelling conversion, registered as an `assumption` rather than presented as statutory text.

### Revocation and protection of good-faith third parties are separate

The second sentence of Article 57(1) protects only the civil-law relations formed with good-faith third parties in reliance on the decision; it does not bar revocation itself. The module keeps them as independent judgments and fixes the separation with `revocation_and_protection_separable`: revocation is not blocked by the existence of good-faith third parties, and protection operates only on relations already formed. Where the plaintiff is not an injured member (`non_member_cannot_revoke`) or the decision does not infringe members' rights (`no_infringement_no_revocation`), the claim fails.

### All four liability tiers share one antecedent

The four consequences in Article 58(1) — an order to correct within a time limit, disciplinary or administrative sanction where the circumstances are serious, compensation where collective property is lost, and criminal liability where an offence is constituted — all presuppose conduct listed in Article 35(2), so `no_act_no_liability` excludes all four at once. Three further theorems fix the tiers: an order to correct does not require seriousness (`correction_without_seriousness`), no sanction without seriousness (`no_disciplinary_without_seriousness`), no compensation without loss (`no_compensation_without_loss`); sanction and compensation may be combined rather than being alternatives (`discipline_and_compensation_coexist`).

The invalidity in paragraph 2 is **absolute**: a guarantee given with collective property for one's own or another's debt is invalid, the text provides no good-faith exception, and the module does not invent one (`collective_property_guarantee_invalid`).

### Two hard thresholds in the derivative action

Article 60(2) requires a written request by "ten or more members with full civil capacity": nine are insufficient (`nine_members_insufficient`), ten qualify (`ten_members_qualified`). Paragraph 3 opens the action where the supervisor refuses, **or** where no suit is brought within fifteen days of the request: day fifteen has expired (`fifteenth_day_expired`), day fourteen has not (`fourteenth_day_not_expired`); refusal opens the action immediately without waiting (`refusal_opens_immediately`), and while neither has occurred members may not sue early (`waiting_period_blocks_premature_suit`). The benefit of the derivative action belongs to the organisation (`derivative_action_for_organization`), which is also what distinguishes it from a member's personal suit.

### The remaining channels

Article 59 gives the organisation its own right of action; Article 61 provides an order to correct for an unlawful charter or decision, triggered by either (`correctionOrderAvailable`) and not used where both are lawful (`lawful_no_correction`); Article 63 provides administrative reconsideration and administrative litigation against administrative acts, which does not overlap with the internal dispute channel of Article 56 (`administrative_and_internal_channels_distinct`).

### Source and model registration

| Module | Law identity | Edition | Registered provisions |
|---|---|---|---|
| `CollectiveEconomicOrganizationRemedies.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 8, 56, 57, 58, 59, 60, 61, 63 |

`statuteText` takes Article 8 as the primary source (its paragraph 3 on women's equal rights shares the same facts as the public-interest action in Article 56(2)) and registers the other seven through `supporting`; `moduleJudgments` registers 25 substantive judgments.

### Out of scope

The ten prohibitions in Article 35(2) are registered in the organs module; this module only uses the conclusion that such conduct occurred. The kinds and ranges of disciplinary measures, administrative penalties and criminal liability belong to supervision, administrative-penalty and criminal law; the finding of unlawful administrative interference under Article 62 is a matter of administrative review. Whether a party is unwilling to mediate, when it knew the ground for revocation, whether a third party was in good faith, and when the supervisor received the request are `externalFacts`.
