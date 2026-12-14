## Membership and voting thresholds under the Rural Collective Economic Organizations Law

Article 11 defines membership by three elements, Article 12 sets the confirmation procedure with two rules of different strength, Article 15 lets non-members acquire **part** of the rights, and Articles 17 and 18 list the situations that do and do not terminate membership. `CollectiveEconomicOrganizationMembers.lean` covers Articles 11 to 18, 26, 27, 28, 31 and 66, with 80 theorems.

### The three elements are conjunctive

`isMember` is the conjunction of household registration (present or past), a stable relation of rights and duties, and basic livelihood from collectively owned land and other property. Each element is separately necessary (`no_household_not_member`, `no_stable_relation_not_member`, `no_basic_livelihood_not_member`), and a counterexample ledger fixes that registration alone is insufficient (`household_alone_insufficient`). Article 11 is therefore not a single-criterion household-registration test.

### A gradation in the confirmation rules

Article 12(2) does not use one standard twice: increases through births "shall be confirmed", while increases through marriage, adoption or policy resettlement "shall in general be confirmed". The module models the strength as an ordered enumeration (`ConfirmationStrength.must` / `.should`) with a rank, and proves that the gradation exists and is unique: `birth_stricter_than_marriage`, and `birth_strictly_strongest` (births strictly stronger than the other three). The difference is deliberate legislative silence (`constructiveLeave`); the module does not flatten it into one rule nor register it as a contradiction.

### The non-member entitlement set is closed

Article 15 gives non-members exactly three rights: item (7) of Article 13 (sharing collective income), item (9) (services and welfare) and item (10) (other rights). `nonMemberEntitled` decides each item, and theorems fix six exclusions: the electoral right, the voting right, the inspection right, the land-contract right, the homestead right, and **the right to share land compensation**. The sharpest result is `non_member_income_but_not_land_compensation`: a non-member may share collective income yet may not share land compensation. Items (7) and (8) are adjacent in Article 13 and Article 15 lists only item (7), so under a closed enumeration item (8) is excluded. `non_member_rights_count` fixes the entitlement at exactly three items and `non_member_rights_proper_subset` fixes that it is a proper subset of members' rights.

### Voluntary exit is not a unilateral right

Article 16(1) requires a written application **and** the organisation's consent, so `voluntaryExitEffective` is a conjunction: an application alone has no effect (`application_alone_insufficient`) and without an application there is no exit (`no_application_no_exit`). The "but may not demand division of collective property" in Article 16(2) is modelled as an absolute prohibition `mayDemandPropertyDivision = false` that negotiation cannot open (`no_property_division_on_exit`).

### Two lists: loss and preservation

The five situations of Article 17(1) become `membershipLost`, with the proviso "except appointed civil servants" written into the internal structure of item (4) (`becameCivilServant && !appointedCivilServant`). Three results are counter-intuitive but correct: an appointed civil servant does not lose membership under item (4) (`appointed_civil_servant_alone_stays`), becoming a civil servant without appointment does (`civil_servant_loses_membership`), and acquiring membership of another organisation does (`other_membership_loses_membership` — membership is not duplicated).

Retention of rights under Article 17(2) covers only items (3) and (4): `retentionAvailableOnLoss` is false on death and on loss of nationality (`no_retention_on_death`, `no_retention_on_nationality_loss`) and true on acquiring another organisation's membership (`retention_on_other_membership`). That is the line between "divorce or widowhood does not terminate membership" and "loss of nationality permits no retention".

Article 18 closes seven situations in the opposite direction (schooling, military service, work, business, divorce, widowhood, serving a sentence); `statusAfterEvent` is the identity map, i.e. none of them terminates membership. Paragraph 2 adds a prohibition: where a member marries without acquiring membership of another organisation, the original organisation may not cancel it (`marriage_cannot_be_cancelled_without_other_membership`).

### Three denominators that must not be mixed

The members' assembly uses **all members** as denominator (Article 27(3)) and requires two-thirds of members with full capacity to attend; the members' representative assembly uses **all representatives** (Article 28(5)); the council uses **all directors**, with a separate two-thirds attendance threshold (Article 31). The module makes the denominator an explicit parameter and proves that the all-members denominator is strictly stronger than the attending-members denominator (`all_members_denominator_stricter`), the converse failing by counterexample (`attending_denominator_weaker`: four of nine members satisfies the attending denominator but not the all-members one).

Both the two-thirds and the three-quarters thresholds are closed at the boundary (`quorum_boundary`, `three_quarters_boundary`), with `below_quorum_fails` and `below_three_quarters_fails` fixing the lower side.

### Charters may only tighten

Article 27(3)'s "where a stricter provision applies, that provision applies" is modelled as one-directional: `charterMayRelaxThreshold = false` (`charter_cannot_relax_assembly_threshold`). This is an explicit choice to read the clause as tightening only, and the module does not hide the choice.

### Representative assembly: exclusions and size

Article 28(4) excludes items (1), (3), (8), (10) and (12). The module fixes each exclusion (charter amendment, member confirmation, share-quantification plans, land-compensation measures, merger and split) and `congress_exercisable_powers_count` fixes that exactly eight powers remain exercisable. On size: twenty representatives are insufficient (`twenty_reps_insufficient`, since the text says "more than twenty"), twenty-one suffice (`twenty_one_reps_sufficient`), and one representative for sixteen households falls below the "one representative per five to fifteen households" band (`sixteen_households_one_rep_insufficient`).

### Two council thresholds that neither collapse nor imply each other

Article 31's "two-thirds or more in attendance" and "a majority of all directors in favour" are independent. `quorum_without_majority` gives a concrete case: nine directors, six attending, four in favour — quorum met, decision not adopted. The theorem excludes any reading that merges the two thresholds; it is not a defect but the consequence of two different denominators.

### Source and model registration

| Module | Law identity | Edition | Registered provisions |
|---|---|---|---|
| `CollectiveEconomicOrganizationMembers.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 11 to 18, 26, 27, 28, 31, 66 |

`statuteText` takes Article 11 as the primary source and registers the other thirteen through `supporting`; `moduleJudgments` registers 36 substantive judgments. The Article 66 transition also interacts with Article 12: `pre_confirmed_no_reconfirmation` (members confirmed before commencement need no re-confirmation) and `unconfirmed_still_needs_confirmation`, with the transition not waiving the lawfulness requirement of Article 12(3) (`transition_does_not_waive_lawfulness`).

### Out of scope

The amount of "appropriate compensation" under Article 16(2), the format and filing detail of the members' register, and the content of provincial rules under Article 12(5) (only the delegating level is registered as `memberConfirmationDelegation`) are outside this module. Household registration, the stability of the rights-and-duties relation and basic livelihood are `externalFacts`.
