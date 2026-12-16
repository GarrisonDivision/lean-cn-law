## Foreign-related civil relations law, Chapter I: general provisions (`CnLaw/Semantics/CivilCommercial/ForeignRelated/GeneralProvisions.lean`)

Source: `corpus/foreign_related_civil_law.md`, Articles 2 to 10 and Article 51 (adopted 2010-10-28, in force 2011-04-01). Article 1 states the legislative purpose and is not modeled as a judgment. The closest connection, whether the law permits a choice, whether a mandatory provision exists, whether applying foreign law harms the public interest of the PRC, the existence and closest-connected region of distinct foreign legal regions, whether foreign law can be ascertained and whether it contains a relevant provision, and whether this Law is inconsistent with the listed older law are all externally verified. This module fixes only the choice structure, the override relations and the old/new-law interface. Article 51 expresses only priority when the laws are inconsistent and does not decide any concrete conflict between older provisions.

| Provision and boundary | Executable definitions | Universal theorems |
|---|---|---|
| Article 2: a special provision in another law prevails, then this Law, and the closest-connected law applies only when neither contains a provision | `applicableLaw` | `applicableLaw_special`, `applicableLaw_this`, `applicableLaw_closest`, `applicableLaw_gap_iff`, `applicableLaw_some_iff`, `applicableLaw_special_priority` |
| Article 3: a choice produces the chosen law only if the law permits it and the choice is express | `expressChoice` | `expressChoice_iff`, `expressChoice_no_permission`, `expressChoice_not_express` |
| Article 4: a mandatory provision directly applies PRC law and overrides the parties' choice | `mandatoryOverride` | `mandatoryOverride_iff`, `mandatory_beats_choice` |
| Article 5: where applying foreign law harms the public interest of the PRC, PRC law applies instead | `publicOrderOverride` | `publicOrderOverride_iff`, `publicOrder_beats_foreign` |
| Article 6: where a foreign law has distinct legal regions, the law of the closest-connected region applies; otherwise the national law applies | `multiRegionLaw` | `multiRegionLaw_closest`, `multiRegionLaw_same`, `multiRegionLaw_singleRegion`, `multiRegionLaw_iff` |
| Article 7: limitation is governed by the law applicable to the related foreign-related civil relation | `limitationLaw` | `limitationLaw_eq` |
| Article 8: characterization is governed by the law of the forum | `characterizationLaw` | `characterizationLaw_eq` |
| Article 9: the applicable foreign law excludes that country's conflict-of-laws rules (no renvoi) | `excludeRenvoi` | `excludeRenvoi_eq`, `excludeRenvoi_body` |
| Article 10: a party that chooses foreign law bears the duty to provide it; foreign law applies where it is ascertained and contains a relevant provision, otherwise PRC law applies | `partyProvisionDuty`, `lawAfterAscertainment` | `partyProvisionDuty_iff`, `lawAfterAscertainment_useForeign`, `lawAfterAscertainment_unascertained`, `lawAfterAscertainment_noProvision`, `lawAfterAscertainment_iff` |
| Article 51: where this Law is inconsistent with the listed older provisions, this Law applies | `laterLawPriority` | `laterLawPriority_iff`, `laterLawPriority_this`, `laterLawPriority_older` |

The table registers all 29 public theorems of this module. The identification standards for mandatory provisions, harm to the public interest, the closest connection, the division of a foreign law's regions, and the procedure for ascertaining foreign law remain external facts and discretion, not determinations made by this module.
