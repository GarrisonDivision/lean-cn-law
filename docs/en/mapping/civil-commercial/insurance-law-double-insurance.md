## Article 56 of the Insurance Law (double insurance): structure of its four paragraphs and its formalisation

The [Insurance Law of the People's Republic of China](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5211796/content.html) (adopted 30 June 1995, amended and put into force on 24 April 2015) devotes Article 56 to double insurance in four paragraphs whose normative forms differ: paragraph 1 imposes a duty, paragraph 2 states a ceiling plus a default allocation rule, paragraph 3 grants a claim, paragraph 4 supplies the definition. This topic models that single article. The module is `InsuranceLawDoubleInsurance.lean` with 34 theorems, three of which are allocation arithmetic shared by paragraphs 2 and 3.

### What each paragraph models

| Paragraph | Normative form | Judgments modelled | Theorems |
|---|---|---|---|
| 1 | Duty | `noticeDutyHolds` (the duty presupposes double insurance), `noticePerformed` (only notice to *every* insurer counts), `noticeBreachConsequence` (recorded honestly as `none`) | 4 |
| 2 | Ceiling plus default allocation | `cappedIndemnity` (assessed indemnity truncated at insurable value), `statutoryDenominator` (sum insured total), `statutoryShares` (exact ratio as numerator/denominator) | 10 |
| 3 | Claim | `excessOverValue` (total minus value, zero when not exceeding), `refundShares` (premium times the excess over the same denominator) | 5 |
| 4 | Definition | `sameSubjectMatter`, `sameInsurableInterest`, `sameInsuredEvent`, `multipleInsurers`, `exceedsInsuredValue`, combined in `isDoubleInsurance` | 6 |
| Dispute | Interpretive scope | `allocationPermitted`, `capWaivableByAgreement`, two readings side by side | 4 |

Paragraph 1 is the only one with no modelled consequence. The text says the policyholder "shall notify" and says nothing about the effect of failing to notify; the module therefore models only the conditions under which the duty arises and what counts as performance, and records the statutory consequence as empty (`noticeBreachConsequence = none`). It does not turn non-notification into release from liability, termination, or interest.

### Exact representation of allocation and refund

All money is a `Nat` of fen. The paragraph 2 ratio (sum insured over the total of sums insured) rarely divides in fen, so the module stores ratios as a numerator/denominator pair instead of dividing, which removes rounding. Two substantive results then hold as identities:

- `shares_conserve_payable`: Σᵢ (payable × sum insuredᵢ) = payable × Σᵢ sum insuredᵢ — the shares add up to exactly the payable amount, neither more nor less.
- `aggregate_capped_by_value`: truncating the payable amount at the insurable value before allocating makes the shares add up to the truncated amount, which never exceeds the insurable value. The first sentence of paragraph 2 therefore holds universally.

Two consequences are recorded separately: `capped_below_denominator` (under double insurance the truncated amount is strictly below the allocation denominator, so the ratio is a genuine fraction) and `share_strictly_below_own_sum` (**a single insurer's share is always strictly below its own sum insured** — the joint consequence of "total exceeds value" and "proportional allocation", which contradicts the common practice of each insurer paying up to its own sum insured).

Paragraph 3 reuses the same denominator with `excessOverValue` as the base. It is strictly positive whenever double insurance holds (`double_has_positive_excess`) and zero when the total does not exceed the value (`excess_zero_when_within_value`), so the claim and the definition are two sides of one thing. The refund numerators sum to "excess times total premium" (`refund_total_equals_excess_times_premium`), and no single insurer's numerator exceeds "its premium times the sum insured total" (`refund_numerator_le_premium_times_denominator`).

### Counterexample ledger: each of the five requirements is necessary

The five requirements of paragraph 4 are not decoration. Five concrete ledgers refute "one missing, still double insurance":

| Missing requirement | Theorem |
|---|---|
| Same subject matter | `different_subject_matter_is_not_double` |
| Same insurable interest | `different_interest_is_not_double` |
| Same insured event | `different_insured_event_is_not_double` |
| Two or more insurers | `same_insurer_twice_is_not_double` |
| Total exceeds value | `equal_value_is_not_double`, `not_exceeding_is_not_double` |

"Exceeds" is strict: an exact equality is not double insurance (`equal_value_is_not_double`). One ledger convention must be applied beforehand: **"two or more insurers" counts insurers, not policies**. Several policies of the same insurer on the same risk must first be consolidated into one row (sums insured and premiums added), otherwise `multipleInsurers` rejects the ledger for a repeated insurer.

### Interpretive gap: the scope of "unless the contract provides otherwise"

Paragraph 2 contains two sentences — a ceiling (the total shall not exceed the insurable value) and a default allocation (proportional sharing). The exception clause opens the second sentence. Two readings:

- Reading A: the clause modifies only the second sentence; the ceiling is mandatory, and agreement can change *how* the loss is shared but not *whether* the total may exceed the value.
- Reading B: the clause modifies the whole paragraph, so agreement may override the ceiling.

The module adopts reading A (`capWaivableByAgreement = false`) and proves that the two readings reach opposite outcomes on the same over-value allocation: `interpretiveGap_cap_waiver_diverges`. It also pins down where they diverge — below the value both readings agree (`cap_readings_agree_within_value`), and the split occurs exactly on the over-value side.

This item is registered as an **`interpretiveGap`**: the provision is not self-contradictory; the disagreement is about the scope of the clause, to be settled by judicial interpretation or prevailing doctrine. Following the repository's No-Hiding Rule it is exposed as a theorem inside the module for legal review, and it is **not** registered as a `legislativeDefect` — it is neither a drafting defect nor a logical deadlock.

The absence of any consequence for breaching the paragraph 1 duty is deliberate legislative silence (the shape of `constructiveLeave`); the module records it as empty via `notice_breach_has_no_stipulated_consequence` rather than filling it in.

### Source and model registration

The `@[legal_source]` `statuteText` and the `@[legal_model]` `statuteModel` bind the verbatim quotation, the edition date, the interpretive methods and every judgment of this module (`moduleJudgments`) in one place, so each theorem statement traces back to a specific paragraph.

| Module | Law identity | Edition | Registered provision |
|---|---|---|---|
| `InsuranceLawDoubleInsurance.lean` | `cn_03_010` | 2015-04-24 | Article 56, paragraphs 1 to 4 |

The law identity is the `law_id` from `reports/national_300_skeleton_index.json`; the edition date is the commencement date of the 2015 amendment; the quotation is taken verbatim from `corpus/insurance_law_2015_article_56.md` with the four paragraphs reproduced and separated by blank lines. `moduleJudgments` registers 20 substantive judgments covering the decision predicates, the allocation and refund numerators and denominators, and the switch between the two readings.

### Out of scope

Premium rating and its supervision (Articles 136 et seq.), the ex post determination of insurable value and the under-insurance rule (Article 55), and the special rules for marine insurance (Articles 182 et seq.) are outside this article and are not rebuilt here. The actual loss and the assessed indemnity are questions of fact, registered as `externalFacts` and not inferred by the module.
