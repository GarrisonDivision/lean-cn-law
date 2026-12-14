## Legal-person status and organisation registration under the Rural Collective Economic Organizations Law

Article 2 confines a rural collective economic organisation to a "regional economic organisation based on collective land ownership, lawfully exercising ownership on behalf of the members' collective, and operating a two-tier system with household contract management as the base", and closes the list at township, village and group level. Article 6(1) then provides that it "obtains the status of a special legal person upon registration under this Law". Together they fix the modelling stance: **legal-person status is a consequence of registration, not an inherent attribute**. `CollectiveEconomicOrganizationStatus.lean` covers Articles 2, 6, 19 to 25, 64 and 65, with 91 theorems.

### Registration as a constitutive element

`hasSpecialLegalPersonStatus` is the conjunction of "formation conditions met" and "registered", which yields three mutually opposing results: no registration, no status (`unregistered_no_legal_person_status`); conditions met but unregistered, still no status (`qualified_but_unregistered`); status implies registration (`legal_person_status_implies_registration`). The third is a genuine necessary condition rather than a tautology — it excludes the reading that qualification alone confers status.

### The naming rule enters the formation conditions through Article 19(4)

Article 21 sets two rules of its own: the name must carry the phrase "collective economic organisation" and the name of the county, county-level city, district, township, ethnic township, town, village or group; the domicile is the place of the principal office. Article 19(4) only requires a "name and domicile complying with this Law" and sets no further standard. The module makes that seam explicit with `formationWith`, which substitutes name and domicile compliance into item (4), so the cross-article dependency becomes provable: `noncompliant_name_blocks_establishment` (a name failing Article 21 defeats the formation conditions entirely) and `noncompliant_domicile_blocks_establishment`. This does not merge two articles; it exposes the reference structure.

### Liability limited to the contribution is a hard cap

Article 6(3) is modelled as `marketEntityLiability = min debt contribution`, with four theorems: liability never exceeds the contribution (`liability_within_contribution`), equals the debt when the debt is within the contribution (`liability_full_when_debt_within_contribution`), equals the contribution when the debt exceeds it (`liability_capped_when_debt_exceeds`), and is zero where nothing was contributed (`zero_contribution_zero_liability`). All amounts are `Nat` in fen.

### Succession on merger and joint liability on split

Article 23(4) is modelled as an additive succession `mergedSuccessionClaims`, with conservation ("the total after succession is the sum of the parties") and `merger_succession_covers_both`. Article 24(4) uses a different structure: joint liability by default (`jointLiability false = true`), with a written agreement as the **only** exit (`written_agreement_excludes_joint`); absent an agreement a creditor may claim the full amount from any successor (`joint_liability_full_recovery`). The two provisions are a deliberate division of labour, so each is modelled on its own rather than collapsed into one notion of succession.

The split also carries a conservation rule: the verified total minus the distributed amount is the undistributed balance (`undistributedProperty`), with completion equivalent to a zero balance (`distribution_complete_iff`) and an incomplete distribution leaving a positive balance (`partial_distribution_leaves_balance`).

### Boundaries of the ten-day period

The "within ten days" of Articles 23(3) and 24(3) is modelled as `noticeDay ≤ approvalDay + 10`, with each point fixed: notice on the tenth day is still timely (`notice_on_tenth_day`), the eleventh day is late (`notice_after_ten_days`), and notice on the approval day is within the period (`notice_on_approval_day`). Whether the first day counts is a matter for the Civil Code period rules; the module registers this as an `assumption` instead of legislating it.

### Acting in place of the organisation: exclusive and exhaustive

Article 64(1) makes "not yet established" the precondition for acting. The module models two decision bases — the members' assembly (Article 26) and the village committee or village group acting in place (Article 64) — and proves two properties: **exclusivity** (`decision_bases_exclusive`: both cannot be available in the same establishment state) and **exhaustiveness** (`decision_basis_exhaustive`: at least one is always available). The latter rules out a gap where the organisation is neither established nor represented; the former rules out an overlap where an established organisation's property matters are still decided by the village committee.

### Source and model registration

| Module | Law identity | Edition | Registered provisions |
|---|---|---|---|
| `CollectiveEconomicOrganizationStatus.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 2, 6, 19, 20, 21, 22, 23, 24, 25, 64, 65 |

`statuteText` takes Article 2 as the primary source and registers the other ten through `supporting`, each with a scope note; `moduleJudgments` registers 32 substantive judgments covering levels, formation conditions, name and domicile, charter, legal-person status, the liability cap, registration prerequisites, merger and split procedure and periods, change registration and termination, acting in place, and the transitional rule.

### Out of scope

The model charter under Article 20(3) and the registration rules under Article 22(2) are delegated legislation, so only the delegating authority is registered (`modelCharterAuthority`, `registrationRuleAuthority`). The capital-verification results and the actual date of creditor notice are questions of fact, registered as `externalFacts`.
