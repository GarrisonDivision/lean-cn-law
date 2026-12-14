## Property scope, income-right shares and distribution under the Rural Collective Economic Organizations Law

Article 36(2) provides that collective property "may not be divided among individual members", while Article 40(1) allows the **income rights** over operating property to be quantified into shares. The two are not in tension: they divide ownership from income rights. `CollectiveEconomicOrganizationProperty.lean` covers Articles 5, 36, 38, 39, 40, 42, 44, 45 and 46, with 45 theorems.

### Ownership is indivisible, income rights are quantifiable

`mayDivideCollectivePropertyToIndividuals = false` and `incomeRightQuantifiable = true` hold together (`shares_are_income_rights_not_ownership`). The theorem guards against two opposite mistakes: treating a share as a division of ownership (contrary to Article 36(2)), or treating "no division" as "no quantification" (which would empty Article 40).

### The quantifiable base is a closed list

Article 40(2) limits quantification to the **usufructuary rights over property that may lawfully enter the market and circulate** within Article 36(1) item (1), plus items (2) and (4) to (7). The module therefore uses two predicates: `inQuantifiableBase` for the category, and `landQuantifiable` for whether land-type property is such a circulating usufruct. Three exclusions follow: item (3) (education, science, culture, health, sport, transport facilities and rural living-environment infrastructure) is out of scope (`public_facilities_not_quantifiable`), item (8) (other property) is out of scope (`other_property_not_quantifiable`), and land-type property that may not lawfully circulate is out of scope (`non_transferable_land_not_quantifiable`). `quantifiable_categories_count` fixes the base at exactly six of the eight categories and `quantifiable_proper_subset` fixes that it is a proper subset.

**Item (8) is not a catch-all**: the text enumerates "items (2) and (4) to (7)", so reading item (8) as a residual category would make the enumeration pointless.

### Conservation and caps in distribution

Article 42 has two steps: extract the public reserve and welfare fund from the current year's income, then distribute the remainder according to shares. Extraction is `extractedReserve = min stipulated income`, so it never exceeds the income (`reserve_within_income`) nor the stipulated amount (`reserve_within_stipulated`); `distributableIncome = income − extracted` never exceeds the income (`distributable_within_income`), is zero on a loss (`no_income_no_distribution`), and is zero where the reserve equals or exceeds the income (`full_reserve_no_distribution`).

Distribution keeps exact ratios as numerator over denominator, without division: the numerator is `distributable income × units` and the denominator is total units. `numerators_conserve` states the conservation law — the sum of members' numerators equals "distributable income × total units", so nothing is over- or under-allocated; `distribution_capped_by_income` carries the cap through: the sum of numerators is at most "income × total units". That is the precise statement of "distribution by shares cannot over-issue".

Monotonicity comes in two grades: more units never yields a smaller numerator (`numerator_monotone_in_units`), and with positive distributable income strictly more (`numerator_strictly_monotone`), so zero units produce nothing (`zero_total_shares_no_distribution`).

### Scope of the operating modes

Article 38 applies only to rural land **other than** cultivated land, forest land and grassland subject to household contracting, so `directOperationAllowed` is the negation: family-contracted land may not be directly operated by the organisation (`family_contract_land_not_directly_operated`) and is left to the contracting regime of Article 37. The "priority" in Article 39 is an ordering rule rather than a single permitted use: both use for rural industry and lawful paid transfer are allowed (`construction_land_two_uses`).

### Accounting and the funds account

Article 44(3)'s prohibition on depositing collective funds in an account opened in an individual's name is modelled as `fundAccountCompliant = !personalAccount`, with `personal_account_prohibited`. Paragraph 2 is a disjunctive duty — an accounting office, or accounting staff with a designated chief, or entrusted agency bookkeeping — so `accountingArrangementOk` is a disjunction and having neither breaches the provision (`no_accounting_arrangement_breaches`).

### Disclosure and inspection run in opposite directions

Article 45 requires periodic disclosure of financial matters **and** timely disclosure of major matters (periodic disclosure alone is incomplete, `periodic_only_insufficient`), with the council guaranteeing truthfulness (`untruthful_disclosure_breaches`). Article 46 requires the annual operation report, the annual financial report and the distribution plan to be provided for members' inspection **ten days before** the meeting, modelled as `provideDay + 10 ≤ meetingDay`: exactly ten days early is timely (`provide_exactly_ten_days_before`), nine days is late (`provide_nine_days_before_late`), and same-day provision certainly is (`provide_on_meeting_day_late`). The period matches the ten-day meeting notice of Article 27, but in the opposite direction: notice versus delivery of materials.

### Source and model registration

| Module | Law identity | Edition | Registered provisions |
|---|---|---|---|
| `CollectiveEconomicOrganizationProperty.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 5, 36, 38, 39, 40, 42, 44, 45, 46 |

`statuteText` takes Article 36 as the primary source and registers the other eight through `supporting`; `moduleJudgments` registers 22 substantive judgments.

### Out of scope

Articles 37 (subordinate law for the use and management of each property type), 41 (exploratory channels), 43 (provincial property-management rules) and 47 (audit rules) are delegated legislation, so only the delegating authority is registered; the accounting rule-maker under Article 44(1) is registered as `accountingRuleAuthority`. The year's income, the charter's reserve ratio, the units held by each member, and the planned use of collective operating construction land are `externalFacts`.
