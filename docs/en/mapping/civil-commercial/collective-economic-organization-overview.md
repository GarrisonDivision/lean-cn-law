## Inventory of the Rural Collective Economic Organizations Law and its Four-Class Routing

The [Law of the People's Republic of China on Rural Collective Economic Organizations](https://www.gov.cn/yaowen/liebiao/202406/content_6960131.htm) (adopted 28 June 2024 by the 10th session of the Standing Committee of the 14th National People's Congress; in force 1 May 2025) contains 8 chapters, 67 articles and 133 paragraphs. This topic classifies every article into one of four classes and then groups the articles into modules; the corpus is `corpus/collective_economic_organization_law.md` (31,513 bytes, 315 lines).

### The four classes

| Class | Meaning | Treatment |
|---|---|---|
| `model` | has elements, a decidable predicate, a computable rule or a provable proposition | modelled as types and predicates, with theorems |
| `declarative` | purpose clauses, basic principles, statements without elements | registered only |
| `external` | depends on fact-finding, administrative discretion or expert judgment | registered as `externalFacts` or `delegation` |
| `delegation` | authorises subordinate legislation | only the delegating authority and level are registered |

### Statistics

| Class | Articles | Articles (numbers) |
|---|---|---|
| model | 47 | 2, 5, 6, 8, 11 to 28, 31, 36, 38, 39, 40, 42, 44, 45, 46, 56 to 61, 63, 64, 65, 66 |
| declarative | 12 | 1, 3, 4, 7, 9, 41, 48, 49, 52, 53, 54, 55 |
| external | 3 | 10, 62, 67 |
| delegation | 5 | 37, 43, 47, 50, 51 |

Total: 67 articles.

### Module split and coverage of this batch

| Module | Articles | Theorems |
|---|---|---|
| `CollectiveEconomicOrganizationStatus.lean` | 2, 6, 19, 20, 21, 22, 23, 24, 25, 64, 65 | 91 |
| `CollectiveEconomicOrganizationMembers.lean` | 11 to 18, 26, 27, 28, 31, 66 | 80 |
| `CollectiveEconomicOrganizationProperty.lean` | 5, 36, 38, 39, 40, 42, 44, 45, 46 | 45 |
| `CollectiveEconomicOrganizationRemedies.lean` | 8, 56, 57, 58, 59, 60, 61, 63 | 47 |

The four modules contain 263 theorems and cover 41 of the 47 `model` articles. **Six articles remain uncovered**: Article 29 (composition of the council), Article 30 (council powers), Article 32 (supervisory board and supervisor), Article 33 (meeting minutes), Article 34 (concurrent office and disqualification), and Article 35 (duty of loyalty and diligence plus the ten prohibitions). Those six form one coherent cluster — the organs and the duties of office-holders — and are left for a separate batch rather than scattered across this one.

### Routing of the three normative phenomena

- **`legislativeDefect` (drafting defect)**: only when a provision contradicts itself, or the same facts about the same subject yield opposite conclusions. **None is registered here**: Article 15 listing items (7), (9) and (10) but not (8) is the ordinary consequence of a closed enumeration, not a self-contradiction; Article 31's two-thirds attendance and majority-of-all-directors are independent thresholds that can be satisfied together, so they do not deadlock.
- **`interpretiveGap`**: **none registered**. The strength difference between "shall" and "shall in general" in Article 12(2), and the identification of a "stricter provision" under Article 27(3), are determinable from the text and from charter autonomy; registering them as gaps would overstate the legislative hole.
- **`constructiveLeave` (deliberate silence or policy gradation)**: registered twice — the "shall in general" gradation in Article 12(2) (no discretion for births, an exception for marriage, adoption and policy resettlement) and the open amount of "appropriate compensation" in Article 16(2). Both are fixed by theorems as to their existence and location, without filling in content.

### Source and model registration

| Module | Law identity | Edition | Registered provisions |
|---|---|---|---|
| `CollectiveEconomicOrganizationStatus.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 2, 6, 19, 20, 21, 22, 23, 24, 25, 64, 65 |
| `CollectiveEconomicOrganizationMembers.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 11 to 18, 26, 27, 28, 31, 66 |
| `CollectiveEconomicOrganizationProperty.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 5, 36, 38, 39, 40, 42, 44, 45, 46 |
| `CollectiveEconomicOrganizationRemedies.lean` | `collective_economic_organization_law` | 2024-06-28 | Articles 8, 56, 57, 58, 59, 60, 61, 63 |

The law identity and edition key are the ones already registered by the generated layer `CnLaw/Generated/ValidityEvents.lean` (`collective_economic_organization_law`, `2024-06-28`); quotations are taken verbatim from the corpus with paragraphs separated by blank lines. The validity of Article 67 (commencement) is already registered there, so this topic does not declare the same position again and avoid a duplicate registration.
