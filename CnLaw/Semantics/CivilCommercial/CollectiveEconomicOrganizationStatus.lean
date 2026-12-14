import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationStatus

《中华人民共和国农村集体经济组织法》（2024 年 6 月 28 日第十四届全国人民代表大会常务委员会
第十次会议通过，2025 年 5 月 1 日施行）的第一批语义精装：**法人地位与组织登记**。

## 覆盖条文

第二条（组织定义与三级层级）、第六条（特别法人资格、破产法不适用、出资为限的责任）、
第十九条（设立条件与层级阶梯、不得改变集体土地所有权）、第二十条（章程应载明事项与备案）、
第二十一条（名称与住所）、第二十二条（登记前置与登记证书）、第二十三条（合并）、
第二十四条（分立）、第二十五条（变更登记与注销终止）、第六十四条（村民委员会代行）、
第六十五条（施行前登记名称的效力）。

## 建模口径

1. **登记是法人资格的构成要件**。第六条第一款「依照本法登记，取得特别法人资格」把登记放在
   资格之前，故本模块把 `hasSpecialLegalPersonStatus` 建成「设立条件具备」与「已登记」的合取，
   而不是把法人资格当作组织的固有属性。
2. **名称与住所经由第十九条第四项进入设立条件**。第二十一条自设名称构成规则（须标明
   「集体经济组织」字样与所在行政区划名称）与住所规则（主要办事机构所在地），第十九条第四项
   则要求「符合本法规定的名称和住所」。跨条依赖因此是可证的：名称不合第二十一条，第十九条
   第四项即不具备，设立条件整体不成立。
3. **金额一律用「分」的 `Nat`**，比例与责任上限用 `min` 或精确分子分母，不做除法、不用浮点。
4. **期间按「批准日 + 10 日」记**。第二十三条第三款、第二十四条第三款的「十日内」以批准日为
   起算基准日；起算日是否计入属民法典期间规则的射程，本模块把它登记为 `assumptions`，不在此
   另立规则。
5. **合并与分立的债权债务**：合并采「概括承继」，分立采「连带 + 书面协议例外」。承继用加总
   表达（守恒），连带用「债权人可向任一方主张全额」表达，书面协议用份额表达。

## 不建模的部分

第七条、第八条第三款以外的合规义务，第九条、第十条的扶持与职责分工，第十七条以下的成员
身份，第二十六条以下的组织机构与表决，第五章的财产与分配，第七章的法律责任，均由本批其他
模块或后续批次承担。第六十七条的效力时点已由生成层 `CnLaw/Generated/ValidityEvents.lean`
登记，本模块不重复声明同一位置，以免双登记。

## 本模块固定下来的判断

一是第十九条五项条件逐项必要（五项反例逐条证成）；二是名称不合第二十一条即阻断设立（跨条
依赖）；三是未登记即无特别法人资格，且法人资格蕴含登记；四是出资为限的责任是硬上限，
债务超出出资时责任恒等于出资额；五是合并的概括承继使承继后组织的债权债务不少于任一方；
六是分立的连带责任以书面协议为唯一出口，无协议则债权人可向任一分立后组织主张全额；
七是代行与成员大会决定依据互斥且穷尽（未设立才有代行，已设立只有成员大会）。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationStatus

/-! ## 一、组织层级（第二条） -/

/-- 第二条第 1 款的三级层级。枚举本身不作出法律判断，只提供可判定的类别。 -/
@[legal_auxiliary "组织层级的枚举，本身不作出法律判断"]
inductive OrgLevel where
  /-- 乡镇级农村集体经济组织。 -/
  | township
  /-- 村级农村集体经济组织。 -/
  | village
  /-- 组级农村集体经济组织。 -/
  | group
  deriving DecidableEq, Repr

/-- 层级的序位，供层级间比较使用。 -/
@[legal_model]
def levelIndex : OrgLevel → Nat
  | .township => 0
  | .village => 1
  | .group => 2

/-- 第二条第 1 款的闭合列举：乡镇级、村级、组级三级。 -/
@[legal_model]
def allLevels : List OrgLevel := [.township, .village, .group]

/-- 序位是单射：不同层级的序位必然不同。 -/
theorem levelIndex_injective {a b : OrgLevel} (h : levelIndex a = levelIndex b) : a = b := by
  cases a <;> cases b <;> simp [levelIndex] at h ⊢

/-- 三级层级共三个，且互不重复。 -/
theorem allLevels_cardinality : allLevels.length = 3 ∧ allLevels.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allLevels]

/-- 层级列举闭合：任何层级都在列举之内，故第二条不承认第四种层级。 -/
theorem allLevels_complete (l : OrgLevel) : l ∈ allLevels := by
  cases l <;> simp [allLevels]

/-- 第十九条第二款的层级阶梯：村「一般应当」设立，村民小组「可以」设立，乡镇「确有需要」
才「可以」设立。此处只固定应然设立的层级，裁量层级不设义务。 -/
@[legal_model]
def establishmentDuty : OrgLevel → Bool
  | .village => true
  | .township => false
  | .group => false

/-- 村级设立是应然义务。 -/
theorem village_establishment_mandatory : establishmentDuty .village = true := rfl

/-- 组级与乡镇级设立均为裁量，不产生设立义务。 -/
theorem group_and_township_discretionary :
    establishmentDuty .group = false ∧ establishmentDuty .township = false := ⟨rfl, rfl⟩

/-- 应然设立的层级唯一。 -/
theorem establishment_duty_unique (l : OrgLevel) (h : establishmentDuty l = true) :
    l = .village := by
  cases l <;> simp [establishmentDuty] at h ⊢

/-! ## 二、设立条件（第十九条第一款） -/

/-- 第十九条第一款五项条件的事实承载。结构本身不作出法律判断。 -/
@[legal_auxiliary "设立条件的承载结构，本身不作出法律判断"]
structure FormationFacts where
  /-- 第一项：有符合本法规定的成员。 -/
  membersQualified : Bool
  /-- 第二项：有符合本法规定的集体财产。 -/
  propertyQualified : Bool
  /-- 第三项：有符合本法规定的农村集体经济组织章程。 -/
  charterQualified : Bool
  /-- 第四项：有符合本法规定的名称和住所。 -/
  nameAndDomicileQualified : Bool
  /-- 第五项：有符合本法规定的组织机构。 -/
  organsQualified : Bool
  deriving DecidableEq, Repr

/-- 第十九条第一款：五项条件同时具备，组织才「具备条件」。 -/
@[legal_model]
def formationConditionsMet (f : FormationFacts) : Bool :=
  f.membersQualified && f.propertyQualified && f.charterQualified &&
    f.nameAndDomicileQualified && f.organsQualified

/-- 全部条件齐备的构造模板，供反例台账使用；本身不作出法律判断。 -/
@[legal_auxiliary "全部条件齐备的构造模板，本身不作出法律判断"]
def fullFormation : FormationFacts :=
  { membersQualified := true, propertyQualified := true, charterQualified := true,
    nameAndDomicileQualified := true, organsQualified := true }

/-- 条件齐备即成立：五项全真时 `formationConditionsMet` 为真。 -/
theorem formation_met_of_all (f : FormationFacts) (h1 : f.membersQualified = true)
    (h2 : f.propertyQualified = true) (h3 : f.charterQualified = true)
    (h4 : f.nameAndDomicileQualified = true) (h5 : f.organsQualified = true) :
    formationConditionsMet f = true := by
  simp [formationConditionsMet, h1, h2, h3, h4, h5]

/-- 条件成立时五项分别成立：这是后续各项必要性定理的入口。 -/
theorem formation_requires_each (f : FormationFacts) (h : formationConditionsMet f = true) :
    f.membersQualified = true ∧ f.propertyQualified = true ∧ f.charterQualified = true ∧
      f.nameAndDomicileQualified = true ∧ f.organsQualified = true := by
  unfold formationConditionsMet at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- 缺成员条件即不具备设立条件。 -/
theorem no_members_blocks_formation (f : FormationFacts) (h : f.membersQualified = false) :
    formationConditionsMet f = false := by
  simp [formationConditionsMet, h]

/-- 缺集体财产即不具备设立条件。 -/
theorem no_property_blocks_formation (f : FormationFacts) (h : f.propertyQualified = false) :
    formationConditionsMet f = false := by
  simp [formationConditionsMet, h]

/-- 缺章程即不具备设立条件。 -/
theorem no_charter_blocks_formation (f : FormationFacts) (h : f.charterQualified = false) :
    formationConditionsMet f = false := by
  simp [formationConditionsMet, h]

/-- 缺合规名称与住所即不具备设立条件。 -/
theorem no_name_and_domicile_blocks_formation (f : FormationFacts)
    (h : f.nameAndDomicileQualified = false) : formationConditionsMet f = false := by
  simp [formationConditionsMet, h]

/-- 缺组织机构即不具备设立条件。 -/
theorem no_organs_blocks_formation (f : FormationFacts) (h : f.organsQualified = false) :
    formationConditionsMet f = false := by
  simp [formationConditionsMet, h]

/-- 反例台账：成员条件单独缺失即整体不成立（其余四项齐备）。 -/
theorem members_only_missing :
    formationConditionsMet { fullFormation with membersQualified := false } = false := by
  decide

/-- 反例台账：组织机构单独缺失即整体不成立（其余四项齐备）。 -/
theorem organs_only_missing :
    formationConditionsMet { fullFormation with organsQualified := false } = false := by
  decide

/-- 设立条件逐项单调：在同一份事实上把任一未满足条件补足为满足，不会使已成立的条件反转。 -/
theorem formation_monotone (f g : FormationFacts)
    (h : formationConditionsMet f = true)
    (h1 : f.membersQualified = true → g.membersQualified = true)
    (h2 : f.propertyQualified = true → g.propertyQualified = true)
    (h3 : f.charterQualified = true → g.charterQualified = true)
    (h4 : f.nameAndDomicileQualified = true → g.nameAndDomicileQualified = true)
    (h5 : f.organsQualified = true → g.organsQualified = true) :
    formationConditionsMet g = true := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := formation_requires_each f h
  exact formation_met_of_all g (h1 a1) (h2 a2) (h3 a3) (h4 a4) (h5 a5)

/-! ## 三、名称与住所（第二十一条），及其与第十九条第四项的衔接 -/

/-- 第二十一条第一款的名称构成事实。结构本身不作出法律判断。 -/
@[legal_auxiliary "名称构成事实的承载结构，本身不作出法律判断"]
structure NameFacts where
  /-- 名称中标明「集体经济组织」字样。 -/
  hasStatutoryPhrase : Bool
  /-- 名称中标明所在县、不设区的市、市辖区、乡、民族乡、镇、村或者组的名称。 -/
  hasAdministrativeName : Bool
  deriving DecidableEq, Repr

/-- 第二十一条第一款：两个构成要素同时具备，名称才符合本法。 -/
@[legal_model]
def nameCompliant (n : NameFacts) : Bool :=
  n.hasStatutoryPhrase && n.hasAdministrativeName

/-- 第二十一条第二款的住所事实。结构本身不作出法律判断。 -/
@[legal_auxiliary "住所事实的承载结构，本身不作出法律判断"]
structure DomicileFacts where
  /-- 主要办事机构所在地的编号。 -/
  principalOffice : Nat
  /-- 登记住所的编号（同一编号表示同一地点）。 -/
  registeredDomicile : Nat
  deriving DecidableEq, Repr

/-- 第二十一条第二款：住所为主要办事机构所在地。 -/
@[legal_model]
def domicileCompliant (d : DomicileFacts) : Bool :=
  d.registeredDomicile == d.principalOffice

/-- 名称合规的分解式。 -/
theorem name_compliant_iff (n : NameFacts) :
    nameCompliant n = true ↔ n.hasStatutoryPhrase = true ∧ n.hasAdministrativeName = true := by
  simp [nameCompliant, Bool.and_eq_true]

/-- 未标明「集体经济组织」字样的名称不符合第二十一条。 -/
theorem missing_statutory_phrase_not_compliant (n : NameFacts)
    (h : n.hasStatutoryPhrase = false) : nameCompliant n = false := by
  simp [nameCompliant, h]

/-- 未标明行政区划名称的名称不符合第二十一条。 -/
theorem missing_administrative_name_not_compliant (n : NameFacts)
    (h : n.hasAdministrativeName = false) : nameCompliant n = false := by
  simp [nameCompliant, h]

/-- 住所不是主要办事机构所在地即不符合第二十一条第二款。 -/
theorem other_domicile_not_compliant (d : DomicileFacts)
    (h : d.registeredDomicile ≠ d.principalOffice) : domicileCompliant d = false := by
  simp [domicileCompliant, h]

/-- 以名称事实与住所事实填充第十九条第四项，得到完整的设立事实。

这是第二十一条与第十九条第四项之间的唯一接缝：第四项本身不另设名称标准，只要求「符合本法
规定」，故名称与住所的合规性由此处代入。 -/
@[legal_model]
def formationWith (n : NameFacts) (d : DomicileFacts)
    (members property charter organs : Bool) : FormationFacts :=
  { membersQualified := members
    propertyQualified := property
    charterQualified := charter
    nameAndDomicileQualified := nameCompliant n && domicileCompliant d
    organsQualified := organs }

/-- **跨条依赖**：名称不合第二十一条，则第十九条第四项不具备，设立条件整体不成立。 -/
theorem noncompliant_name_blocks_establishment (n : NameFacts) (d : DomicileFacts)
    (members property charter organs : Bool) (h : nameCompliant n = false) :
    formationConditionsMet (formationWith n d members property charter organs) = false := by
  simp [formationConditionsMet, formationWith, h]

/-- 同一条依赖在住所一侧：住所不合第二十一条第二款，设立条件同样不成立。 -/
theorem noncompliant_domicile_blocks_establishment (n : NameFacts) (d : DomicileFacts)
    (members property charter organs : Bool) (h : domicileCompliant d = false) :
    formationConditionsMet (formationWith n d members property charter organs) = false := by
  simp [formationConditionsMet, formationWith, h]

/-- 名称与住所均合规且其余三项齐备时，设立条件成立。 -/
theorem compliant_name_and_domicile_suffices (n : NameFacts) (d : DomicileFacts)
    (h1 : nameCompliant n = true) (h2 : domicileCompliant d = true) :
    formationConditionsMet (formationWith n d true true true true) = true := by
  simp [formationConditionsMet, formationWith, h1, h2]

/-! ## 四、章程（第二十条） -/

/-- 第二十条第一款应载明的七项事项。枚举本身不作出法律判断。 -/
@[legal_auxiliary "章程应载明事项的枚举，本身不作出法律判断"]
inductive CharterItem where
  /-- 第一项：名称、法定代表人、住所和财产范围。 -/
  | identity
  /-- 第二项：成员确认规则和程序。 -/
  | memberConfirmation
  /-- 第三项：组织机构。 -/
  | organs
  /-- 第四项：集体财产经营和财务管理。 -/
  | propertyFinance
  /-- 第五项：集体经营性财产收益权的量化与分配。 -/
  | quantifiedShare
  /-- 第六项：变更和注销。 -/
  | changeAndDeregistration
  /-- 第七项：需要载明的其他事项。 -/
  | other
  deriving DecidableEq, Repr

/-- 第二十条第一款的七项必备事项清单。 -/
@[legal_model]
def allCharterItems : List CharterItem :=
  [.identity, .memberConfirmation, .organs, .propertyFinance, .quantifiedShare,
   .changeAndDeregistration, .other]

/-- 必备事项共七项，且互不重复。 -/
theorem charter_items_cardinality : allCharterItems.length = 7 ∧ allCharterItems.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allCharterItems]

/-- 必备事项清单闭合：任何必备事项都在清单内。 -/
theorem charter_items_complete (i : CharterItem) : i ∈ allCharterItems := by
  cases i <;> simp [allCharterItems]

/-- 一份章程草案覆盖了哪些必备事项。结构本身不作出法律判断。 -/
@[legal_auxiliary "章程草案的承载结构，本身不作出法律判断"]
structure CharterDraft where
  /-- 草案实际载明的事项。 -/
  covered : List CharterItem
  deriving DecidableEq, Repr

/-- 第二十条第一款：七项必备事项全部载明，章程才符合该款。 -/
@[legal_model]
def charterComplete (c : CharterDraft) : Bool :=
  allCharterItems.all (fun i => c.covered.contains i)

/-- 载明全部七项的草案符合第二十条第一款。 -/
theorem charter_all_items_complete : charterComplete ⟨allCharterItems⟩ = true := by
  decide

/-- 缺任一必备事项即章程不合第二十条第一款：本条用的是「应当载明」，不缺项空间。 -/
theorem charter_missing_item_incomplete (c : CharterDraft) (i : CharterItem)
    (hi : i ∈ allCharterItems) (h : c.covered.contains i = false) : charterComplete c = false := by
  unfold charterComplete
  rw [List.all_eq_false]
  exact ⟨i, hi, by simpa using h⟩

/-- 空草案不合第二十条第一款。 -/
theorem empty_charter_incomplete : charterComplete ⟨[]⟩ = false := by
  decide

/-- 第二十条第二款的备案义务：须同时报乡镇人民政府（街道办事处）与县级人民政府农业农村
主管部门备案，二者缺一不构成完整履行。 -/
@[legal_model]
def charterFiled (townshipFiled countyFiled : Bool) : Bool :=
  townshipFiled && countyFiled

/-- 只报一处不构成备案履行。 -/
theorem partial_filing_not_filed (a b : Bool) (h : a = false) : charterFiled a b = false := by
  simp [charterFiled, h]

/-- 两处均报才构成备案履行。 -/
theorem both_filings_complete : charterFiled true true = true := rfl

/-- 第二十条第三款的授权：示范章程由国务院农业农村主管部门制定（授权下位法，本模块只登记
授权主体，不代建示范章程内容）。 -/
@[legal_model]
def modelCharterAuthority : Option String := some "国务院农业农村主管部门"

/-- 示范章程的制定主体是国务院农业农村主管部门。 -/
theorem model_charter_delegated :
    modelCharterAuthority = some "国务院农业农村主管部门" := rfl

/-! ## 五、法人资格、破产法不适用与出资为限的责任（第六条） -/

/-- 第六条第一款：设立条件具备且依本法登记，才取得特别法人资格。

「依照本法登记，取得特别法人资格」把登记置于资格之前，故本定义不把法人资格当作组织的固有
属性。 -/
@[legal_model]
def hasSpecialLegalPersonStatus (f : FormationFacts) (registered : Bool) : Bool :=
  formationConditionsMet f && registered

/-- 未登记即无特别法人资格。 -/
theorem unregistered_no_legal_person_status (f : FormationFacts) :
    hasSpecialLegalPersonStatus f false = false := by
  simp [hasSpecialLegalPersonStatus]

/-- 条件齐备但未登记，仍无特别法人资格：登记是构成要件，不是宣示。 -/
theorem qualified_but_unregistered :
    hasSpecialLegalPersonStatus fullFormation false = false := by
  decide

/-- 特别法人资格蕴含已登记。 -/
theorem legal_person_status_implies_registration (f : FormationFacts) (r : Bool)
    (h : hasSpecialLegalPersonStatus f r = true) : r = true := by
  unfold hasSpecialLegalPersonStatus at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- 特别法人资格蕴含设立条件具备。 -/
theorem legal_person_status_implies_conditions (f : FormationFacts) (r : Bool)
    (h : hasSpecialLegalPersonStatus f r = true) : formationConditionsMet f = true := by
  unfold hasSpecialLegalPersonStatus at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- 第六条第二款：农村集体经济组织不适用有关破产法律的规定。

判据取「是否为农村集体经济组织」这一身份，不取层级，故三级一律排除。 -/
@[legal_model]
def bankruptcyLawApplies (isRuralCollectiveOrganization : Bool) (_level : OrgLevel) : Bool :=
  !isRuralCollectiveOrganization

/-- 三个层级一律不适用破产法律：本条的排除与层级无关。 -/
theorem bankruptcy_inapplicable_at_every_level (l : OrgLevel) :
    bankruptcyLawApplies true l = false := rfl

/-- 非农村集体经济组织不在本条排除之内（本条的排除射程只到该身份）。 -/
theorem bankruptcy_exclusion_identity_bound (l : OrgLevel) :
    bankruptcyLawApplies false l = true := rfl

/-- 第六条第三款：以出资为限对设立或参与设立的市场主体的债务承担责任。金额以「分」计，
责任额以出资额为硬上限。 -/
@[legal_model]
def marketEntityLiability (contributionFen debtFen : Nat) : Nat :=
  min debtFen contributionFen

/-- 责任额恒不超过出资额：第六条第三款的上限句。 -/
theorem liability_within_contribution (c d : Nat) : marketEntityLiability c d ≤ c := by
  unfold marketEntityLiability
  exact Nat.min_le_right _ _

/-- 债务不超过出资额时，责任额等于债务额（上限未起作用）。 -/
theorem liability_full_when_debt_within_contribution (c d : Nat) (h : d ≤ c) :
    marketEntityLiability c d = d := by
  unfold marketEntityLiability
  exact Nat.min_eq_left h

/-- 债务超过出资额时，责任额恰为出资额（上限起截断作用）。 -/
theorem liability_capped_when_debt_exceeds (c d : Nat) (h : c < d) :
    marketEntityLiability c d = c := by
  unfold marketEntityLiability
  exact Nat.min_eq_right (Nat.le_of_lt h)

/-- 未出资即无责任：以出资为限的责任在出资为零时归零。 -/
theorem zero_contribution_zero_liability (d : Nat) : marketEntityLiability 0 d = 0 := by
  unfold marketEntityLiability
  simp

/-- 出资越多责任上限越高：上限对出资额单调。 -/
theorem liability_monotone_in_contribution (c c' d : Nat) (h : c ≤ c') :
    marketEntityLiability c d ≤ marketEntityLiability c' d := by
  unfold marketEntityLiability
  omega

/-! ## 六、登记与登记证书（第二十二条） -/

/-- 第二十二条第一款的四项登记前置：成员大会须已表决通过章程、确认成员、选举理事会成员与
监事会成员（或者监事）。 -/
@[legal_model]
def registrationPrerequisites (charterAdopted membersConfirmed councilElected
    supervisorElected : Bool) : Bool :=
  charterAdopted && membersConfirmed && councilElected && supervisorElected

/-- 章程未经表决通过即不得申请登记。 -/
theorem registration_requires_charter (b c d : Bool) :
    registrationPrerequisites false b c d = false := by
  simp [registrationPrerequisites]

/-- 成员未经确认即不得申请登记。 -/
theorem registration_requires_members (a c d : Bool) :
    registrationPrerequisites a false c d = false := by
  simp [registrationPrerequisites]

/-- 理事会成员未经选举即不得申请登记。 -/
theorem registration_requires_council (a b d : Bool) :
    registrationPrerequisites a b false d = false := by
  simp [registrationPrerequisites]

/-- 监事会成员（监事）未经选举即不得申请登记。 -/
theorem registration_requires_supervisor (a b c : Bool) :
    registrationPrerequisites a b c false = false := by
  simp [registrationPrerequisites]

/-- 四项前置同时具备，才具备申请登记的完整前提。 -/
theorem registration_prerequisites_met :
    registrationPrerequisites true true true true = true := rfl

/-- 登记的完成：已提出申请且四项前置具备。 -/
@[legal_model]
def registrationCompleted (applied prerequisitesOk : Bool) : Bool :=
  applied && prerequisitesOk

/-- 第二十二条第一款：登记后取得登记证书，故证书的持有与登记的完成同真同假。 -/
@[legal_model]
def certificateHeld (registrationDone : Bool) : Bool := registrationDone

/-- 证书与登记同值。 -/
theorem certificate_iff_registration (r : Bool) :
    certificateHeld r = true ↔ registrationCompleted true r = true := by
  simp [certificateHeld, registrationCompleted]

/-- 未完成登记即无登记证书。 -/
theorem no_registration_no_certificate : certificateHeld false = false := rfl

/-- 第二十二条第二款的授权：登记办法由国务院农业农村主管部门制定（授权下位法，本模块只
登记授权主体）。 -/
@[legal_model]
def registrationRuleAuthority : Option String := some "国务院农业农村主管部门"

/-- 登记办法的制定主体是国务院农业农村主管部门。 -/
theorem registration_rules_delegated :
    registrationRuleAuthority = some "国务院农业农村主管部门" := rfl

/-! ## 七、合并（第二十三条） -/

/-- 合并程序的事实承载。结构本身不作出法律判断。 -/
@[legal_auxiliary "合并程序的承载结构，本身不作出法律判断"]
structure MergerRecord where
  /-- 第一款：已在清产核资的基础上编制资产负债表和财产清单。 -/
  capitalVerified : Bool
  /-- 第一款：资产负债表与财产清单已编制。 -/
  balanceSheetAndInventory : Bool
  /-- 第二款：各自的成员大会已形成决定。 -/
  memberAssemblyDecision : Bool
  /-- 第二款：已报乡镇人民政府（街道办事处）审核。 -/
  townshipReview : Bool
  /-- 第二款：已报县级以上地方人民政府批准。 -/
  countyApproval : Bool
  /-- 批准之日（用于第三款的十日期限）。 -/
  approvalDay : Nat
  /-- 通知债权人之日。 -/
  creditorNoticeDay : Nat
  deriving DecidableEq, Repr

/-- 第二十三条第一、二款的程序要件：五项同时具备，合并程序才合法。 -/
@[legal_model]
def mergerProcedureLawful (m : MergerRecord) : Bool :=
  m.capitalVerified && m.balanceSheetAndInventory && m.memberAssemblyDecision &&
    m.townshipReview && m.countyApproval

/-- 未清产核资即不得合并。 -/
theorem merger_requires_capital_verification (m : MergerRecord)
    (h : m.capitalVerified = false) : mergerProcedureLawful m = false := by
  simp [mergerProcedureLawful, h]

/-- 未编制资产负债表与财产清单即不得合并。 -/
theorem merger_requires_balance_sheet (m : MergerRecord)
    (h : m.balanceSheetAndInventory = false) : mergerProcedureLawful m = false := by
  simp [mergerProcedureLawful, h]

/-- 未经成员大会决定即不得合并：合并决定权在成员大会。 -/
theorem merger_requires_member_assembly (m : MergerRecord)
    (h : m.memberAssemblyDecision = false) : mergerProcedureLawful m = false := by
  simp [mergerProcedureLawful, h]

/-- 未经乡镇人民政府（街道办事处）审核即不得合并。 -/
theorem merger_requires_township_review (m : MergerRecord)
    (h : m.townshipReview = false) : mergerProcedureLawful m = false := by
  simp [mergerProcedureLawful, h]

/-- 未经县级以上地方人民政府批准即不得合并。 -/
theorem merger_requires_county_approval (m : MergerRecord)
    (h : m.countyApproval = false) : mergerProcedureLawful m = false := by
  simp [mergerProcedureLawful, h]

/-- 五项齐备即程序合法。 -/
theorem merger_procedure_lawful_iff (m : MergerRecord) :
    mergerProcedureLawful m = true ↔
      m.capitalVerified = true ∧ m.balanceSheetAndInventory = true ∧
        m.memberAssemblyDecision = true ∧ m.townshipReview = true ∧
          m.countyApproval = true := by
  unfold mergerProcedureLawful
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- 第二十三条第三款的十日期限：自批准之日起十日内通知债权人。 -/
@[legal_model]
def creditorNoticeTimely (approvalDay noticeDay : Nat) : Bool :=
  decide (noticeDay ≤ approvalDay + 10)

/-- 十日内通知即为及时。 -/
theorem notice_within_ten_days (a n : Nat) (h : n ≤ a + 10) :
    creditorNoticeTimely a n = true := by
  simp [creditorNoticeTimely, h]

/-- 第十日当日的通知仍属及时：「十日内」在期限终点是闭区间。 -/
theorem notice_on_tenth_day (a : Nat) : creditorNoticeTimely a (a + 10) = true := by
  simp [creditorNoticeTimely]

/-- 第十一日通知即逾期。 -/
theorem notice_after_ten_days (a : Nat) : creditorNoticeTimely a (a + 11) = false := by
  unfold creditorNoticeTimely
  rw [decide_eq_false_iff_not]
  omega

/-- 批准当日即通知也在期限内。 -/
theorem notice_on_approval_day (a : Nat) : creditorNoticeTimely a a = true := by
  simp [creditorNoticeTimely]

/-- 第二十三条第四款的概括承继：合并各方的债权债务由合并后的组织承继，故承继后的债权债务
总额是两方之和。 -/
@[legal_model]
def mergedSuccessionClaims (leftClaims rightClaims : Nat) : Nat :=
  leftClaims + rightClaims

/-- 概括承继守恒：承继总额等于合并各方之和。 -/
theorem merger_claims_conserved (a b : Nat) : mergedSuccessionClaims a b = a + b := rfl

/-- 承继后不少于任一方：概括承继不消灭任何一方的债权债务。 -/
theorem merger_succession_covers_both (a b : Nat) :
    a ≤ mergedSuccessionClaims a b ∧ b ≤ mergedSuccessionClaims a b := by
  unfold mergedSuccessionClaims
  omega

/-- 两方均有债权债务时，任一方严格少于承继总额：合并确实改变了主张的规模。 -/
theorem merger_succession_strictly_larger (a b : Nat) (hb : 0 < b) :
    a < mergedSuccessionClaims a b := by
  unfold mergedSuccessionClaims
  omega

/-! ## 八、分立（第二十四条） -/

/-- 分立程序的事实承载。结构本身不作出法律判断。 -/
@[legal_auxiliary "分立程序的承载结构，本身不作出法律判断"]
structure SplitRecord where
  /-- 第一款：已在清产核资的基础上分配财产、分解债权债务。 -/
  capitalVerified : Bool
  /-- 第二款：成员大会已形成决定。 -/
  memberAssemblyDecision : Bool
  /-- 第二款：已报乡镇人民政府（街道办事处）审核。 -/
  townshipReview : Bool
  /-- 第二款：已报县级以上地方人民政府批准。 -/
  countyApproval : Bool
  /-- 第四款：分立时已与债权人或者债务人达成清偿债务的书面协议。 -/
  writtenAgreement : Bool
  /-- 批准之日。 -/
  approvalDay : Nat
  /-- 通知债权人之日。 -/
  creditorNoticeDay : Nat
  deriving DecidableEq, Repr

/-- 第二十四条第一、二款的程序要件。 -/
@[legal_model]
def splitProcedureLawful (s : SplitRecord) : Bool :=
  s.capitalVerified && s.memberAssemblyDecision && s.townshipReview && s.countyApproval

/-- 未清产核资即不得分立。 -/
theorem split_requires_capital_verification (s : SplitRecord)
    (h : s.capitalVerified = false) : splitProcedureLawful s = false := by
  simp [splitProcedureLawful, h]

/-- 未经成员大会决定即不得分立。 -/
theorem split_requires_member_assembly (s : SplitRecord)
    (h : s.memberAssemblyDecision = false) : splitProcedureLawful s = false := by
  simp [splitProcedureLawful, h]

/-- 未经乡镇审核即不得分立。 -/
theorem split_requires_township_review (s : SplitRecord) (h : s.townshipReview = false) :
    splitProcedureLawful s = false := by
  simp [splitProcedureLawful, h]

/-- 未经县级批准即不得分立。 -/
theorem split_requires_county_approval (s : SplitRecord) (h : s.countyApproval = false) :
    splitProcedureLawful s = false := by
  simp [splitProcedureLawful, h]

/-- 第二十四条第一款的分配义务：清产核资总额减去已分配额即为未分配余额。 -/
@[legal_model]
def undistributedProperty (verifiedFen allocatedFen : Nat) : Nat :=
  verifiedFen - allocatedFen

/-- 分配完毕的判据：余额为零与分配额等于核资总额等价（在分配额不超过核资总额时）。 -/
theorem distribution_complete_iff (v a : Nat) (h : a ≤ v) :
    undistributedProperty v a = 0 ↔ a = v := by
  unfold undistributedProperty
  omega

/-- 分配不足时余额为正：分立未完成财产分配。 -/
theorem partial_distribution_leaves_balance (v a : Nat) (h : a < v) :
    0 < undistributedProperty v a := by
  unfold undistributedProperty
  omega

/-- 第二十四条第四款的默认连带：未达成书面协议即承担连带债务。 -/
@[legal_model]
def jointLiability (writtenAgreement : Bool) : Bool :=
  !writtenAgreement

/-- 连带是默认规则。 -/
theorem joint_liability_is_default : jointLiability false = true := rfl

/-- 书面协议是排除连带的唯一出口。 -/
theorem written_agreement_excludes_joint : jointLiability true = false := rfl

/-- 无书面协议即不得排除连带。 -/
theorem no_agreement_no_exclusion (h : Bool) (hh : h = false) :
    jointLiability h = true := by
  simp [jointLiability, hh]

/-- 第二十四条第四款的清偿额：无书面协议时债权人可向任一分立后的组织主张全部债务；
有书面协议时按协议份额。 -/
@[legal_model]
def recoveryFromSuccessor (writtenAgreement : Bool) (agreedShareFen debtFen : Nat) : Nat :=
  if writtenAgreement then agreedShareFen else debtFen

/-- 无书面协议时，债权人从任一分立后的组织可获得全额清偿：连带责任的实质。 -/
theorem joint_liability_full_recovery (s d : Nat) :
    recoveryFromSuccessor false s d = d := rfl

/-- 有书面协议时，按协议份额清偿。 -/
theorem agreed_share_recovery (s d : Nat) : recoveryFromSuccessor true s d = s := rfl

/-- 协议份额不超过债务总额时，协议清偿不超额。 -/
theorem agreed_share_within_debt (s d : Nat) (h : s ≤ d) :
    recoveryFromSuccessor true s d ≤ d := by
  rw [agreed_share_recovery]
  exact h

/-- 第二十四条第三款的十日期限与第二十三条第三款同构。 -/
@[legal_model]
def splitNoticeTimely (approvalDay noticeDay : Nat) : Bool :=
  decide (noticeDay ≤ approvalDay + 10)

/-- 分立通知的期限终点同样是第十日。 -/
theorem split_notice_on_tenth_day (a : Nat) : splitNoticeTimely a (a + 10) = true := by
  simp [splitNoticeTimely]

/-- 分立通知逾期。 -/
theorem split_notice_after_ten_days (a : Nat) : splitNoticeTimely a (a + 11) = false := by
  unfold splitNoticeTimely
  rw [decide_eq_false_iff_not]
  omega

/-! ## 九、变更登记与终止（第二十五条） -/

/-- 第二十五条第一款的变更登记义务：合并、分立或者登记事项变动触发变更登记。 -/
@[legal_model]
def changeRegistrationRequired (merged split itemsChanged : Bool) : Bool :=
  merged || split || itemsChanged

/-- 合并必触发变更登记。 -/
theorem merger_triggers_change_registration (s i : Bool) :
    changeRegistrationRequired true s i = true := by
  simp [changeRegistrationRequired]

/-- 分立必触发变更登记。 -/
theorem split_triggers_change_registration (m i : Bool) :
    changeRegistrationRequired m true i = true := by
  simp [changeRegistrationRequired]

/-- 登记事项未变动且未合并未分立时，不触发变更登记。 -/
theorem no_change_no_registration :
    changeRegistrationRequired false false false = false := rfl

/-- 第二十五条第二款：注销登记后终止。存在状态与注销登记互斥。 -/
@[legal_model]
def organizationExists (deregistered : Bool) : Bool :=
  !deregistered

/-- 终止蕴含已注销：这是第二十五条第二款的条件关系。 -/
theorem termination_requires_deregistration (d : Bool) :
    organizationExists d = false ↔ d = true := by
  unfold organizationExists
  cases d <;> simp

/-- 未注销即仍存续。 -/
theorem no_deregistration_still_exists : organizationExists false = true := rfl

/-- 注销即终止。 -/
theorem deregistration_terminates : organizationExists true = false := rfl

/-! ## 十、代行（第六十四条）与过渡（第六十五条） -/

/-- 代行主体的枚举。枚举本身不作出法律判断。 -/
@[legal_auxiliary "代行主体的枚举，本身不作出法律判断"]
inductive ActingBody where
  /-- 村民委员会代行。 -/
  | villageCommittee
  /-- 村民小组代行。 -/
  | villageGroup
  deriving DecidableEq, Repr

/-- 第六十四条第一款：未设立农村集体经济组织的，村民委员会、村民小组可以代行其职能。
代行以「未设立」为前提。 -/
@[legal_model]
def actingAuthorized (established : Bool) : Bool :=
  !established

/-- 已设立的组织不得由村民委员会、村民小组代行其职能。 -/
theorem established_excludes_acting : actingAuthorized true = false := rfl

/-- 未设立时代行被允许。 -/
theorem unestablished_permits_acting : actingAuthorized false = true := rfl

/-- 集体财产与成员权益事项的决定依据。枚举本身不作出法律判断。 -/
@[legal_auxiliary "集体财产事项决定依据的枚举，本身不作出法律判断"]
inductive DecisionBasis where
  /-- 依第二十六条由成员大会决定。 -/
  | memberAssembly
  /-- 依第六十四条由村民委员会、村民小组代行。 -/
  | actingBody
  deriving DecidableEq, Repr

/-- 某一决定依据在给定设立状态下是否可用。 -/
@[legal_model]
def basisAvailable (established : Bool) : DecisionBasis → Bool
  | .memberAssembly => established
  | .actingBody => !established

/-- **互斥**：两种决定依据不可能同时可用。 -/
theorem decision_bases_exclusive (e : Bool) (b₁ b₂ : DecisionBasis) (h : b₁ ≠ b₂) :
    ¬ (basisAvailable e b₁ = true ∧ basisAvailable e b₂ = true) := by
  cases b₁ <;> cases b₂ <;> simp_all [basisAvailable] <;> cases e <;> simp [basisAvailable]

/-- **穷尽**：任何设立状态下至少有一种决定依据可用，不存在无依据的空白。 -/
theorem decision_basis_exhaustive (e : Bool) :
    basisAvailable e .memberAssembly = true ∨ basisAvailable e .actingBody = true := by
  cases e <;> simp [basisAvailable]

/-- 第六十四条第二款的转致：代行时讨论决定集体财产与成员权益事项，参照适用本法相关规定。 -/
@[legal_model]
def actingAppliesByReference (acting : Bool) : Bool := acting

/-- 代行即须参照适用：转致与代行同值，不另立一套规则。 -/
theorem acting_implies_reference (a : Bool) : actingAppliesByReference a = true ↔ a = true := by
  simp [actingAppliesByReference]

/-- 第六十五条：本法施行前已经按照国家规定登记的农村集体经济组织及其名称，施行后在法人
登记证书有效期限内继续有效。 -/
@[legal_model]
def preExistingRegistrationValid (registeredBeforeEffect withinCertificateTerm : Bool) : Bool :=
  registeredBeforeEffect && withinCertificateTerm

/-- 继续有效以「施行前已登记」为前提：施行后才登记的适用第二十二条，不适用第六十五条。 -/
theorem pre_existing_validity_requires_prior_registration (t : Bool) :
    preExistingRegistrationValid false t = false := by
  simp [preExistingRegistrationValid]

/-- 证书有效期限届满即不再受第六十五条保护。 -/
theorem expired_certificate_not_protected (r : Bool) :
    preExistingRegistrationValid r false = false := by
  simp [preExistingRegistrationValid]

/-- 施行前登记且在证书有效期限内，名称继续有效。 -/
theorem pre_existing_name_continues : preExistingRegistrationValid true true = true := rfl

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二条的原文与版本定位。引文逐字取自 `corpus/collective_economic_organization_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 2, "1"⟩
  quotation := "本法所称农村集体经济组织，是指以土地集体所有为基础，依法代表成员集体行使所有权，实行家庭承包经营为基础、统分结合双层经营体制的区域性经济组织，包括乡镇级农村集体经济组织、村级农村集体经济组织、组级农村集体经济组织。"

/-- 第六条的原文。 -/
@[legal_source] def statuteText6 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 6, "1-3"⟩
  quotation := "农村集体经济组织依照本法登记，取得特别法人资格，依法从事与其履行职能相适应的民事活动。\n\n农村集体经济组织不适用有关破产法律的规定。\n\n农村集体经济组织可以依法出资设立或者参与设立公司、农民专业合作社等市场主体，以其出资为限对其设立或者参与设立的市场主体的债务承担责任。"

/-- 第十九条的原文。 -/
@[legal_source] def statuteText19 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 19, "1-3"⟩
  quotation := "农村集体经济组织应当具备下列条件：\n（一）有符合本法规定的成员；\n（二）有符合本法规定的集体财产；\n（三）有符合本法规定的农村集体经济组织章程；\n（四）有符合本法规定的名称和住所；\n（五）有符合本法规定的组织机构。\n\n符合前款规定条件的村一般应当设立农村集体经济组织，村民小组可以根据情况设立农村集体经济组织；乡镇确有需要的，可以设立农村集体经济组织。\n\n设立农村集体经济组织不得改变集体土地所有权。"

/-- 第二十条的原文。 -/
@[legal_source] def statuteText20 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 20, "1-3"⟩
  quotation := "农村集体经济组织章程应当载明下列事项：\n（一）农村集体经济组织的名称、法定代表人、住所和财产范围；\n（二）农村集体经济组织成员确认规则和程序；\n（三）农村集体经济组织的机构；\n（四）集体财产经营和财务管理；\n（五）集体经营性财产收益权的量化与分配；\n（六）农村集体经济组织的变更和注销；\n（七）需要载明的其他事项。\n\n农村集体经济组织章程应当报乡镇人民政府、街道办事处和县级人民政府农业农村主管部门备案。\n\n国务院农业农村主管部门根据本法和其他有关法律法规制定农村集体经济组织示范章程。"

/-- 第二十一条的原文。 -/
@[legal_source] def statuteText21 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 21, "1-2"⟩
  quotation := "农村集体经济组织的名称中应当标明“集体经济组织”字样，以及所在县、不设区的市、市辖区、乡、民族乡、镇、村或者组的名称。\n\n农村集体经济组织以其主要办事机构所在地为住所。"

/-- 第二十二条的原文。 -/
@[legal_source] def statuteText22 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 22, "1-2"⟩
  quotation := "农村集体经济组织成员大会表决通过本农村集体经济组织章程、确认本农村集体经济组织成员、选举本农村集体经济组织理事会成员、监事会成员或者监事后，应当及时向县级以上地方人民政府农业农村主管部门申请登记，取得农村集体经济组织登记证书。\n\n农村集体经济组织登记办法由国务院农业农村主管部门制定。"

/-- 第二十三条的原文。 -/
@[legal_source] def statuteText23 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 23, "1-4"⟩
  quotation := "农村集体经济组织合并的，应当在清产核资的基础上编制资产负债表和财产清单。\n\n农村集体经济组织合并的，应当由各自的成员大会形成决定，经乡镇人民政府、街道办事处审核后，报县级以上地方人民政府批准。\n\n农村集体经济组织应当在获得批准合并之日起十日内通知债权人，债权人可以要求农村集体经济组织清偿债务或者提供相应担保。\n\n合并各方的债权债务由合并后的农村集体经济组织承继。"

/-- 第二十四条的原文。 -/
@[legal_source] def statuteText24 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 24, "1-4"⟩
  quotation := "农村集体经济组织分立的，应当在清产核资的基础上分配财产、分解债权债务。\n\n农村集体经济组织分立的，应当由成员大会形成决定，经乡镇人民政府、街道办事处审核后，报县级以上地方人民政府批准。\n\n农村集体经济组织应当在获得批准分立之日起十日内通知债权人。\n\n农村集体经济组织分立前的债权债务，由分立后的农村集体经济组织享有连带债权，承担连带债务，但是农村集体经济组织分立时已经与债权人或者债务人达成清偿债务的书面协议的，从其约定。"

/-- 第二十五条的原文。 -/
@[legal_source] def statuteText25 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 25, "1-2"⟩
  quotation := "农村集体经济组织合并、分立或者登记事项变动的，应当办理变更登记。\n\n农村集体经济组织因合并、分立等原因需要解散的，依法办理注销登记后终止。"

/-- 第六十四条的原文。 -/
@[legal_source] def statuteText64 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 64, "1-2"⟩
  quotation := "未设立农村集体经济组织的，村民委员会、村民小组可以依法代行农村集体经济组织的职能。\n\n村民委员会、村民小组依法代行农村集体经济组织职能的，讨论决定有关集体财产和成员权益的事项参照适用本法的相关规定。"

/-- 第六十五条的原文。 -/
@[legal_source] def statuteText65 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 65, "1"⟩
  quotation := "本法施行前已经按照国家规定登记的农村集体经济组织及其名称，本法施行后在法人登记证书有效期限内继续有效。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (actingAppliesByReference, actingAuthorized, allCharterItems, allLevels, bankruptcyLawApplies,
   basisAvailable, certificateHeld, changeRegistrationRequired, charterComplete, charterFiled,
   creditorNoticeTimely, domicileCompliant, establishmentDuty,
   formationConditionsMet, formationWith, hasSpecialLegalPersonStatus, jointLiability,
   levelIndex, marketEntityLiability, mergedSuccessionClaims, mergerProcedureLawful,
   modelCharterAuthority, nameCompliant, organizationExists, preExistingRegistrationValid,
   recoveryFromSuccessor, registrationCompleted, registrationPrerequisites,
   registrationRuleAuthority, splitNoticeTimely, splitProcedureLawful, undistributedProperty)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第二条的层级定义、第十九条的设立条件、第二十条至第二十二条的章程与登记、第二十三条至第二十五条的合并分立与终止、第六十四条至第六十五条的代行与过渡"
      scopeNote := "只建模法人地位与组织登记；成员身份、组织机构表决、财产分配与法律责任另属本批其他模块"
      supporting :=
        [⟨statuteText6, .relatedProvision, "第六条的法人资格、破产法不适用与出资为限的责任是本模块资格判断的直接依据"⟩,
         ⟨statuteText19, .relatedProvision, "第十九条提供设立条件与本模块全部设立判断的要件来源"⟩,
         ⟨statuteText20, .relatedProvision, "第二十条提供章程必备事项与备案义务"⟩,
         ⟨statuteText21, .relatedProvision, "第二十一条的名称与住所规则经第十九条第四项进入设立条件"⟩,
         ⟨statuteText22, .relatedProvision, "第二十二条提供登记前置与登记证书规则"⟩,
         ⟨statuteText23, .relatedProvision, "第二十三条提供合并程序、十日期限与概括承继"⟩,
         ⟨statuteText24, .relatedProvision, "第二十四条提供分立程序、十日期限与连带责任及协议例外"⟩,
         ⟨statuteText25, .relatedProvision, "第二十五条提供变更登记与注销终止的条件关系"⟩,
         ⟨statuteText64, .relatedProvision, "第六十四条提供未设立情形下的职能代行与参照适用"⟩,
         ⟨statuteText65, .relatedProvision, "第六十五条提供施行前登记名称的过渡效力"⟩]
      assumptions := ["金额一律以「分」为单位的自然数记录", "十日期限以批准日为起算基准日，起算日是否计入属民法典期间规则的射程"]
      externalFacts := ["成员、财产、章程、名称与住所、组织机构是否符合本法规定的具体认定", "清产核资与资产负债表、财产清单的编制结果", "债权人通知的实际送达之日", "施行前登记与法人登记证书有效期限的事实"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationStatus
