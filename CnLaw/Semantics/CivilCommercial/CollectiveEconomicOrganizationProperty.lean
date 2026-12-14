import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationProperty

《中华人民共和国农村集体经济组织法》（2024-06-28 通过，2025-05-01 施行）第三批语义精装：
**集体财产、经营方式、收益权份额与收益分配**。

## 覆盖条文

第五条（十二项职能中的财产经营部分）、第三十六条（集体财产范围与不得分割）、
第三十八条（其他农村土地的三类经营方式）、第三十九条（集体经营性建设用地的用途顺序）、
第四十条（收益权份额量化与可量化财产的范围）、第四十二条（公积公益金提取与剩余分配）、
第四十四条（财务会计与资金账户）、第四十五条（财务公布）、第四十六条（年度报告与分配方案的
查阅期限）。

## 建模口径

1. **所有权与收益权分离是本模块的核心结构**。第三十六条第二款规定集体财产「不得分割到成员
   个人」，第四十条第一款则允许把经营性财产的**收益权**以份额形式量化到成员。两者不矛盾：
   不可分割的是所有权，可量化的是收益权。本模块把两者建成两个独立的判断，并以定理固定
   「份额不是所有权」。
2. **可量化财产的范围是封闭列举**。第四十条第二款把量化对象限定为第三十六条第一款第一项中
   **可以依法入市、流转的财产用益物权**，加上第二项、第四项至第七项。第三项（教育、科技、
   文化、卫生、体育、交通等设施和农村人居环境基础设施）与第八项（其他财产）**不在其中**，
   本模块以定理显性固定这两处排除，不把「其他财产」当作兜底而扩张量化范围。
3. **金额一律用「分」的 `Nat`**。份额分配保存为分子（可分配收益 × 份额）与共同分母（份额
   总和），不做除法，避免在「分」上产生舍入；由此分配总额的上限可以写成精确不等式。
4. **公积公益金的提取以当年收益为上限**：第四十二条的提取对象是「当年收益」，故提取额不可能
   超过当年收益，可分配收益因此非负且不超过当年收益。
5. **第四十六条的「十日前」是提供给成员查阅的最后期限**，与第二十七条的会议通知期限同为十日，
   但方向相反：一个是会前通知，一个是会前提供资料。

## 不建模的部分

第三十七条（各类财产使用管理所依据的下位法）、第四十一条（探索途径）、第四十三条（省级
财产管理具体办法）、第四十七条（审计办法）均为授权下位法，本模块只登记授权主体，不代建。
第三十八条第二款、第三十九条的行政规划安排属政策裁量，不设判定要件。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationProperty

/-! ## 一、集体财产的范围与不可分割（第三十六条） -/

/-- 第三十六条第一款的八类集体财产。枚举本身不作出法律判断。 -/
@[legal_auxiliary "集体财产类别的枚举，本身不作出法律判断"]
inductive PropertyCategory where
  /-- 第一项：集体所有的土地和森林、山岭、草原、荒地、滩涂。 -/
  | landAndForests
  /-- 第二项：集体所有的建筑物、生产设施、农田水利设施。 -/
  | buildingsAndFacilities
  /-- 第三项：教育、科技、文化、卫生、体育、交通等设施和农村人居环境基础设施。 -/
  | publicServiceFacilities
  /-- 第四项：集体所有的资金。 -/
  | funds
  /-- 第五项：集体投资兴办的企业和集体持有的其他经济组织的股权及其他投资性权利。 -/
  | equityInvestments
  /-- 第六项：集体所有的无形资产。 -/
  | intangibleAssets
  /-- 第七项：接受国家扶持、社会捐赠、减免税费等形成的财产。 -/
  | stateSupportAndDonations
  /-- 第八项：集体所有的其他财产。 -/
  | otherProperty
  deriving DecidableEq, Repr

/-- 第三十六条第一款的八类集体财产清单。 -/
@[legal_model]
def allPropertyCategories : List PropertyCategory :=
  [.landAndForests, .buildingsAndFacilities, .publicServiceFacilities, .funds, .equityInvestments,
   .intangibleAssets, .stateSupportAndDonations, .otherProperty]

/-- 集体财产共八类且互不重复。 -/
theorem property_categories_cardinality :
    allPropertyCategories.length = 8 ∧ allPropertyCategories.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allPropertyCategories]

/-- 财产类别清单闭合。 -/
theorem property_categories_complete (c : PropertyCategory) : c ∈ allPropertyCategories := by
  cases c <;> simp [allPropertyCategories]

/-- 第三十六条第二款：集体财产由成员集体所有、由组织依法代表行使所有权，不得分割到成员个人。 -/
@[legal_model]
def mayDivideCollectivePropertyToIndividuals : Bool := false

/-- **集体所有权不可分割**：第三十六条第二款的禁止是绝对的，与第四十条的收益权量化并行不悖。 -/
theorem collective_property_not_divisible : mayDivideCollectivePropertyToIndividuals = false := rfl

/-! ## 二、可量化财产的范围（第四十条第二款） -/

/-- 第四十条第二款：可量化的经营性财产，限于第三十六条第一款第一项中**可以依法入市、流转的
财产用益物权**，以及第二项、第四项至第七项。 -/
@[legal_model]
def inQuantifiableBase : PropertyCategory → Bool
  | .landAndForests => true
  | .buildingsAndFacilities => true
  | .publicServiceFacilities => false
  | .funds => true
  | .equityInvestments => true
  | .intangibleAssets => true
  | .stateSupportAndDonations => true
  | .otherProperty => false

/-- 第三项（公共服务设施与农村人居环境基础设施）不在量化范围。 -/
theorem public_facilities_not_quantifiable : inQuantifiableBase .publicServiceFacilities = false := rfl

/-- 第八项（其他财产）不在量化范围：第四十条第二款是封闭列举，不能由「其他」扩张。 -/
theorem other_property_not_quantifiable : inQuantifiableBase .otherProperty = false := rfl

/-- 第一项的土地类财产仍以「可以依法入市、流转的用益物权」为限，不是全部土地类财产。 -/
@[legal_model]
def landQuantifiable (transferableUsufruct : Bool) : Bool :=
  transferableUsufruct

/-- 不可依法入市、流转的土地类财产不在量化范围。 -/
theorem non_transferable_land_not_quantifiable :
    landQuantifiable false = false := rfl

/-- 可量化的财产类别恰为六类：八类减去第三项与第八项。 -/
theorem quantifiable_categories_count :
    (allPropertyCategories.filter inQuantifiableBase).length = 6 := by
  decide

/-- 可量化范围是集体财产类别的真子集。 -/
theorem quantifiable_proper_subset :
    (allPropertyCategories.filter inQuantifiableBase).length < allPropertyCategories.length := by
  decide

/-! ## 三、所有权与收益权的分离（第三十六条与第四十条） -/

/-- 第四十条第一款：经营性财产的收益权可以份额形式量化到成员，作为参与集体收益分配的基本
依据。 -/
@[legal_model]
def incomeRightQuantifiable : Bool := true

/-- **份额是收益权而不是所有权**：不可分割的是集体所有权，可量化的是收益权，两项同时成立。 -/
theorem shares_are_income_rights_not_ownership :
    mayDivideCollectivePropertyToIndividuals = false ∧ incomeRightQuantifiable = true :=
  ⟨rfl, rfl⟩

/-- 收益权份额的载体：成员编号与该成员持有的份额。结构本身不作出法律判断。 -/
@[legal_auxiliary "收益权份额的承载结构，本身不作出法律判断"]
structure Share where
  /-- 成员编号。 -/
  member : Nat
  /-- 量化到该成员的份额单位数。 -/
  units : Nat
  deriving DecidableEq, Repr

/-- 量化总份额：第四十二条分配比例的分母。 -/
@[legal_model]
def totalShares (shares : List Share) : Nat :=
  (shares.map Share.units).sum

/-- 总份额的递推展开。 -/
theorem totalShares_cons (s : Share) (ss : List Share) :
    totalShares (s :: ss) = s.units + totalShares ss := rfl

/-- 台账内有正份额时总份额为正，分配比例才有意义。 -/
theorem totalShares_positive (s : Share) (ss : List Share) (h : 0 < s.units) :
    0 < totalShares (s :: ss) := by
  rw [totalShares_cons]
  omega

/-! ## 四、公积公益金的提取（第四十二条） -/

/-- 第四十二条：从当年收益中按规定提取公积公益金，提取额以当年收益为上限。 -/
@[legal_model]
def extractedReserve (incomeFen reserveFen : Nat) : Nat :=
  min reserveFen incomeFen

/-- 提取额不超过当年收益。 -/
theorem reserve_within_income (i r : Nat) : extractedReserve i r ≤ i := by
  unfold extractedReserve
  exact Nat.min_le_right _ _

/-- 提取额不超过章程规定的应提数额。 -/
theorem reserve_within_stipulated (i r : Nat) : extractedReserve i r ≤ r := by
  unfold extractedReserve
  exact Nat.min_le_left _ _

/-- 第四十二条的剩余可分配收益：当年收益减去提取的公积公益金。 -/
@[legal_model]
def distributableIncome (incomeFen reserveFen : Nat) : Nat :=
  incomeFen - reserveFen

/-- 可分配收益不超过当年收益：提取不会使分配额超过收益。 -/
theorem distributable_within_income (i r : Nat) : distributableIncome i r ≤ i := by
  unfold distributableIncome
  omega

/-- 无当年收益即无可分配收益：亏损不得分配。 -/
theorem no_income_no_distribution (r : Nat) : distributableIncome 0 r = 0 := by
  unfold distributableIncome
  simp

/-- 提取额不低于当年收益时，可分配收益归零：公积公益金优先于成员分配。 -/
theorem full_reserve_no_distribution (i r : Nat) (h : i ≤ r) : distributableIncome i r = 0 := by
  unfold distributableIncome
  omega

/-- 未提取公积公益金时，当年收益全部进入可分配收益。 -/
theorem no_reserve_full_distribution (i : Nat) : distributableIncome i 0 = i := by
  unfold distributableIncome
  simp

/-! ## 五、按份额分配的守恒与上限（第四十二条与第四十条） -/

/-- 按份额分配的分子台账：成员编号与该成员应得的分子（可分配收益 × 份额）。分母为总份额。
以分子／分母保存精确比例，不做除法。 -/
@[legal_model]
def shareNumerators (incomeFen : Nat) (shares : List Share) : List (Nat × Nat) :=
  shares.map fun s => (s.member, incomeFen * s.units)

/-- 常数乘各项份额后的和等于常数乘份额和：分配守恒的算术引理。 -/
@[legal_auxiliary "分配守恒的算术引理：常数乘各项份额后的和等于常数乘份额和"]
theorem mul_sum_units (shares : List Share) (k : Nat) :
    (shares.map fun s => k * s.units).sum = k * totalShares shares := by
  unfold totalShares
  induction shares with
  | nil => simp
  | cons s rest ih => simp [ih, Nat.mul_add]

/-- **分配守恒**：各成员分子的总和等于「可分配收益 × 总份额」。

这是「按量化份额分配」的精确表述：以同一分母结算时，既不多分也不少分。 -/
theorem numerators_conserve (incomeFen : Nat) (shares : List Share) :
    ((shareNumerators incomeFen shares).map Prod.snd).sum =
      incomeFen * totalShares shares := by
  unfold shareNumerators
  rw [List.map_map]
  exact mul_sum_units shares incomeFen

/-- **分配上限**：可分配收益以当年收益为上限，故按份额分配后的总额亦以「当年收益 × 总份额」
为上限——第四十二条不会产生超过当年收益的分配。 -/
theorem distribution_capped_by_income (i r : Nat) (shares : List Share) :
    ((shareNumerators (distributableIncome i r) shares).map Prod.snd).sum ≤ i * totalShares shares := by
  rw [numerators_conserve]
  exact Nat.mul_le_mul_right _ (distributable_within_income i r)

/-- 单个成员的分配分子不超过「当年收益 × 其份额」。 -/
theorem member_numerator_le_income_times_units (i r : Nat) (s : Share) :
    distributableIncome i r * s.units ≤ i * s.units := by
  exact Nat.mul_le_mul_right _ (distributable_within_income i r)

/-- 份额更多的成员获得不少于份额更少者的分配分子（在可分配收益为正时严格更多）。 -/
@[legal_auxiliary "分配单调性的算术引理：乘法对份额的比较保持序关系"]
theorem numerator_monotone_in_units (incomeFen u u' : Nat) (h : u ≤ u') :
    incomeFen * u ≤ incomeFen * u' :=
  Nat.mul_le_mul_left _ h

/-- 可分配收益为正时，份额严格更大的成员分得严格更多。 -/
@[legal_auxiliary "分配单调性的算术引理：正收益下乘法严格保持份额的比较"]
theorem numerator_strictly_monotone (incomeFen u u' : Nat) (hi : 0 < incomeFen) (h : u < u') :
    incomeFen * u < incomeFen * u' :=
  Nat.mul_lt_mul_of_pos_left h hi

/-- 份额合计为零时不产生任何分配分子：无份额者无分配依据。 -/
theorem zero_total_shares_no_distribution (incomeFen : Nat) (ss : List Share)
    (h : totalShares ss = 0) :
    ((shareNumerators incomeFen ss).map Prod.snd).sum = 0 := by
  rw [numerators_conserve, h, Nat.mul_zero]

/-! ## 六、经营方式（第三十八条、第三十九条） -/

/-- 第三十八条的三类经营方式。枚举本身不作出法律判断。 -/
@[legal_auxiliary "经营方式的枚举，本身不作出法律判断"]
inductive OperationMode where
  /-- 直接组织经营。 -/
  | directOperation
  /-- 依法实行承包经营。 -/
  | contractOperation
  /-- 依法采取土地经营权出租、入股等方式经营。 -/
  | leaseOrEquityOperation
  deriving DecidableEq, Repr

/-- 第三十八条的三类经营方式清单。 -/
@[legal_model]
def allOperationModes : List OperationMode :=
  [.directOperation, .contractOperation, .leaseOrEquityOperation]

/-- 经营方式共三类且互不重复。 -/
theorem operation_modes_cardinality : allOperationModes.length = 3 ∧ allOperationModes.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allOperationModes]

/-- 第三十八条的射程：限于「依法应当实行家庭承包的耕地、林地、草地以外的其他农村土地」。 -/
@[legal_model]
def directOperationAllowed (isFamilyContractLand : Bool) : Bool :=
  !isFamilyContractLand

/-- 家庭承包的耕地、林地、草地不得由组织直接组织经营：第三十八条把这类土地留给第三十七条的
承包经营。 -/
theorem family_contract_land_not_directly_operated :
    directOperationAllowed true = false := rfl

/-- 家庭承包地以外的其他农村土地可以由组织直接组织经营。 -/
theorem other_land_directly_operable : directOperationAllowed false = true := rfl

/-- 第三十九条：集体经营性建设用地应当优先用于保障乡村产业发展和乡村建设，也可以依法通过
出让、出租等方式交由单位或者个人有偿使用。 -/
@[legal_model]
def constructionLandPriority (usedForRuralIndustry : Bool) (paidTransferAllowed : Bool) : Bool :=
  usedForRuralIndustry || paidTransferAllowed

/-- 「优先」是顺序规则而非唯一用途：用于乡村产业与依法有偿出让两种用途都被允许。 -/
theorem construction_land_two_uses :
    constructionLandPriority false true = true ∧ constructionLandPriority true false = true :=
  ⟨rfl, rfl⟩

/-- 既不用于乡村产业也不依法出让出租的用途不落入第三十九条。 -/
theorem construction_land_no_use : constructionLandPriority false false = false := rfl

/-! ## 七、财务会计与资金账户（第四十四条） -/

/-- 第四十四条第三款：集体所有的资金不得存入以个人名义开立的账户。 -/
@[legal_model]
def fundAccountCompliant (inPersonalAccount : Bool) : Bool :=
  !inPersonalAccount

/-- 存入个人名义账户即违反第四十四条第三款。 -/
theorem personal_account_prohibited : fundAccountCompliant true = false := rfl

/-- 存入集体账户符合要求。 -/
theorem collective_account_compliant : fundAccountCompliant false = true := rfl

/-- 第四十四条第二款：应当设置会计机构，或者设置会计人员并指定会计主管人员，也可以按照
规定委托代理记账。 -/
@[legal_model]
def accountingArrangementOk (hasAccountingOffice hasAccountingStaffOrAgent : Bool) : Bool :=
  hasAccountingOffice || hasAccountingStaffOrAgent

/-- 既无会计机构也无会计人员（或代理记账）即违反第四十四条第二款。 -/
theorem no_accounting_arrangement_breaches : accountingArrangementOk false false = false := rfl

/-- 设置会计机构或设置会计人员（含委托代理记账）之一即可。 -/
theorem either_accounting_arrangement :
    accountingArrangementOk true false = true ∧ accountingArrangementOk false true = true :=
  ⟨rfl, rfl⟩

/-- 第四十四条第一款的授权：按国务院有关部门制定的农村集体经济组织财务会计制度进行财务
管理和会计核算（授权下位法，本模块只登记授权主体）。 -/
@[legal_model]
def accountingRuleAuthority : Option String := some "国务院有关部门"

/-- 财务会计制度的制定主体是国务院有关部门。 -/
theorem accounting_rules_delegated : accountingRuleAuthority = some "国务院有关部门" := rfl

/-! ## 八、财务公布与查阅期限（第四十五条、第四十六条） -/

/-- 第四十五条：定期公布财务情况；集体财产使用管理情况与重大事项应当及时公布。 -/
@[legal_model]
def disclosureComplete (periodicDisclosure majorMattersDisclosure : Bool) : Bool :=
  periodicDisclosure && majorMattersDisclosure

/-- 只做定期公布而不及时公布重大事项，不构成第四十五条的完整履行。 -/
theorem periodic_only_insufficient : disclosureComplete true false = false := rfl

/-- 两项都做到才构成完整公布。 -/
theorem full_disclosure : disclosureComplete true true = true := rfl

/-- 第四十五条末句：理事会应当保证所公布事项的真实性。 -/
@[legal_model]
def councilGuaranteesTruthfulness (truthful : Bool) : Bool :=
  truthful

/-- 公布事项不真实即违反第四十五条末句。 -/
theorem untruthful_disclosure_breaches : councilGuaranteesTruthfulness false = false := rfl

/-- 第四十六条：年度经营报告、年度财务会计报告和收益分配方案，应当于成员大会、成员代表大会
召开十日前提供给成员查阅。「十日前」以提供日加十日不迟于会议日为准。 -/
@[legal_model]
def reportProvidedTimely (meetingDay provideDay : Nat) : Bool :=
  decide (provideDay + 10 ≤ meetingDay)

/-- 会议前十日提供即为及时。 -/
theorem provide_ten_days_before (m p : Nat) (h : p + 10 ≤ m) : reportProvidedTimely m p = true := by
  simp [reportProvidedTimely, h]

/-- 恰好提前十日提供仍属及时：期限起点为闭。 -/
theorem provide_exactly_ten_days_before (m : Nat) (h : 10 ≤ m) :
    reportProvidedTimely m (m - 10) = true := by
  unfold reportProvidedTimely
  rw [decide_eq_true_iff]
  omega

/-- 只提前九日提供即违反第四十六条。 -/
theorem provide_nine_days_before_late (m : Nat) (h : 10 ≤ m) :
    reportProvidedTimely m (m - 9) = false := by
  unfold reportProvidedTimely
  rw [decide_eq_false_iff_not]
  omega

/-- 会议当日提供即违反第四十六条。 -/
theorem provide_on_meeting_day_late (m : Nat) : reportProvidedTimely m m = false := by
  unfold reportProvidedTimely
  rw [decide_eq_false_iff_not]
  omega

/-- 第四十六条的三份文件：年度经营报告、年度财务会计报告与收益分配方案，缺一即为不完整提供。 -/
@[legal_model]
def annualReportComplete (operationReport financialReport distributionPlan : Bool) : Bool :=
  operationReport && financialReport && distributionPlan

/-- 缺收益分配方案即不完整。 -/
theorem missing_distribution_plan_incomplete (a b : Bool) :
    annualReportComplete a b false = false := by
  simp [annualReportComplete]

/-- 三份文件齐备即为完整。 -/
theorem annual_report_all_present : annualReportComplete true true true = true := rfl

/-! ## 九、职能清单中的财产经营事项（第五条） -/

/-- 第五条十二项职能中与财产经营直接相关的五项。枚举本身不作出法律判断。 -/
@[legal_auxiliary "职能事项的枚举，本身不作出法律判断"]
inductive PropertyFunction where
  /-- 第五项：组织开展集体财产经营、管理。 -/
  | operateCollectiveProperty
  /-- 第六项：决定集体出资的企业所有权变动。 -/
  | decideEnterpriseOwnershipChange
  /-- 第七项：分配、使用集体收益。 -/
  | distributeCollectiveIncome
  /-- 第八项：分配、使用集体土地被征收征用的土地补偿费等。 -/
  | distributeLandCompensation
  /-- 第四项：使用集体经营性建设用地或者通过出让、出租等方式交由单位、个人使用。 -/
  | useConstructionLand
  deriving DecidableEq, Repr

/-- 五项财产经营职能的清单。 -/
@[legal_model]
def allPropertyFunctions : List PropertyFunction :=
  [.operateCollectiveProperty, .decideEnterpriseOwnershipChange, .distributeCollectiveIncome,
   .distributeLandCompensation, .useConstructionLand]

/-- 财产经营职能共五项且互不重复。 -/
theorem property_functions_cardinality :
    allPropertyFunctions.length = 5 ∧ allPropertyFunctions.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allPropertyFunctions]

/-- 收益分配与土地补偿费分配是两项独立职能：第五条把两者分列于第七项与第八项，
不能以「分配集体收益」一项涵盖土地补偿费的分配。 -/
@[legal_auxiliary "职能清单内部的枚举结构核对，不承载独立的法律判断"]
theorem income_and_compensation_separate :
    PropertyFunction.distributeCollectiveIncome ≠ PropertyFunction.distributeLandCompensation := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第三十六条的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 36, "1-2"⟩
  quotation := "集体财产主要包括：\n（一）集体所有的土地和森林、山岭、草原、荒地、滩涂；\n（二）集体所有的建筑物、生产设施、农田水利设施；\n（三）集体所有的教育、科技、文化、卫生、体育、交通等设施和农村人居环境基础设施；\n（四）集体所有的资金；\n（五）集体投资兴办的企业和集体持有的其他经济组织的股权及其他投资性权利；\n（六）集体所有的无形资产；\n（七）集体所有的接受国家扶持、社会捐赠、减免税费等形成的财产；\n（八）集体所有的其他财产。\n\n集体财产依法由农村集体经济组织成员集体所有，由农村集体经济组织依法代表成员集体行使所有权，不得分割到成员个人。"

/-- 第三十八条的原文。 -/
@[legal_source] def statuteText38 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 38, "1"⟩
  quotation := "依法应当实行家庭承包的耕地、林地、草地以外的其他农村土地，农村集体经济组织可以直接组织经营或者依法实行承包经营，也可以依法采取土地经营权出租、入股等方式经营。"

/-- 第三十九条的原文。 -/
@[legal_source] def statuteText39 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 39, "1"⟩
  quotation := "对符合国家规定的集体经营性建设用地，农村集体经济组织应当优先用于保障乡村产业发展和乡村建设，也可以依法通过出让、出租等方式交由单位或者个人有偿使用。"

/-- 第四十条的原文。 -/
@[legal_source] def statuteText40 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 40, "1-3"⟩
  quotation := "农村集体经济组织可以将集体所有的经营性财产的收益权以份额形式量化到本农村集体经济组织成员，作为其参与集体收益分配的基本依据。\n\n集体所有的经营性财产包括本法第三十六条第一款第一项中可以依法入市、流转的财产用益物权和第二项、第四项至第七项的财产。\n\n国务院农业农村主管部门可以根据本法制定集体经营性财产收益权量化的具体办法。"

/-- 第四十二条的原文。 -/
@[legal_source] def statuteText42 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 42, "1"⟩
  quotation := "农村集体经济组织当年收益应当按照农村集体经济组织章程规定提取公积公益金，用于弥补亏损、扩大生产经营等，剩余的可分配收益按照量化给农村集体经济组织成员的集体经营性财产收益权份额进行分配。"

/-- 第四十四条的原文。 -/
@[legal_source] def statuteText44 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 44, "1-3"⟩
  quotation := "农村集体经济组织应当按照国务院有关部门制定的农村集体经济组织财务会计制度进行财务管理和会计核算。\n\n农村集体经济组织应当根据会计业务的需要，设置会计机构，或者设置会计人员并指定会计主管人员，也可以按照规定委托代理记账。\n\n集体所有的资金不得存入以个人名义开立的账户。"

/-- 第四十五条的原文。 -/
@[legal_source] def statuteText45 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 45, "1"⟩
  quotation := "农村集体经济组织应当定期将财务情况向农村集体经济组织成员公布。集体财产使用管理情况、涉及农村集体经济组织及其成员利益的重大事项应当及时公布。农村集体经济组织理事会应当保证所公布事项的真实性。"

/-- 第四十六条的原文。 -/
@[legal_source] def statuteText46 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 46, "1"⟩
  quotation := "农村集体经济组织应当编制年度经营报告、年度财务会计报告和收益分配方案，并于成员大会、成员代表大会召开十日前，提供给农村集体经济组织成员查阅。"

/-- 第五条的原文。 -/
@[legal_source] def statuteText5 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 5, "1"⟩
  quotation := "农村集体经济组织依法代表成员集体行使所有权，履行下列职能：\n（一）发包农村土地；\n（二）办理农村宅基地申请、使用事项；\n（三）合理开发利用和保护耕地、林地、草地等土地资源并进行监督；\n（四）使用集体经营性建设用地或者通过出让、出租等方式交由单位、个人使用；\n（五）组织开展集体财产经营、管理；\n（六）决定集体出资的企业所有权变动；\n（七）分配、使用集体收益；\n（八）分配、使用集体土地被征收征用的土地补偿费等；\n（九）为成员的生产经营提供技术、信息等服务；\n（十）支持和配合村民委员会在村党组织领导下开展村民自治；\n（十一）支持农村其他经济组织、社会组织依法发挥作用；\n（十二）法律法规和农村集体经济组织章程规定的其他职能。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (accountingArrangementOk, accountingRuleAuthority, allOperationModes, allPropertyCategories,
   allPropertyFunctions, annualReportComplete, constructionLandPriority,
   councilGuaranteesTruthfulness, directOperationAllowed, disclosureComplete,
   distributableIncome, extractedReserve, fundAccountCompliant,
   inQuantifiableBase, incomeRightQuantifiable, landQuantifiable,
   mayDivideCollectivePropertyToIndividuals, reportProvidedTimely, shareNumerators, totalShares)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第三十六条的财产范围与不可分割、第四十条的可量化范围与收益权份额、第四十二条的公积公益金提取与按份额分配、第三十八条与第三十九条的经营方式、第四十四条至第四十六条的财务会计与公布义务"
      scopeNote := "只建模财产范围、经营方式与收益分配；成员身份、组织机构表决、法律责任另属本批其他模块"
      supporting :=
        [⟨statuteText5, .relatedProvision, "第五条提供财产经营与收益分配的职能依据"⟩,
         ⟨statuteText38, .relatedProvision, "第三十八条提供家庭承包地以外土地的三类经营方式"⟩,
         ⟨statuteText39, .relatedProvision, "第三十九条提供集体经营性建设用地的用途顺序"⟩,
         ⟨statuteText40, .relatedProvision, "第四十条提供收益权量化与可量化财产范围的封闭列举"⟩,
         ⟨statuteText42, .relatedProvision, "第四十二条提供公积公益金提取与剩余可分配收益的分配规则"⟩,
         ⟨statuteText44, .relatedProvision, "第四十四条提供财务会计制度、会计机构与资金账户的禁止"⟩,
         ⟨statuteText45, .relatedProvision, "第四十五条提供财务公布义务与真实性保证"⟩,
         ⟨statuteText46, .relatedProvision, "第四十六条提供三份文件与会议前十日的查阅期限"⟩]
      assumptions := ["金额一律以「分」为单位的自然数记录", "份额分配以分子／分母保存精确比例，不做除法", "第四十六条的十日期限以提供日加十日不迟于会议日表达"]
      externalFacts := ["当年收益的核算结果", "章程规定的公积公益金提取比例与数额", "各成员持有的量化份额", "集体经营性建设用地的规划用途", "会计业务需要与代理记账安排的事实"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationProperty

