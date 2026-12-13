import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.TradeUnionLaw

/-!
# CnLaw.Semantics.TradeUnionSupervisionFinance — 《工会法》第 20、24、25、43、45、47 条

依据语料 `corpus/trade_union_law.md`（2021 修正）：

- 第二十条：违反职工代表大会制度和其他民主管理制度时工会要求纠正权；法律、法规规定
  应当提交职工大会或职工代表大会审议、通过、决定的事项，单位应当依法办理。
- 第二十四条：对新建、扩建企业和技术改造工程中的劳动条件与安全卫生设施，工会监督
  「同时设计、同时施工、同时投产使用」；对工会意见，企业或主管部门应当认真处理并
  **书面**通知工会。
- 第二十五条：违章指挥、强令冒险作业或明显重大事故隐患与职业危害，工会有建议权，
  企业应当及时研究答复；危及职工生命安全时，工会可建议组织撤离，企业**必须**及时
  作出处理决定。
- 第四十三条：五项经费来源；第二项在税前列支；经费主要用于为职工服务和工会活动。
- 第四十五条：经费独立原则、预算、决算、经费审查监督制度、经费审查委员会四要件。
- 第四十七条：财产、经费与国家拨给使用的不动产，禁止侵占、挪用、任意调拨。

建模边界：不核定「正当理由」「明显重大」「危及生命安全」等外部事实，不计算经费金额
（金额口径见 `TradeUnionFunds` 与工会法司法解释第四条第二款）。
-/

namespace CnLaw.Semantics.TradeUnionSupervisionFinance

/-! ## 一、第二十条：民主管理纠正权 -/

/-- 第二十条第一款的适用前提与效果。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure DemocraticFacts where
  /-- 单位是否违反职工代表大会制度或其他民主管理制度。 -/
  violatesDemocraticSystem : Bool
  /-- 工会是否已要求纠正。 -/
  unionDemandedCorrection : Bool
  deriving DecidableEq, Repr

/-- 工会要求纠正的权利以存在违反为前提；未违反时该权利无适用对象。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def correctionRightApplies (f : DemocraticFacts) : Prop := f.violatesDemocraticSystem = true

theorem no_violation_no_correction_right :
    ¬ correctionRightApplies ⟨false, true⟩ := by
  simp [correctionRightApplies]

/-- 第二十条第二款：法律、法规规定应当提交职工大会或职工代表大会审议、通过、决定的事项，
    单位应当依法办理——即该义务以"法律、法规有规定"为前提，不是单位自选。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure StatutoryReviewItem where
  /-- 法律、法规是否规定该事项须经职工大会或职工代表大会。 -/
  requiredByStatute : Bool
  /-- 单位是否已依法办理。 -/
  handled : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def statutoryReviewCompliant (i : StatutoryReviewItem) : Prop :=
  i.requiredByStatute = true → i.handled = true

theorem compliant_when_handled : statutoryReviewCompliant ⟨true, true⟩ := by
  simp [statutoryReviewCompliant]

theorem non_compliant_when_skipped : ¬ statutoryReviewCompliant ⟨true, false⟩ := by
  simp [statutoryReviewCompliant]

/-- 法律、法规未规定须经职代会的事项，第二十条第二款不施加办理义务。 -/
theorem no_statute_no_duty : statutoryReviewCompliant ⟨false, false⟩ := by
  simp [statutoryReviewCompliant]

/-! ## 二、第二十四条：三同时监督 -/

/-- 第二十四条的三个环节。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ThreeSimultaneous where
  design : Bool
  construction : Bool
  commissioning : Bool
  deriving DecidableEq, Repr

/-- "同时设计、同时施工、同时投产使用"要求三个环节都为真。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def threeSimultaneousMet (t : ThreeSimultaneous) : Prop :=
  t.design = true ∧ t.construction = true ∧ t.commissioning = true

/-- 缺任一环节即不满足第二十四条。 -/
theorem missing_link_fails (t : ThreeSimultaneous)
    (h : t.design = false ∨ t.construction = false ∨ t.commissioning = false) :
    ¬ threeSimultaneousMet t := by
  rcases t with ⟨d, c, m⟩
  simp only [threeSimultaneousMet] at h ⊢
  rcases h with h | h | h <;> simp [h]

/-- 三个环节全部到位才满足。 -/
theorem all_links_meet : threeSimultaneousMet ⟨true, true, true⟩ := by
  simp [threeSimultaneousMet]

/-- 第二十四条对工会意见的回应要求：认真处理并**书面**通知工会。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def art24RequiresWrittenNotice : Bool := true

/-! ## 三、第二十五条：三类情形与两档回应义务 -/

/-- 第二十五条列举的三类情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art25Situation where
  /-- 违章指挥、强令工人冒险作业。 -/
  | illegalCommand
  /-- 生产过程中的明显重大事故隐患和职业危害。 -/
  | majorHazard
  /-- 危及职工生命安全的情况。 -/
  | imminentDanger
  deriving DecidableEq, Repr

/-- 用人单位在第二十五条下的回应义务。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive EmployerDuty where
  /-- 第一款：应当及时研究答复。 -/
  | researchAndReply
  /-- 第二款：必须及时作出处理决定。 -/
  | decideAndAct
  deriving DecidableEq, Repr

@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def employerDuty : Art25Situation → EmployerDuty
  | .illegalCommand => .researchAndReply
  | .majorHazard => .researchAndReply
  | .imminentDanger => .decideAndAct

/-- 第二十五条只要求第一款的"研究答复"，未要求书面通知；书面通知义务见于第二十四条。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def art25Para1RequiresWrittenNotice : Bool := false

/-- 书面通知义务只见于第二十四条。 -/
theorem written_notice_only_in_art24 :
    art24RequiresWrittenNotice = true ∧ art25Para1RequiresWrittenNotice = false :=
  ⟨rfl, rfl⟩

/-- 两类回应义务的强度。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def dutyStrength : EmployerDuty → Nat
  | .researchAndReply => 1
  | .decideAndAct => 2

/-- 危及生命安全时用人单位承担更强的义务（"必须及时作出处理决定"）。 -/
theorem imminent_danger_imposes_stronger_duty :
    dutyStrength (employerDuty .majorHazard) < dutyStrength (employerDuty .imminentDanger) := by
  decide

/-- 违章指挥与重大隐患适用同一档回应义务。 -/
theorem same_duty_for_first_two :
    employerDuty .illegalCommand = employerDuty .majorHazard := rfl

/-! ## 四、第四十三条：经费来源穷尽与使用限制 -/

/-- 第四十三条第一款列举的五项经费来源。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive FundingSource where
  /-- 第（一）项：会员缴纳的会费。 -/
  | memberDues
  /-- 第（二）项：用人单位按全部职工工资总额百分之二拨缴的经费。 -/
  | employerTwoPercent
  /-- 第（三）项：工会所属企业、事业单位上缴的收入。 -/
  | subordinateEntityIncome
  /-- 第（四）项：人民政府的补助。 -/
  | governmentSubsidy
  /-- 第（五）项：其他收入。 -/
  | otherIncome
  deriving DecidableEq, Repr

/-- 五项来源构成穷尽列举：不存在第六类来源。 -/
theorem funding_sources_exhaustive (s : FundingSource) :
    s = .memberDues ∨ s = .employerTwoPercent ∨ s = .subordinateEntityIncome ∨
      s = .governmentSubsidy ∨ s = .otherIncome := by
  cases s <;> simp

/-- 第四十三条第二款：第二项的拨缴经费在税前列支。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def preTaxDeductible : FundingSource → Bool
  | .memberDues => false
  | .employerTwoPercent => true
  | .subordinateEntityIncome => false
  | .governmentSubsidy => false
  | .otherIncome => false

/-- 税前列支只适用于用人单位按百分之二拨缴的经费。 -/
theorem pre_tax_only_for_employer_contribution :
    preTaxDeductible .employerTwoPercent = true ∧
      preTaxDeductible .memberDues = false := by
  decide

/-! ## 五、第四十五条：经费管理的四要件 -/

/-- 第四十五条要求的四项制度要件。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FundGovernance where
  /-- 是否按经费独立原则管理。 -/
  independent : Bool
  /-- 是否建立预算制度。 -/
  budget : Bool
  /-- 是否建立决算制度。 -/
  finalAccounts : Bool
  /-- 是否建立经费审查监督制度并设经费审查委员会。 -/
  auditCommittee : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def fundGovernanceLawful (g : FundGovernance) : Prop :=
  g.independent = true ∧ g.budget = true ∧ g.finalAccounts = true ∧ g.auditCommittee = true

/-- 四要件齐备才符合第四十五条。 -/
theorem full_governance_lawful :
    fundGovernanceLawful ⟨true, true, true, true⟩ := by
  simp [fundGovernanceLawful]

/-- 缺任一要件即不符合。 -/
theorem missing_any_requirement_unlawful (g : FundGovernance)
    (h : g.independent = false ∨ g.budget = false ∨ g.finalAccounts = false ∨
      g.auditCommittee = false) :
    ¬ fundGovernanceLawful g := by
  rcases g with ⟨i, b, f, a⟩
  simp only [fundGovernanceLawful] at h ⊢
  rcases h with h | h | h | h <;> simp [h]

/-! ## 六、第四十七条：三项禁止 -/

/-- 第四十七条禁止的三类行为。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PropertyInterference where
  /-- 侵占。 -/
  | misappropriation
  /-- 挪用。 -/
  | diversion
  /-- 任意调拨。 -/
  | arbitraryReallocation
  deriving DecidableEq, Repr

/-- 三类禁止行为构成穷尽列举，并覆盖"财产、经费、国家拨给使用的不动产"三种标的。 -/
theorem interference_types_exhaustive (p : PropertyInterference) :
    p = .misappropriation ∨ p = .diversion ∨ p = .arbitraryReallocation := by
  cases p <;> simp

/-- 经费处分的事实组合：用途是否符合第四十三条第三款，以及是否发生了第四十七条
    列举的处分行为（`none` 表示三类都没有发生）。

    分开两个字段，是因为两条规范各自独立：第四十三条第三款限定用途，第四十七条
    禁止特定处分方式，任何一款的满足都不能替代另一款。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FundDisposition where
  /-- 用途是否符合第四十三条第三款"主要用于为职工服务和工会活动"。 -/
  purposeLawful : Bool
  /-- 实际发生的处分行为，`none` 表示未发生第四十七条列举的任何一类。 -/
  interference : Option PropertyInterference
  deriving DecidableEq, Repr

/-- 处分合法需两个要件同时成立：用途合规，且不落入第四十七条的禁止。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def dispositionLawful (d : FundDisposition) : Prop :=
  d.purposeLawful = true ∧ d.interference = none

/-- 用途正当不能使被禁止的处分合法：第四十三条第三款的合规性不豁免第四十七条。 -/
theorem lawful_purpose_does_not_excuse_interference (p : PropertyInterference) :
    ¬ dispositionLawful ⟨true, some p⟩ := by
  intro h
  exact Option.some_ne_none p h.2

/-- 用途不合规时，即使没有第四十七条列举的处分行为，处分仍不合法。 -/
theorem unlawful_purpose_still_fails : ¬ dispositionLawful ⟨false, none⟩ := by
  intro h
  exact Bool.false_ne_true h.1

/-- 两个要件都满足时处分合法。 -/
theorem clean_disposition_is_lawful : dispositionLawful ⟨true, none⟩ := ⟨rfl, rfl⟩

/-- 任何合法处分都不含第四十七条列举的处分行为——这是全称结论，不是单点算例。 -/
theorem lawful_disposition_has_no_interference (d : FundDisposition) :
    dispositionLawful d → d.interference = none := fun h => h.2

/-- 三类处分行为中的任意一类都单独足以使处分不合法，与用途是否合规无关。 -/
theorem any_interference_defeats_lawfulness (p : PropertyInterference) (purpose : Bool) :
    ¬ dispositionLawful ⟨purpose, some p⟩ := by
  intro h
  exact Option.some_ne_none p h.2

end CnLaw.Semantics.TradeUnionSupervisionFinance
