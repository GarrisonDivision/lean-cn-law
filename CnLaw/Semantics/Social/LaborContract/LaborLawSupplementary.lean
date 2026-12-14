import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 劳动法第十三章「附则」：实施步骤的授权与施行日

《中华人民共和国劳动法》（1994-07-05 通过，2018-12-29 修正）第一百零六条、第一百零七条。
语料：`corpus/labor_law.md` 第 445 至 447 行（章标题在第 443 行）。骨架：`sec_106`、`sec_107`。

两条各建模一层：

1. 第一百零六条把「劳动合同制度的实施步骤」的规定权授予省、自治区、直辖市人民政府，
   并要求报国务院备案。本模块把授权拆成三项要件——**主体**（省级政府）、**事项**
   （劳动合同制度的实施步骤）、**程序**（报国务院备案）——并显性证明：地方政府中
   只有省级三类主体有权（`other_local_never_valid`），授权不含变通本法的权限
   （`no_variation_power`），备案对象只能是国务院（`filing_to_state_council_only`）；
2. 第一百零七条把施行日定在 1995 年 1 月 1 日，本模块用「距施行日的天数」表示时间轴，
   证明施行日当日适用（`governed_on_effective_day`）、施行前不适用
   （`no_retroactivity`）、适用范围随日期单调扩展（`governed_monotone`）。

建模边界：

- 「本地区实际情况」属外部事实，本模块不判断某省的规定是否符合本地实际；
- 「实施步骤」的具体内容（推行节奏、合同文本、过渡安排）不在本条文字面范围内，
  本模块只核对主体、事项与备案三项要件；
- 备案是否为生效要件，条文只说「报国务院备案」，未设批准程序。本模块只把备案作为
  第一百零六条的程序要件，**不**断定未备案的规范效力如何；该效力问题属外部规范解释，
  在 `effect_does_not_follow_from_filing` 的注释中标出；
- 刑事、行政责任不在本章；第一百零六条与《劳动合同法》的授权关系属跨法问题，本模块
  只建劳动法一侧；
- 骨架 `statute.effectiveDate` 记为 `2018-12-29`（修正本施行日），与第一百零七条原文的
  `1995-01-01`（原本施行日）分属两个层次，见 `skeleton_effective_date_is_amendment`。
-/

namespace CnLaw.Semantics.LaborLawSupplementary

open CnLaw.Generated.LaborLaw

/-! ## 一、第一百零六条：实施步骤的授权范围 -/

/-- 第一百零六条的制定主体。省、自治区、直辖市人民政府有权，其他地方政府无权。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Prescriber where
  /-- 省人民政府。 -/
  | province
  /-- 自治区人民政府。 -/
  | autonomousRegion
  /-- 直辖市人民政府。 -/
  | municipality
  /-- 设区的市、县、乡级人民政府等（条文未授权）。 -/
  | otherLocal
  deriving DecidableEq, Repr

/-- 主体是否在第一百零六条的授权范围内。 -/
@[legal_model]
def authorized : Prescriber → Bool
  | .province => true
  | .autonomousRegion => true
  | .municipality => true
  | .otherLocal => false

/-- 第一百零六条允许规定的事项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Matter where
  /-- 劳动合同制度的实施步骤。 -/
  | implementationSteps
  /-- 其他事项。 -/
  | otherMatter
  deriving DecidableEq, Repr

/-- 备案对象。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive FilingTarget where
  /-- 国务院。 -/
  | stateCouncil
  /-- 其他机关。 -/
  | otherBody
  deriving DecidableEq, Repr

/-- 一份拟定的实施步骤及其三项事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Instrument where
  prescriber : Prescriber
  matter : Matter
  /-- 是否变更本法的规定（第一百零六条未授予变通权）。 -/
  variesFromLaw : Bool
  /-- 备案情况；`none` 表示尚未报送。 -/
  filing : Option FilingTarget
  deriving DecidableEq, Repr

/-- 第一百零六条的合规判定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Validity where
  /-- 三项要件均满足。 -/
  | valid
  /-- 制定主体不在授权范围内。 -/
  | notAuthorized
  /-- 超出授权事项，或变更本法规定。 -/
  | beyondDelegation
  /-- 尚未报国务院备案。 -/
  | unfiled
  /-- 报送给国务院以外的机关。 -/
  | misdirected
  deriving DecidableEq, Repr

/-- 依次核对主体、事项与程序三项要件。 -/
@[legal_model]
def check (i : Instrument) : Validity :=
  if !authorized i.prescriber then .notAuthorized
  else if i.variesFromLaw then .beyondDelegation
  else if i.matter ≠ .implementationSteps then .beyondDelegation
  else
    match i.filing with
    | none => .unfiled
    | some .stateCouncil => .valid
    | some .otherBody => .misdirected

/-- 合规的完整条件：省级政府制定、不变更本法、限于实施步骤、报国务院备案。 -/
theorem valid_iff (i : Instrument) :
    check i = .valid ↔
      authorized i.prescriber = true ∧ i.variesFromLaw = false ∧
        i.matter = .implementationSteps ∧ i.filing = some .stateCouncil := by
  obtain ⟨p, m, v, f⟩ := i
  rcases f with _ | (_ | _) <;> cases p <;> cases m <;> cases v <;>
    simp [check, authorized]

/-- 主体无权的判定：先于事项与程序核对。 -/
theorem unauthorized_iff (i : Instrument) :
    check i = .notAuthorized ↔ authorized i.prescriber = false := by
  obtain ⟨p, m, v, f⟩ := i
  rcases f with _ | (_ | _) <;> cases p <;> cases m <;> cases v <;>
    simp [check, authorized]

/-- 越权的判定：主体有权，但变更本法规定或超出实施步骤事项。 -/
theorem beyond_delegation_iff (i : Instrument) :
    check i = .beyondDelegation ↔
      authorized i.prescriber = true ∧
        (i.variesFromLaw = true ∨ i.matter ≠ .implementationSteps) := by
  obtain ⟨p, m, v, f⟩ := i
  rcases f with _ | (_ | _) <;> cases p <;> cases m <;> cases v <;>
    simp [check, authorized]

/-- 未备案的判定：主体与事项均合规，但尚未报送。 -/
theorem unfiled_iff (i : Instrument) :
    check i = .unfiled ↔
      authorized i.prescriber = true ∧ i.variesFromLaw = false ∧
        i.matter = .implementationSteps ∧ i.filing = none := by
  obtain ⟨p, m, v, f⟩ := i
  rcases f with _ | (_ | _) <;> cases p <;> cases m <;> cases v <;>
    simp [check, authorized]

/-- 报送对象错误的判定：主体、事项与报送动作均合规，但报送对象不是国务院。 -/
theorem misdirected_iff (i : Instrument) :
    check i = .misdirected ↔
      authorized i.prescriber = true ∧ i.variesFromLaw = false ∧
        i.matter = .implementationSteps ∧ i.filing = some .otherBody := by
  obtain ⟨p, m, v, f⟩ := i
  rcases f with _ | (_ | _) <;> cases p <;> cases m <;> cases v <;>
    simp [check, authorized]

/-- 设区的市、县、乡级人民政府无权规定实施步骤，其他要件一律不能补正。 -/
theorem other_local_never_valid (i : Instrument) (h : i.prescriber = .otherLocal) :
    check i = .notAuthorized := by
  unfold check
  simp [authorized, h]

/-- 授权不含变通本法的权限：合规的实施步骤不得变更本法的规定。 -/
theorem no_variation_power (i : Instrument) (h : check i = .valid) :
    i.variesFromLaw = false :=
  ((valid_iff i).mp h).2.1

/-- 备案对象只能是国务院。 -/
theorem filing_to_state_council_only (i : Instrument) (h : check i = .valid) :
    i.filing = some .stateCouncil :=
  ((valid_iff i).mp h).2.2.2

/-- 备案只解决第一百零六条的程序要件。未备案的规范是否有效，条文未规定，
故不由本判定给出：`check` 的取值只表示是否满足本条三项要件，不表示规范效力。 -/
theorem effect_does_not_follow_from_filing (i : Instrument) (h : check i = .unfiled) :
    authorized i.prescriber = true ∧ i.matter = .implementationSteps :=
  ⟨((unfiled_iff i).mp h).1, ((unfiled_iff i).mp h).2.2.1⟩

/-! ## 二、第一百零七条：施行日与时间适用范围 -/

/-- 第一百零七条的施行日，1995 年 1 月 1 日。以「距施行日的天数」表示，当日为 0。 -/
@[legal_model]
def art107EffectiveOffset : Int := 0

/-- 本法的通过日，1994 年 7 月 5 日，距施行日 180 日。 -/
@[legal_model]
def art107AdoptionOffset : Int := -180

/-- 第一百零七条原文的施行日。 -/
@[legal_model]
def art107Date : String := "1995-01-01"

/-- 某日是否在本法的时间适用范围内。 -/
@[legal_model]
def governed (offset : Int) : Bool := decide (0 ≤ offset)

/-- 时间适用范围的完整刻画：施行日当日及之后适用。 -/
theorem governed_iff (offset : Int) : governed offset = true ↔ 0 ≤ offset := by
  unfold governed
  simp

/-- 施行日当日适用。 -/
theorem governed_on_effective_day : governed art107EffectiveOffset = true := by
  unfold governed art107EffectiveOffset
  decide

/-- 施行前的日期不适用本法：本法不溯及施行前的行为。 -/
theorem no_retroactivity (offset : Int) (h : offset < 0) : governed offset = false := by
  have hle : ¬ (0 ≤ offset) := by omega
  unfold governed
  simp [hle]

/-- 适用范围随日期单调扩展：某日适用，则其后各日都适用。 -/
theorem governed_monotone (a b : Int) (h : a ≤ b) (ha : governed a = true) :
    governed b = true := by
  rw [governed_iff] at ha ⊢
  omega

/-- 通过日早于施行日：本法先公布、后施行。 -/
theorem adoption_precedes_effect : art107AdoptionOffset < art107EffectiveOffset := by
  unfold art107AdoptionOffset art107EffectiveOffset
  decide

/-- 骨架记录的 `effectiveDate`（2018-12-29，修正本施行日）与第一百零七条原文的
`1995-01-01`（原本施行日）分属两个层次，不可互相替代。 -/
theorem skeleton_effective_date_is_amendment :
    statute.effectiveDate = "2018-12-29" ∧ art107Date = "1995-01-01" ∧
      statute.effectiveDate ≠ art107Date := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## 三、与生成骨架的一致性核对 -/

/-- 附则两条在骨架中的条号与款数，确认建模范围与语料一致。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem scope_check :
    sec_106.articleNo = 106 ∧ sec_106.subs.length = 1 ∧
    sec_107.articleNo = 107 ∧ sec_107.subs.length = 1 ∧
    sec_106.status = CnLaw.Status.inForce := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨106, 0⟩, "1"⟩
  quotation := "省、自治区、直辖市人民政府根据本法和本地区的实际情况，规定劳动合同制度的实施步骤，报国务院备案。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art107AdoptionOffset, art107Date, art107EffectiveOffset, authorized, check, governed)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 106、107 条核对施行授权与生效日期"
      scopeNote := "第 106 条授权地方规定实施步骤，属程序性授权不产生实体权利义务"
      assumptions := ["日期按公历计算，授权链条自省级政府至国务院备案"]
      externalFacts := ["地方规定是否制定并报备案"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawSupplementary
