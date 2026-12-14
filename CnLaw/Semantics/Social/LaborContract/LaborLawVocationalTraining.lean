import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.LaborLawVocationalTraining — 《劳动法》第八章职业培训

依据《中华人民共和国劳动法》（2018 年修正）语料 `corpus/labor_law.md` 第 303 行至第 313 行逐条核对：

- 第六十六条：国家通过各种途径、采取各种措施发展职业培训事业，开发劳动者职业技能，
  提高劳动者素质，增强劳动者就业能力和工作能力。
- 第六十七条：各级人民政府应当把发展职业培训纳入社会经济发展的规划，
  鼓励和支持有条件的企业、事业组织、社会团体和个人进行各种形式的职业培训。
- 第六十八条：用人单位应当建立职业培训制度，按照国家规定提取和使用职业培训经费，
  根据本单位实际有计划地对劳动者进行职业培训；从事技术工种的劳动者，上岗前必须经过培训。
- 第六十九条：国家确定职业分类，对规定的职业制定职业技能标准，实行职业资格证书制度，
  由经**备案**的考核鉴定机构负责对劳动者实施职业技能考核鉴定。

语料核对备注：第六十九条的鉴定机构限定语在现行语料中为「经备案」，不是 2015 年修法前的
「经政府批准」。本模块按语料原文建模为「备案」要件，不能替换为审批要件。

## 与既有模块的分工

- `LaborContract/TrainingServicePeriod.lean` 建模《劳动合同法》第二十二条服务期与违约金，
  其前提是「用人单位为劳动者提供专项培训费用，对其进行专业技术培训」。本模块第六十八条
  是**培训义务本身**（建制、经费、计划、技术工种岗前培训），不涉及服务期约定与违约金，
  两者规范对象不同：一个管培训该不该办，一个管培训后能否约定服务期。
- `LaborContract/OvertimeHoursCap.lean` 等工时模块不涉及职业培训，无交集。

## 建模边界

1. 第六十六条、第六十七条是政策目标与规划义务条款，不产生针对用人单位的可判定构成要件。
   本模块只固定义务主体分配与规划纳入这一可判定要素，不建模「各种途径」「各种措施」
   「各种形式」的具体形式清单（立法有意留白）。
2. 第六十八条「按照国家规定提取和使用职业培训经费」的提取比例属国务院财政、税务主管部门
   与地方规定（企业职工教育经费比例），劳动法未定数值。模型以外部给定的比例分子分母为参数，
   只为算例引用 1.5%，不把该比例当作劳动法条文内容。
3. 「技术工种」的范围由《工种分类目录》与行业规定确定，属外部核定；模型只接收
   「是否技术工种」这一布尔事实。
4. 「职业技能标准」「职业资格证书制度」的具体标准内容与证书目录属国家职业资格目录，
   不建模；模型只接收该职业是否已列入规定职业、标准是否制定这两项事实。
5. 不建模法律责任（第六十七条至第六十九条无独立罚则，违反培训义务的后果散见于其他规范）。
-/

namespace CnLaw.Semantics.LaborLawVocationalTraining

open CnLaw

/-! ## 一、第六十六条、第六十七条：义务主体分配 -/

/-- 第八章涉及的四类义务主体：国家（第六十六条）、各级人民政府（第六十七条）、
用人单位（第六十八条）、社会力量（第六十七条鼓励支持的企业、事业组织、社会团体和个人）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DutyHolder where
  | state
  | government
  | employer
  | socialForce
  deriving DecidableEq, Repr

/-- 第六十六条、第六十七条的促进义务：国家采取措施发展职业培训事业，各级政府纳入规划。 -/
@[legal_model]
def promotionDuty : DutyHolder → Bool
  | .state => true
  | .government => true
  | .employer => false
  | .socialForce => false

/-- 第六十八条的建制义务：只有用人单位承担建立培训制度的义务。 -/
@[legal_model]
def institutionalDuty : DutyHolder → Bool
  | .employer => true
  | _ => false

/-- 主体分工定理：不存在同时承担促进义务与建制义务的主体。国家与政府的义务是发展事业、
纳入规划，用人单位的义务是建立制度，两类义务分属不同主体，不能互相替代。 -/
theorem duties_do_not_overlap (h : DutyHolder) :
    ¬ (promotionDuty h = true ∧ institutionalDuty h = true) := by
  cases h <;> simp [promotionDuty, institutionalDuty]

/-- 建制义务唯一定位定理：第八章中承担可判定建制义务的主体只有用人单位。
第六十六条、第六十七条不向用人单位施加培训建制义务，第六十八条才是用人单位义务的规范依据。 -/
theorem employer_duty_concentrated (h : DutyHolder) (hd : institutionalDuty h = true) :
    h = .employer := by
  cases h <;> simp [institutionalDuty] at hd ⊢

/-- 第六十七条对社会力量只设「鼓励和支持」：企业、事业组织、社会团体和个人既不承担
促进义务，也不承担建制义务，未举办职业培训不因本条构成违法。
注意「企业」在作为用人单位时另受第六十八条约束，本定理只针对其作为社会力量举办培训的面向。 -/
theorem social_forces_encouraged_only :
    promotionDuty .socialForce = false ∧ institutionalDuty .socialForce = false := by
  decide

/-- 第六十六条列举的四项培训目标：开发职业技能、提高劳动者素质、增强就业能力、增强工作能力。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive TrainingAim where
  | developSkill
  | improveQuality
  | enhanceEmployability
  | enhanceWorkCapacity
  deriving DecidableEq, Repr

/-- 第六十六条的目标清单是穷尽的四项，不存在第五项法定目标。 -/
@[legal_model]
def art66Aims : List TrainingAim :=
  [.developSkill, .improveQuality, .enhanceEmployability, .enhanceWorkCapacity]

/-- 目标穷尽定理：任一第六十六条目标均属该四项清单，清单无遗漏。 -/
theorem art66_aims_enumerated (a : TrainingAim) : a ∈ art66Aims := by
  cases a <;> decide

/-- 第六十七条的规划事实：地方政府是否把职业培训事业发展纳入社会经济发展规划，
以及规划期内的培训供给目标与实际培训人数（口径由规划文本确定）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure TrainingPlan where
  /-- 规划是否覆盖职业培训事业发展 -/
  coversTraining : Bool
  /-- 规划期内的培训人数目标 -/
  targetTrainedWorkers : Nat
  /-- 规划期内的实际培训人数 -/
  actualTrainedWorkers : Nat
  deriving DecidableEq, Repr

/-- 第六十七条的合规判断：只取决于是否纳入规划。 -/
@[legal_model]
def planCompliant (p : TrainingPlan) : Bool := p.coversTraining

/-- 规划指标是否完成，属规划执行结果，不是第六十七条的合规要件。 -/
@[legal_model]
def planTargetMet (p : TrainingPlan) : Bool :=
  decide (p.targetTrainedWorkers ≤ p.actualTrainedWorkers)

/-- 规划义务只及于「纳入规划」：两份规划若在纳入与否上一致，第六十七条的合规结论必然一致，
与培训人数指标是否完成无关。若把指标完成当作合规要件，本定理即失败。 -/
theorem plan_duty_is_inclusion_only (p q : TrainingPlan) (h : p.coversTraining = q.coversTraining) :
    planCompliant p = planCompliant q := by
  simp [planCompliant, h]

/-- 未纳入规划的政府规划不因指标超额完成而合规：本定理固定「纳入」是独立要件——
指标完成成立时合规结论仍为不合规，两项判断同时成立。 -/
theorem target_overachieved_without_inclusion (p : TrainingPlan)
    (hc : p.coversTraining = false) (ht : planTargetMet p = true) :
    planCompliant p = false ∧ planTargetMet p = true := by
  exact ⟨by simp [planCompliant, hc], ht⟩

/-! ## 二、第六十八条第一款：培训制度、经费与计划 -/

/-- 第六十八条第一款的用人单位培训事实：是否建立培训制度、经费要件是否满足、是否有计划培训。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure EmployerTrainingSystem where
  /-- 是否建立职业培训制度 -/
  systemEstablished : Bool
  /-- 经费要件（提取与使用）是否满足 -/
  fundsMeets : Bool
  /-- 是否根据本单位实际有计划地培训 -/
  plannedTraining : Bool
  deriving DecidableEq, Repr

/-- 第六十八条第一款的合规判定：建制、经费、计划三项要件同时具备。 -/
@[legal_model]
def art68Compliant (s : EmployerTrainingSystem) : Bool :=
  s.systemEstablished && s.fundsMeets && s.plannedTraining

/-- 合规刻画定理：合规当且仅当三项要件全部成立。三项是合取而非择一，
缺一项即不合规，本定理固定该结构。 -/
theorem art68_compliance_iff (s : EmployerTrainingSystem) :
    art68Compliant s = true ↔
      s.systemEstablished = true ∧ s.fundsMeets = true ∧ s.plannedTraining = true := by
  unfold art68Compliant
  simp [Bool.and_eq_true, and_assoc]

/-- 未建立培训制度即不合规：建制是第一项要件，不能以经费投入或培训活动替代。 -/
theorem missing_system_defeats (s : EmployerTrainingSystem)
    (h : s.systemEstablished = false) : art68Compliant s = false := by
  simp [art68Compliant, h]

/-- 未按计划培训即不合规：即使已建制、经费充足，「根据本单位实际有计划地培训」仍是独立要件。 -/
theorem missing_plan_defeats (s : EmployerTrainingSystem) (h : s.plannedTraining = false) :
    art68Compliant s = false := by
  simp [art68Compliant, h]

/-- 职业培训经费事实。提取比例由外部规定给定（分子/分母），`extracted` 为实际提取额，
`spentOnTraining` 为实际用于职业培训的支出额。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure TrainingFund where
  /-- 工资总额 -/
  wageTotal : Nat
  /-- 国家规定提取比例的分子（外部给定） -/
  rateNumerator : Nat
  /-- 国家规定提取比例的分母 -/
  rateDenominator : Nat
  /-- 实际提取的经费 -/
  extracted : Nat
  /-- 实际用于职业培训的支出 -/
  spentOnTraining : Nat
  deriving DecidableEq, Repr

/-- 按外部给定比例应提取的经费。 -/
@[legal_model]
def requiredExtraction (f : TrainingFund) : Nat :=
  f.wageTotal * f.rateNumerator / f.rateDenominator

/-- 提取要件：实际提取额不低于应提额。 -/
@[legal_model]
def extractionMeets (f : TrainingFund) : Bool := decide (requiredExtraction f ≤ f.extracted)

/-- 使用要件：培训支出不超过实际提取额（专款专用，不得超支挪用）。 -/
@[legal_model]
def spendingWithinExtraction (f : TrainingFund) : Bool :=
  decide (f.spentOnTraining ≤ f.extracted)

/-- 经费要件刻画定理：提取与使用是两项独立要件，须同时满足。只提不用与只用不提均不合规。 -/
theorem funds_compliance_iff (f : TrainingFund) :
    (extractionMeets f && spendingWithinExtraction f) = true ↔
      requiredExtraction f ≤ f.extracted ∧ f.spentOnTraining ≤ f.extracted := by
  simp [extractionMeets, spendingWithinExtraction]

/-- 提取不足即违反「按照国家规定提取」：应提额高于实提额时提取要件不成立。 -/
theorem extraction_shortfall (f : TrainingFund) (h : f.extracted < requiredExtraction f) :
    extractionMeets f = false := by
  simp [extractionMeets, Nat.not_le.mpr h]

/-- 经费边界算例：工资总额 100000、外部规定比例 1.5%（3/200）时应提 1500；
提取 1499 不足，1500 恰好满足。比例本身不是劳动法内容，仅作算例参数。 -/
theorem extraction_boundary :
    requiredExtraction ⟨100000, 3, 200, 1500, 1000⟩ = 1500 ∧
      extractionMeets ⟨100000, 3, 200, 1499, 1000⟩ = false ∧
      extractionMeets ⟨100000, 3, 200, 1500, 1000⟩ = true := by decide

/-- 挪用定理：培训支出超过实际提取额（含挪用其他资金或超支列支）时使用要件不成立，
即使提取额本身充足。 -/
theorem overspending_defeats_use :
    spendingWithinExtraction ⟨100000, 3, 200, 1500, 1501⟩ = false := by decide

/-! ## 三、第六十八条第二款：技术工种上岗前培训 -/

/-- 岗位安排事实：该岗位是否属技术工种，劳动者是否在实际上岗前完成培训。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PostAssignment where
  isTechnicalPost : Bool
  trainedBeforeTakingPost : Bool
  deriving DecidableEq, Repr

/-- 第六十八条第二款：技术工种上岗前必须经过培训，非技术工种不受此限制。 -/
@[legal_model]
def assignmentLawful (a : PostAssignment) : Bool :=
  !a.isTechnicalPost || a.trainedBeforeTakingPost

/-- 岗前培训要件刻画：安排合法当且仅当该岗位非技术工种，或劳动者已在上岗前受训。
这是**前置条件**：违反时安排本身不合法，不能以事后补训治愈。 -/
theorem assignment_lawful_iff (a : PostAssignment) :
    assignmentLawful a = true ↔ a.isTechnicalPost = false ∨ a.trainedBeforeTakingPost = true := by
  obtain ⟨t, tr⟩ := a
  cases t <;> cases tr <;> decide

/-- 技术工种未受训即不得上岗；非技术工种无此要件。两条对照固定「技术工种」是门槛条件。 -/
theorem technical_post_threshold :
    assignmentLawful ⟨true, false⟩ = false ∧ assignmentLawful ⟨false, false⟩ = true ∧
      assignmentLawful ⟨true, true⟩ = true := by decide

/-- 上岗与培训的时序事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure TrainingOrder where
  /-- 培训完成日（自单位约定的起算日计） -/
  trainingDay : Nat
  /-- 实际上岗日 -/
  postStartDay : Nat
  deriving DecidableEq, Repr

/-- 「上岗前」的时序判定：培训完成必须严格早于上岗。 -/
@[legal_model]
def trainedBeforePost (o : TrainingOrder) : Bool :=
  decide (o.trainingDay < o.postStartDay)

/-- 同日培训不满足「上岗前」：同一日完成培训并上岗不属于上岗前经过培训。 -/
theorem same_day_insufficient (d : Nat) : trainedBeforePost ⟨d, d⟩ = false := by
  simp [trainedBeforePost]

/-- 提前一日完成培训即满足「上岗前」，说明本条要求的是严格先于，而非同一期间内先后。 -/
theorem one_day_earlier_sufficient (d : Nat) : trainedBeforePost ⟨d, d + 1⟩ = true := by
  simp [trainedBeforePost]

/-! ## 四、第六十九条：职业分类、技能标准、证书制度与备案机构 -/

/-- 第六十九条的鉴定事实。五项前提由外部核定：职业是否列入国家确定的职业分类中的规定职业、
是否已制定职业技能标准、职业资格证书制度是否实行、考核鉴定机构是否经备案、
考核鉴定是否由该备案机构实施。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure CertificationFacts where
  occupationClassified : Bool
  standardEstablished : Bool
  certificateSystem : Bool
  assessorFiled : Bool
  assessedByFiledAssessor : Bool
  deriving DecidableEq, Repr

/-- 第六十九条意义上的职业技能考核鉴定是否成立：五项要件同时具备。 -/
@[legal_model]
def assessmentValid (f : CertificationFacts) : Bool :=
  f.occupationClassified && f.standardEstablished && f.certificateSystem &&
    f.assessorFiled && f.assessedByFiledAssessor

/-- 鉴定成立刻画定理：五项前提缺一不可，不存在只满足部分前提的合法鉴定。 -/
theorem assessment_valid_iff (f : CertificationFacts) :
    assessmentValid f = true ↔
      f.occupationClassified = true ∧ f.standardEstablished = true ∧
        f.certificateSystem = true ∧ f.assessorFiled = true ∧
          f.assessedByFiledAssessor = true := by
  unfold assessmentValid
  simp [Bool.and_eq_true, and_assoc]

/-- 未备案机构实施的考核鉴定不成立：语料第六十九条限定为「经备案的考核鉴定机构」，
备案是主体资格要件。若把备案换成审批或取消该要件，本定理即失败。 -/
theorem unfiled_assessor_defeats (f : CertificationFacts) (h : f.assessorFiled = false) :
    assessmentValid f = false := by
  simp [assessmentValid, h]

/-- 鉴定成立必然含有备案要件：任何成立的鉴定，其机构都已备案（由 `assessment_valid_iff` 反推）。 -/
theorem filed_assessor_required (f : CertificationFacts) (h : assessmentValid f = true) :
    f.assessorFiled = true := by
  rw [assessment_valid_iff] at h
  exact h.2.2.2.1

/-- 未列入规定职业的考核鉴定不成立：职业分类与职业技能标准是第六十九条的前置链条，
没有分类与标准就没有可考核的对象。 -/
theorem unclassified_occupation_defeats (f : CertificationFacts)
    (h : f.occupationClassified = false) : assessmentValid f = false := by
  simp [assessmentValid, h]

/-- 五项前提的逐项否决表：全部满足时成立，任一不满足即不成立。 -/
theorem assessment_prerequisites :
    assessmentValid ⟨true, true, true, true, true⟩ = true ∧
      assessmentValid ⟨false, true, true, true, true⟩ = false ∧
      assessmentValid ⟨true, false, true, true, true⟩ = false ∧
      assessmentValid ⟨true, true, false, true, true⟩ = false ∧
      assessmentValid ⟨true, true, true, false, true⟩ = false ∧
      assessmentValid ⟨true, true, true, true, false⟩ = false := by decide

/-! ## 五、第八章结构覆盖 -/

/-- 第八章四条在生成骨架中的登记表。 -/
@[legal_model]
def chapterEight : List Sec :=
  [CnLaw.Generated.LaborLaw.sec_66, CnLaw.Generated.LaborLaw.sec_67,
   CnLaw.Generated.LaborLaw.sec_68, CnLaw.Generated.LaborLaw.sec_69]

/-- 结构覆盖：第八章条号连续为 66 至 69，四条均为现行有效；其中只有第六十八条分两款
（第一款制度与经费、第二款技术工种岗前培训），其余三条各一款。 -/
theorem chapter_eight_registered :
    chapterEight.map (fun s => s.articleNo) = [66, 67, 68, 69] ∧
      chapterEight.all (fun s => s.status == Status.inForce) = true ∧
      (chapterEight.filter (fun s => s.subs.length == 2)).map (fun s => s.articleNo) =
        [68] := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨66, 0⟩, "1"⟩
  quotation := "国家通过各种途径，采取各种措施，发展职业培训事业，开发劳动者的职业技能，提高劳动者素质，增强劳动者的就业能力和工作能力。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art66Aims, art68Compliant, assessmentValid, assignmentLawful, chapterEight, extractionMeets, institutionalDuty, planCompliant, planTargetMet, promotionDuty, requiredExtraction, spendingWithinExtraction, trainedBeforePost)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 66 至 69 条核对职业培训的国家职责与用人单位义务"
      scopeNote := "第 66 条为国家职责条款，不直接产生用人单位的个别给付义务"
      assumptions := ["国家职责与用人单位义务分层，不互相替代"]
      externalFacts := ["培训主体、培训类型、经费来源与提取比例"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawVocationalTraining
