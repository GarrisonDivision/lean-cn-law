import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 劳动法第十二章「法律责任」的责任类型与违法行为对应

《中华人民共和国劳动法》（1994-07-05 通过，2018-12-29 修正）第八十九条至第一百零五条。
语料：`corpus/labor_law.md` 第 397 至 441 行。骨架：`sec_89` 至 `sec_105`。

本章做三件事：

1. 建立「违法行为 → 责任类型」的映射（`Violation`、`Liability`、`configOf`），把条文的
   责任配置分成三档：无需附加事实的必为责任（`mandatory`）、以损害／情节严重／逾期／
   构成犯罪／裁量为要件的条件责任（`conditional`）、以「或者」列举只能择一的责任
   （`alternative`）。责任种类用归纳类型表示，责任清单用 `List` 表示，罚款幅度不进入
   本模块；
2. 证明第 91 条四项情形与四项支付标的构成双射（`paymentObject_bijective`），并证明
   第（一）项与第（三）项在同一欠付事实上竞合时，两笔数额相加会重复计算，正确数额是
   两者的并集（`overlap_double_counts`）；
3. 把第 105 条建成**处罚竞合的优先规则**：其他法律、行政法规已规定处罚时一律转致外部
   规定（`external_priority`），本法有专门罚则且外部未设处罚时不发生转致
   （`residual_not_triggered`），两者皆无时并无处罚依据（第 105 条不创设处罚，
   `no_penalty_created`），且同一行为只得到一个处罚来源（`single_source`）。

建模边界（依条文原文字面，不扩张也不缩减）：

- 「情节严重」「重大事故」「重大伤亡事故」「造成损害」「造成经济损失」的认定属外部事实，
  本模块只把它们记作条件责任的成立要件，不设判定函数；
- 罚款额度由国务院规定（第 90、92、94、95、96、101 条均为「处以罚款」而无幅度），
  本模块只记录「有罚款」这一责任种类，不建模数值、不与《劳动保障监察条例》的幅度比较；
- 刑事责任的构成要件属刑法，本模块只记录「依法追究刑事责任」这一转致，不判断罪与非罪；
- 第 96 条的三档处罚、第 103 条的两种处理，其内部结构以择一约束（`SingleChoice`）表达，
  不表示可以并罚；
- 本章不含第 91 条欠付数额的举证、仲裁与诉讼程序；
- 第 92 条的「提请县级以上人民政府决定责令停产整顿」在 `Agency` 中不列政府本身，
  只记录提请机关（见 `shutdown_requires_petition`）。
-/

namespace CnLaw.Semantics.LaborLawLiability

open CnLaw.Generated.LaborLaw

/-! ## 一、违法行为与责任类型 -/

/-- 第 91 条列举的四项情形，对应第（一）至（四）项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ArrearsKind where
  /-- （一）克扣或者无故拖欠劳动者工资。 -/
  | withheldWages
  /-- （二）拒不支付劳动者延长工作时间工资报酬。 -/
  | overtimePay
  /-- （三）低于当地最低工资标准支付劳动者工资。 -/
  | minimumWageGap
  /-- （四）解除劳动合同后，未依照本法规定给予劳动者经济补偿。 -/
  | severance
  deriving DecidableEq, Repr

/-- 第十二章可归责的违法行为类型。条号写在构造子注释中。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Violation where
  /-- 第 89 条：劳动规章制度违反法律、法规规定。 -/
  | rules
  /-- 第 90 条：违反本法规定延长劳动者工作时间。 -/
  | overtime
  /-- 第 91 条：四项侵害劳动者合法权益情形之一。 -/
  | arrears (kind : ArrearsKind)
  /-- 第 92 条前段：劳动安全设施、劳动卫生条件不符合国家规定，或未提供必要防护用品与设施。 -/
  | safety
  /-- 第 92 条后段：对事故隐患不采取措施，致使发生重大事故。 -/
  | hiddenDanger
  /-- 第 93 条：强令劳动者违章冒险作业，发生重大伤亡事故，造成严重后果。 -/
  | forcedRisky
  /-- 第 94 条：非法招用未满十六周岁的未成年人。 -/
  | underage
  /-- 第 95 条：违反本法对女职工和未成年工的保护规定。 -/
  | womenMinor
  /-- 第 96 条第（一）项：以暴力、威胁或者非法限制人身自由的手段强迫劳动。 -/
  | forcedLabor
  /-- 第 96 条第（二）项：侮辱、体罚、殴打、非法搜查和拘禁劳动者。 -/
  | insult
  /-- 第 97 条：由于用人单位的原因订立无效合同。 -/
  | invalidContract
  /-- 第 98 条：违反本法规定的条件解除劳动合同，或者故意拖延不订立劳动合同。 -/
  | unlawfulTermination
  /-- 第 99 条：招用尚未解除劳动合同的劳动者。 -/
  | poaching
  /-- 第 100 条：无故不缴纳社会保险费。 -/
  | insurance
  /-- 第 101 条：无理阻挠行使监督检查权，打击报复举报人员。 -/
  | obstruction
  /-- 第 102 条：劳动者违反本法规定的条件解除劳动合同，或违反约定的保密事项。 -/
  | employeeBreach
  /-- 第 103 条：劳动行政部门或有关部门工作人员滥用职权、玩忽职守、徇私舞弊。 -/
  | official
  /-- 第 104 条：国家工作人员和社会保险基金经办机构工作人员挪用社会保险基金。 -/
  | embezzlement
  deriving DecidableEq, Repr

/-- 第十二章的责任类型。只用种类，不含数额与刑期。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Liability where
  /-- 警告（第 89、90、96 条）。 -/
  | warning
  /-- 责令改正（第 89、90、92、94、95、98 条；第 100 条为责令限期缴纳）。 -/
  | orderCorrection
  /-- 责令支付劳动者的工资报酬、经济补偿（第 91 条）。 -/
  | orderPayment
  /-- 责令支付赔偿金（第 91 条，条文为「可以」）。 -/
  | punitiveDamages
  /-- 罚款（第 90、92、94、95、96、101 条，幅度由国务院规定）。 -/
  | fine
  /-- 赔偿责任（第 89、95、97、98、102 条）。 -/
  | compensation
  /-- 连带赔偿责任（第 99 条）。 -/
  | jointCompensation
  /-- 提请县级以上人民政府决定责令停产整顿（第 92 条，情节严重）。 -/
  | shutdown
  /-- 由市场监督管理部门吊销营业执照（第 94 条，情节严重）。 -/
  | licenseRevocation
  /-- 十五日以下拘留（第 96 条，由公安机关决定）。 -/
  | detention
  /-- 加收滞纳金（第 100 条，逾期不缴）。 -/
  | lateFee
  /-- 行政处分（第 103 条，不构成犯罪时）。 -/
  | administrativeDiscipline
  /-- 依法追究刑事责任（第 92 条后段、93、96、101、103、104 条）。 -/
  | criminalLiability
  deriving DecidableEq, Repr

/-- 有权作出相应处理的机关。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Agency where
  /-- 劳动行政部门。 -/
  | laborAdministration
  /-- 有关部门（第 92、101 条与劳动行政部门并列）。 -/
  | relevantDepartment
  /-- 公安机关（第 96 条）。 -/
  | publicSecurity
  /-- 市场监督管理部门（第 94 条的吊销营业执照）。 -/
  | marketRegulator
  /-- 司法机关（追究刑事责任，以及民事赔偿的实现途径）。 -/
  | judiciary
  deriving DecidableEq, Repr

/-- 是否属于行政机关。用于核对罚款只能由行政机关科处。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def Agency.isAdministrative : Agency → Bool
  | .laborAdministration => true
  | .relevantDepartment => true
  | .publicSecurity => true
  | .marketRegulator => true
  | .judiciary => false

/-- 第 92、94 条的「情节严重」档。其余各条不因情节严重而改变责任种类。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Severity where
  /-- 一般情形。 -/
  | ordinary
  /-- 情节严重。 -/
  | serious
  deriving DecidableEq, Repr

/-- 责任清单的包含关系。 -/
@[legal_model]
def Included (a b : List Liability) : Prop := ∀ x, x ∈ a → x ∈ b

/-- 条文对某一违法行为配置的责任，按成立要件分三档。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Config where
  /-- 无需附加事实即应作出的责任。 -/
  mandatory : List Liability
  /-- 以造成损害、情节严重、逾期不缴、构成犯罪或条文明文的裁量为要件的责任。 -/
  conditional : List Liability
  /-- 同一案件只能择一的责任：第 96 条以「或者」列举三档处罚，
  第 103 条以是否构成犯罪分列刑事追究与行政处分。 -/
  alternative : List Liability
  deriving DecidableEq, Repr

/-- 责任配置表。第 91 条四项共用同一配置，差异只在支付标的（见 `paymentObject`）。
罚款的必为与裁量按条文字面分档：第 90、92 条为「可以处以罚款」，第 94、95、101 条为
「处以罚款」。 -/
@[legal_model]
def configOf : Violation → Config
  | .rules =>
    ⟨[Liability.warning, Liability.orderCorrection], [Liability.compensation], []⟩
  | .overtime => ⟨[Liability.warning, Liability.orderCorrection], [Liability.fine], []⟩
  | .arrears _ => ⟨[Liability.orderPayment], [Liability.punitiveDamages], []⟩
  | .safety => ⟨[Liability.orderCorrection], [Liability.fine], []⟩
  | .hiddenDanger => ⟨[], [Liability.criminalLiability], []⟩
  | .forcedRisky => ⟨[], [Liability.criminalLiability], []⟩
  | .underage => ⟨[Liability.orderCorrection, Liability.fine], [], []⟩
  | .womenMinor =>
    ⟨[Liability.orderCorrection, Liability.fine], [Liability.compensation], []⟩
  | .forcedLabor =>
    ⟨[], [Liability.criminalLiability],
      [Liability.detention, Liability.fine, Liability.warning]⟩
  | .insult =>
    ⟨[], [Liability.criminalLiability],
      [Liability.detention, Liability.fine, Liability.warning]⟩
  | .invalidContract => ⟨[], [Liability.compensation], []⟩
  | .unlawfulTermination =>
    ⟨[Liability.orderCorrection], [Liability.compensation], []⟩
  | .poaching => ⟨[], [Liability.jointCompensation], []⟩
  | .insurance => ⟨[Liability.orderCorrection], [Liability.lateFee], []⟩
  | .obstruction => ⟨[Liability.fine], [Liability.criminalLiability], []⟩
  | .employeeBreach => ⟨[], [Liability.compensation], []⟩
  | .official =>
    ⟨[], [], [Liability.criminalLiability, Liability.administrativeDiscipline]⟩
  | .embezzlement => ⟨[], [Liability.criminalLiability], []⟩

/-- 情节严重档新增的责任。第 92 条加停产整顿，第 94 条加吊销营业执照。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def escalation : Severity → Violation → List Liability
  | .ordinary, _ => []
  | .serious, .safety => [Liability.shutdown]
  | .serious, .underage => [Liability.licenseRevocation]
  | .serious, _ => []

/-- 条文为某一违法行为配置的全部责任种类。 -/
@[legal_model]
def liabilities (v : Violation) (s : Severity) : List Liability :=
  (configOf v).mandatory ++ (configOf v).conditional ++ (configOf v).alternative ++
    escalation s v

/-- 有权处理该违法行为的机关。 -/
@[legal_model]
def agencyOf : Violation → List Agency
  | .rules => [Agency.laborAdministration]
  | .overtime => [Agency.laborAdministration]
  | .arrears _ => [Agency.laborAdministration]
  | .safety => [Agency.laborAdministration, Agency.relevantDepartment]
  | .hiddenDanger => [Agency.judiciary]
  | .forcedRisky => [Agency.judiciary]
  | .underage => [Agency.laborAdministration, Agency.marketRegulator]
  | .womenMinor => [Agency.laborAdministration]
  | .forcedLabor => [Agency.publicSecurity, Agency.judiciary]
  | .insult => [Agency.publicSecurity, Agency.judiciary]
  | .invalidContract => [Agency.judiciary]
  | .unlawfulTermination => [Agency.laborAdministration]
  | .poaching => [Agency.judiciary]
  | .insurance => [Agency.laborAdministration]
  | .obstruction =>
    [Agency.laborAdministration, Agency.relevantDepartment, Agency.judiciary]
  | .employeeBreach => [Agency.judiciary]
  | .official => [Agency.judiciary]
  | .embezzlement => [Agency.judiciary]

/-- 处理机关中是否有行政机关。 -/
@[legal_model]
def hasAdministrativeAgency (v : Violation) : Bool :=
  (agencyOf v).any (fun a => a.isAdministrative)

/-! ## 二、第 91 条：四项情形与支付标的的一一对应 -/

/-- 第 91 条责令支付的标的。第（一）项与第（三）项的标的同为工资，
两者的数额关系见 `overlap_double_counts`。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PaymentObject where
  /-- 工资报酬（第（一）项）。 -/
  | wages
  /-- 延长工作时间的工资报酬（第（二）项）。 -/
  | overtimeWages
  /-- 最低工资差额（第（三）项）。 -/
  | minimumWageGap
  /-- 经济补偿（第（四）项）。 -/
  | severance
  deriving DecidableEq, Repr

/-- 四项情形各自对应的支付标的。 -/
@[legal_model]
def paymentObject : ArrearsKind → PaymentObject
  | .withheldWages => .wages
  | .overtimePay => .overtimeWages
  | .minimumWageGap => .minimumWageGap
  | .severance => .severance

/-- 四项情形与四项标的一一对应：不同情形不指向同一标的。 -/
theorem paymentObject_injective : Function.Injective paymentObject := by
  intro a b h
  cases a <;> cases b <;> simp [paymentObject] at h ⊢

/-- 四项标的没有遗漏：每个标的都有对应情形。 -/
theorem paymentObject_surjective : Function.Surjective paymentObject := by
  intro o
  cases o
  · exact ⟨.withheldWages, rfl⟩
  · exact ⟨.overtimePay, rfl⟩
  · exact ⟨.minimumWageGap, rfl⟩
  · exact ⟨.severance, rfl⟩

/-- 第 91 条四项情形与四项支付标的构成双射。 -/
theorem paymentObject_bijective :
    Function.Injective paymentObject ∧ Function.Surjective paymentObject :=
  ⟨paymentObject_injective, paymentObject_surjective⟩

/-- 不同情形对应不同标的，故不得以同一标的重复责令支付。 -/
theorem distinct_kinds_distinct_objects (a b : ArrearsKind) (h : a ≠ b) :
    paymentObject a ≠ paymentObject b :=
  fun hh => h (paymentObject_injective hh)

/-- 四项情形的责任配置相同：均为责令支付，并可责令支付赔偿金。 -/
theorem arrears_order_payment (k : ArrearsKind) (s : Severity) :
    Liability.orderPayment ∈ liabilities (.arrears k) s := by
  simp [liabilities, configOf, escalation]

/-- 赔偿金是附加项、不是替代项：责令支付属必为责任，赔偿金属条件责任，且责令支付
不出现在条件档。故不存在「只责令赔偿金而不责令支付」的责任配置。 -/
theorem order_payment_mandatory (k : ArrearsKind) :
    Liability.orderPayment ∈ (configOf (.arrears k)).mandatory ∧
      Liability.punitiveDamages ∈ (configOf (.arrears k)).conditional ∧
      Liability.orderPayment ∉ (configOf (.arrears k)).conditional := by
  simp [configOf]

/-! ## 三、第 91 条竞合情形的数额不重复计算 -/

/-- 同一工资支付关系下的三项事实。金额取同一单位。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Wages where
  /-- 约定工资（第（一）项的比较基准）。 -/
  agreed : Nat
  /-- 当地最低工资标准（第（三）项的比较基准）。 -/
  minimum : Nat
  /-- 实际已付。 -/
  paid : Nat
  deriving DecidableEq, Repr

/-- 依法应得数额：约定工资与最低工资标准的较高者。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def due (w : Wages) : Nat := max w.agreed w.minimum

/-- 应责令支付的数额（并集口径）。 -/
@[legal_model]
def orderedAmount (w : Wages) : Nat := due w - w.paid

/-- 第（一）项口径的克扣额。 -/
@[legal_model]
def withheldAmount (w : Wages) : Nat := w.agreed - w.paid

/-- 第（三）项口径的最低工资差额。 -/
@[legal_model]
def gapAmount (w : Wages) : Nat := w.minimum - w.paid

/-- 把第（一）项与第（三）项的数额直接相加。 -/
@[legal_model]
def naivelySummed (w : Wages) : Nat := withheldAmount w + gapAmount w

/-- 两项数额之和恒等于并集数额加重叠部分：直接相加多算的正是重叠的那一段。 -/
theorem overlap_identity (w : Wages) :
    naivelySummed w = orderedAmount w + (min w.agreed w.minimum - w.paid) := by
  unfold naivelySummed withheldAmount gapAmount orderedAmount due
  rcases Nat.le_total w.agreed w.minimum with hle | hle
  · rw [Nat.max_eq_right hle, Nat.min_eq_left hle]
    exact Nat.add_comm _ _
  · rw [Nat.max_eq_left hle, Nat.min_eq_right hle]

/-- 第（一）项与第（三）项在同一欠付事实上竞合时，直接相加会重复计算：并集数额严格小于
两项之和，差额恰为重叠部分。故第 91 条只能按并集口径责令支付一次。 -/
theorem overlap_double_counts (w : Wages) (h1 : w.paid < w.agreed) (h2 : w.paid < w.minimum) :
    orderedAmount w < naivelySummed w := by
  have hmin : w.paid < min w.agreed w.minimum := Nat.lt_min.mpr ⟨h1, h2⟩
  have hid := overlap_identity w
  have hpos : 0 < min w.agreed w.minimum - w.paid := Nat.sub_pos_of_lt hmin
  omega

/-- 只落入第（三）项（实付不低于约定工资但低于最低工资）时，第（一）项数额为零，
并集数额等于最低工资差额：不产生第二笔支付义务。 -/
theorem single_limb_no_second_obligation (w : Wages) (h1 : w.agreed ≤ w.paid)
    (h2 : w.paid < w.minimum) : withheldAmount w = 0 ∧ orderedAmount w = gapAmount w := by
  have hle : w.agreed ≤ w.minimum := Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)
  constructor
  · exact Nat.sub_eq_zero_of_le h1
  · unfold orderedAmount gapAmount due
    rw [Nat.max_eq_right hle]

/-! ## 四、第 105 条：兜底与竞合优先规则 -/

/-- 第十二章各条，含第 105 条。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Provision where
  | art89 | art90 | art91 | art92 | art93 | art94 | art95 | art96
  | art97 | art98 | art99 | art100 | art101 | art102 | art103 | art104 | art105
  deriving DecidableEq, Repr

/-- 第 105 条转致的对象：其他法律、行政法规。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ExternalRule where
  | otherLaw
  | adminRegulation
  deriving DecidableEq, Repr

/-- 处罚的规范来源。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PenaltySource where
  | thisLaw (p : Provision)
  | external (r : ExternalRule)
  deriving DecidableEq, Repr

/-- 一个已认定侵害劳动者合法权益的行为，其两项规范事实均由外部核定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Dispute where
  /-- 本法就同一行为已设的专门罚则；`none` 表示本法未设专门罚则。 -/
  special : Option Provision
  /-- 其他法律、行政法规已规定的处罚。 -/
  external : Option ExternalRule
  deriving DecidableEq, Repr

/-- 第 105 条的适用结果：外部已有处罚时转致外部规定，否则适用本法专门条款；
两者皆无时没有处罚依据。 -/
@[legal_model]
def governedBy (d : Dispute) : Option PenaltySource :=
  match d.external with
  | some r => some (.external r)
  | none => d.special.map (fun p => .thisLaw p)

/-- 其他法律、行政法规已规定处罚时，一律依该规定处罚，本法的专门罚则不再作为处罚来源。 -/
theorem external_priority (d : Dispute) (r : ExternalRule) :
    governedBy d = some (.external r) ↔ d.external = some r := by
  obtain ⟨sp, ex⟩ := d
  cases sp <;> cases ex <;> simp [governedBy]

/-- 无处罚依据的完整条件：本法未设专门罚则，且其他法律、行政法规未规定处罚。
第 105 条本身不创设处罚。 -/
theorem residual_scope (d : Dispute) :
    governedBy d = none ↔ d.external = none ∧ d.special = none := by
  obtain ⟨sp, ex⟩ := d
  cases sp <;> cases ex <;> simp [governedBy]

/-- 本法有专门罚则且外部未设处罚时，不发生转致，直接适用本法专门条款。 -/
theorem residual_not_triggered (d : Dispute) (p : Provision) (hs : d.special = some p)
    (he : d.external = none) : governedBy d = some (.thisLaw p) := by
  simp [governedBy, he, hs]

/-- 第 105 条不创设处罚：两项来源皆无时，该行为不受处罚。 -/
theorem no_penalty_created (d : Dispute) (hs : d.special = none) (he : d.external = none) :
    governedBy d = none :=
  (residual_scope d).mpr ⟨he, hs⟩

/-- 同一行为只得到一个处罚来源，不得同时依本法与外部法处罚。 -/
theorem single_source (d : Dispute) (p : Provision) (r : ExternalRule) :
    ¬ (governedBy d = some (.thisLaw p) ∧ governedBy d = some (.external r)) := by
  rintro ⟨h1, h2⟩
  have h : PenaltySource.thisLaw p = PenaltySource.external r :=
    (Option.some.injEq _ _).mp (h1.symm.trans h2)
  exact PenaltySource.noConfusion h

/-! ## 五、责任表的性质 -/

/-- 刑事责任恒为条件责任：条文均以「构成犯罪」或「依照刑法」为前提。 -/
theorem criminal_never_mandatory (v : Violation) :
    Liability.criminalLiability ∉ (configOf v).mandatory := by
  cases v <;> simp [configOf]

/-- 赔偿责任恒为条件责任：条文均以「造成损害」「造成经济损失」为前提。 -/
theorem compensation_never_mandatory (v : Violation) :
    Liability.compensation ∉ (configOf v).mandatory := by
  cases v <;> simp [configOf]

/-- 第 89 条只配置警告、责令改正与赔偿：规章制度违法本身不设罚款。 -/
theorem rules_no_fine (s : Severity) : Liability.fine ∉ liabilities .rules s := by
  cases s <;> simp [liabilities, configOf, escalation]

/-- 第 93 条只配置刑事责任，不以责令改正或罚款替代。 -/
theorem forced_risky_criminal_only (s : Severity) :
    Included (liabilities .forcedRisky s) [Liability.criminalLiability] := by
  cases s <;> intro x hx <;> simpa [liabilities, configOf, escalation] using hx

/-- 第 96 条两项行为的处罚菜单相同：同一条文共用一档幅度。 -/
theorem art96_same_menu (l : Liability) :
    l ∈ (configOf .forcedLabor).alternative ↔ l ∈ (configOf .insult).alternative := by
  simp [configOf]

/-- 在「择一」约束下，实际科处的责任与候选菜单的交集至多含一个不同的责任。 -/
@[legal_model]
def SingleChoice (applied menu : List Liability) : Prop :=
  ∀ a ∈ applied, a ∈ menu → ∀ b ∈ applied, b ∈ menu → a = b

/-- 第 96 条的三档处罚菜单：拘留、罚款或者警告。 -/
@[legal_model]
def art96Alternatives : List Liability :=
  [Liability.detention, Liability.fine, Liability.warning]

/-- 第 96 条择一：已处拘留者不得再处罚款。 -/
theorem art96_detention_excludes_fine (applied : List Liability)
    (h : SingleChoice applied art96Alternatives) (hd : Liability.detention ∈ applied) :
    Liability.fine ∉ applied := by
  intro hf
  have hd' : Liability.detention ∈ art96Alternatives := by simp [art96Alternatives]
  have hf' : Liability.fine ∈ art96Alternatives := by simp [art96Alternatives]
  exact Liability.noConfusion (h _ hd hd' _ hf hf')

/-- 第 103 条的两种处理：构成犯罪追究刑事责任，不构成犯罪给予行政处分。 -/
@[legal_model]
def art103Alternatives : List Liability :=
  [Liability.criminalLiability, Liability.administrativeDiscipline]

/-- 第 103 条择一：已追究刑事责任者不再给予行政处分。 -/
theorem art103_criminal_excludes_discipline (applied : List Liability)
    (h : SingleChoice applied art103Alternatives)
    (hc : Liability.criminalLiability ∈ applied) :
    Liability.administrativeDiscipline ∉ applied := by
  intro hd
  have hc' : Liability.criminalLiability ∈ art103Alternatives := by
    simp [art103Alternatives]
  have hd' : Liability.administrativeDiscipline ∈ art103Alternatives := by
    simp [art103Alternatives]
  exact Liability.noConfusion (h _ hc hc' _ hd hd')

/-! ## 六、机关与责任类型的对应 -/

/-- 拘留只能由公安机关决定（第 96 条）。 -/
theorem detention_only_public_security (v : Violation) (s : Severity)
    (h : Liability.detention ∈ liabilities v s) : Agency.publicSecurity ∈ agencyOf v := by
  cases v <;> cases s <;> simp [liabilities, configOf, escalation, agencyOf] at h ⊢

/-- 吊销营业执照只能由市场监督管理部门作出（第 94 条）。 -/
theorem license_only_market_regulator (v : Violation) (s : Severity)
    (h : Liability.licenseRevocation ∈ liabilities v s) :
    Agency.marketRegulator ∈ agencyOf v := by
  cases v <;> cases s <;> simp [liabilities, configOf, escalation, agencyOf] at h ⊢

/-- 罚款只能由行政机关科处，不由司法机关以刑罚名义科处。 -/
theorem fine_by_administration (v : Violation) (s : Severity)
    (h : Liability.fine ∈ liabilities v s) : hasAdministrativeAgency v = true := by
  cases v <;> cases s <;>
    simp [liabilities, configOf, escalation, agencyOf, hasAdministrativeAgency,
      Agency.isAdministrative] at h ⊢

/-- 刑事责任只能由司法机关追究。 -/
theorem criminal_by_judiciary (v : Violation) (s : Severity)
    (h : Liability.criminalLiability ∈ liabilities v s) : Agency.judiciary ∈ agencyOf v := by
  cases v <;> cases s <;> simp [liabilities, configOf, escalation, agencyOf] at h ⊢

/-! ## 七、情节严重档的阶梯性 -/

/-- 情节严重档只增不减：一般情形下的责任在严重情形下仍然成立。 -/
theorem serious_monotone (v : Violation) :
    Included (liabilities v .ordinary) (liabilities v .serious) := by
  intro x hx
  simp only [liabilities, escalation, List.mem_append] at hx ⊢
  exact hx.elim Or.inl (fun h => absurd h (List.not_mem_nil))

/-- 严重档确实新增责任：第 92 条加停产整顿，第 94 条加吊销营业执照，一般档没有。 -/
theorem escalation_strict :
    Liability.shutdown ∈ liabilities .safety .serious ∧
    Liability.shutdown ∉ liabilities .safety .ordinary ∧
    Liability.licenseRevocation ∈ liabilities .underage .serious ∧
    Liability.licenseRevocation ∉ liabilities .underage .ordinary := by
  simp [liabilities, configOf, escalation]

/-- 停产整顿只适用于第 92 条，且只在情节严重档：一般档没有该责任。
停产整顿由县级以上人民政府决定，故 `Agency` 不列政府本身，只记第 92 条的处理机关。 -/
theorem shutdown_only_art92 (v : Violation) (s : Severity)
    (h : Liability.shutdown ∈ liabilities v s) : v = .safety ∧ s = .serious := by
  cases v <;> cases s <;> simp [liabilities, configOf, escalation] at h ⊢

/-- 吊销营业执照只适用于第 94 条，且只在情节严重档。 -/
theorem license_only_art94 (v : Violation) (s : Severity)
    (h : Liability.licenseRevocation ∈ liabilities v s) : v = .underage ∧ s = .serious := by
  cases v <;> cases s <;> simp [liabilities, configOf, escalation] at h ⊢

/-! ## 八、责任主体的分离 -/

/-- 责任主体。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Actor where
  /-- 用人单位。 -/
  | employer
  /-- 劳动者。 -/
  | employee
  /-- 劳动行政部门或有关部门的工作人员、社会保险基金经办机构工作人员。 -/
  | official
  deriving DecidableEq, Repr

/-- 各违法行为的责任主体。第十二章除第 102、103、104 条外均以用人单位为主体。 -/
@[legal_model]
def actorOf : Violation → Actor
  | .employeeBreach => .employee
  | .official => .official
  | .embezzlement => .official
  | _ => .employer

/-- 以劳动者为责任主体的条款只有第 102 条。 -/
theorem employee_liability_unique (v : Violation) (h : actorOf v = .employee) :
    v = .employeeBreach := by
  cases v <;> simp [actorOf] at h ⊢

/-- 以工作人员为责任主体的条款只有第 103、104 条。 -/
theorem official_liability_scope (v : Violation) (h : actorOf v = .official) :
    v = .official ∨ v = .embezzlement := by
  cases v <;> simp [actorOf] at h ⊢

/-! ## 九、穷尽性与骨架一致性核对 -/

/-- 第 91 条四项的穷尽枚举。 -/
@[legal_model]
def arrearsKinds : List ArrearsKind :=
  [.withheldWages, .overtimePay, .minimumWageGap, .severance]

/-- 第 91 条四项情形在该枚举中穷尽，无遗漏。 -/
theorem arrears_exhaustive (k : ArrearsKind) : k ∈ arrearsKinds := by
  cases k <;> simp [arrearsKinds]

/-- 第 96 条两项的穷尽枚举。 -/
@[legal_model]
def art96Violations : List Violation := [.forcedLabor, .insult]

/-- 第 96 条两项在该枚举中穷尽。 -/
theorem art96_exhaustive (v : Violation) (h : v = .forcedLabor ∨ v = .insult) :
    v ∈ art96Violations := by
  rcases h with rfl | rfl <;> simp [art96Violations]

/-- 第 91 条的四项、第 96 条的两项与骨架中的项数一致。 -/
theorem scope_check :
    sec_91.articleNo = 91 ∧ sec_91.childPaths.length = 4 ∧ arrearsKinds.length = 4 ∧
    sec_96.articleNo = 96 ∧ sec_96.childPaths.length = 2 ∧ art96Violations.length = 2 ∧
    sec_105.articleNo = 105 ∧ sec_105.status = CnLaw.Status.inForce := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨91, 0⟩, "1"⟩
  quotation := "用人单位有下列侵害劳动者合法权益情形之一的，由劳动行政部门责令支付劳动者的工资报酬、经济补偿，并可以责令支付赔偿金："

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (Included, SingleChoice, actorOf, agencyOf, arrearsKinds, art103Alternatives, art96Alternatives, art96Violations, configOf, gapAmount, governedBy, hasAdministrativeAgency, liabilities, naivelySummed, orderedAmount, paymentObject, withheldAmount)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 89 至 105 条核对法律责任类型与适用条件"
      scopeNote := "第 91 条的四项列举为封闭列举，项号顺序与后法第 85 条不同"
      assumptions := ["责任类型与违规情形一一对应，不合并计算"]
      externalFacts := ["违法情形、责令内容、拖欠数额与赔偿金数额"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawLiability
