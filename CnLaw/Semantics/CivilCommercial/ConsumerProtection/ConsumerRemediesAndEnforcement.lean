import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Editions
import CnLaw.Kernel.Edition
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国消费者权益保护法》投诉处理、预付款、退货与行政处罚（2013 修正）

2013-10-25 修正，2014-03-15 施行。建模第 46 条（投诉处理与告知的七个工作日）、
第 53 条（预收款未按约定提供的履行、退款、利息与合理费用）、第 54 条（认定不合格商品退货）、
第 56 条（行政处罚、罚款区间、情节严重措施与信用档案）。

范围：
- 第 46 条以外部核定的“收到投诉后经过的工作日数”表示七个工作日；起算日、法定节假日
  调整属于外部事实，不在本模块推算日历。
- 第 53 条区分消费者要求履行约定与要求退回预付款；未按约定提供时利息与合理费用
  与预付款本金一并计入退款数额，金额单位为分。
- 第 54 条仅判断经行政部门认定不合格且消费者要求退货的退货义务。
- 第 56 条把“有其他法律法规规定处罚机关和处罚方式”作为不适用本条一般罚款区间的条件；
  无违法所得时五十万元以下罚款以分计，下限为零；情节严重措施与信用档案记录分别判断。
- 所有事实与数额均为外部核定；`undetermined` 不等于否定。
-/

namespace CnLaw.Semantics.ConsumerRemedies
open CnLaw.Semantics.ConsumerProtection.Editions

open CnLaw CnLaw.Organization

@[legal_source] def statuteText : LawSource.SourceText where
  provision := .fromFamily family .v2013 46 "1"
  quotation := "消费者向有关行政部门投诉的，该部门应当自收到投诉之日起七个工作日内，予以处理并告知消费者。"

@[legal_source] def art53 : LawSource.SourceText where
  provision := .fromFamily family .v2013 53 "1"
  quotation := "经营者以预收款方式提供商品或者服务的，应当按照约定提供。未按照约定提供的，应当按照消费者的要求履行约定或者退回预付款；并应当承担预付款的利息、消费者必须支付的合理费用。"

@[legal_source] def art54 : LawSource.SourceText where
  provision := .fromFamily family .v2013 54 "1"
  quotation := "依法经有关行政部门认定为不合格的商品，消费者要求退货的，经营者应当负责退货。"

@[legal_source] def art56p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 56 "1"
  quotation := "经营者有下列情形之一，除承担相应的民事责任外，其他有关法律、法规对处罚机关和处罚方式有规定的，依照法律、法规的规定执行；法律、法规未作规定的，由工商行政管理部门或者其他有关行政部门责令改正，可以根据情节单处或者并处警告、没收违法所得、处以违法所得一倍以上十倍以下的罚款，没有违法所得的，处以五十万元以下的罚款；情节严重的，责令停业整顿、吊销营业执照：\n(一)提供的商品或者服务不符合保障人身、财产安全要求的；\n(二)在商品中掺杂、掺假，以假充真，以次充好，或者以不合格商品冒充合格商品的；\n(三)生产国家明令淘汰的商品或者销售失效、变质的商品的；\n(四)伪造商品的产地，伪造或者冒用他人的厂名、厂址，篡改生产日期，伪造或者冒用认证标志等质量标志的；\n(五)销售的商品应当检验、检疫而未检验、检疫或者伪造检验、检疫结果的；\n(六)对商品或者服务作虚假或者引人误解的宣传的；\n(七)拒绝或者拖延有关行政部门责令对缺陷商品或者服务采取停止销售、警示、召回、无害化处理、销毁、停止生产或者服务等措施的；\n(八)对消费者提出的修理、重作、更换、退货、补足商品数量、退还货款和服务费用或者赔偿损失的要求，故意拖延或者无理拒绝的；\n(九)侵害消费者人格尊严、侵犯消费者人身自由或者侵害消费者个人信息依法得到保护的权利的；\n(十)法律、法规规定的对损害消费者权益应当予以处罚的其他情形。"

@[legal_source] def art56p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 56 "2"
  quotation := "经营者有前款规定情形的，除依照法律、法规规定予以处罚外，处罚机关应当记入信用档案，向社会公布。"

@[legal_auxiliary "三值析取的通用逻辑等价，供本模块模型独立使用"]
private theorem or_established (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值合取的单位元恒等式"]
private theorem and_est_left (x : FactStatus) : FactStatus.established.and x = x := by cases x <;> rfl

@[legal_auxiliary "三值合取的单位元恒等式"]
private theorem and_est_right (x : FactStatus) : x.and .established = x := by cases x <;> rfl

@[legal_auxiliary "三值合取的否定吸收恒等式"]
private theorem and_neg_left (x : FactStatus) : FactStatus.negated.and x = .negated := by cases x <;> rfl

@[legal_auxiliary "三值合取的否定吸收恒等式"]
private theorem and_neg_right (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl

@[legal_auxiliary "三值析取的否定单位元恒等式"]
private theorem or_neg_left (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl

@[legal_auxiliary "三值否定后的成立条件"]
private theorem not_eq_established_iff (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

/-! ## 一、第 46 条：投诉处理与告知的七个工作日 -/

@[legal_model] structure ComplaintFacts where
  /-- 自受到投诉之日起经过的工作日数（由外部核定）。 -/
  elapsedWorkingDays : Nat
  /-- 有关部门已依法处理。 -/
  handled : FactStatus
  /-- 已将处理结果告知消费者。 -/
  notified : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def complaintDeadlineModel : LegalModel (ComplaintFacts → Bool) :=
  ⟨{ source := statuteText
     methods := [.literal]
     conclusion := "自收到投诉之日起七个工作日内为期限，第七个工作日为含端点的最后一日。"
     scopeNote := "只判断经过的工作日数是否在七日内；起算日及工作日口径属外部事实。"
     externalFacts := ["收到投诉后经过的工作日数。"] },
   fun f => decide (f.elapsedWorkingDays ≤ 7)⟩

@[legal_model] def moduleJudgments : ComplaintFacts → FactStatus :=
  fun f => if f.elapsedWorkingDays ≤ 7 then f.handled.and f.notified else .negated

@[legal_model] def statuteModel : LegalModel (ComplaintFacts → FactStatus) :=
  ⟨{ source := statuteText
     methods := [.literal]
     conclusion := "第46条要求七个工作日内予以处理并告知消费者；逾期或未处理、未告知均不满足。"
     scopeNote := "只判断本条处理与告知义务；不判断投诉是否受理及实体处理结果。"
     externalFacts := ["经过的工作日数、是否处理、是否告知。"] },
   moduleJudgments⟩

theorem complaint_deadline_iff (f : ComplaintFacts) :
    complaintDeadlineModel.expected f = true ↔ f.elapsedWorkingDays ≤ 7 := by
  simp [complaintDeadlineModel]

theorem complaint_day_seven_in_time (f : ComplaintFacts)
    (h : f.elapsedWorkingDays = 7) :
    complaintDeadlineModel.expected f = true := by
  simp [complaintDeadlineModel, h]

theorem complaint_day_eight_late (f : ComplaintFacts)
    (h : f.elapsedWorkingDays = 8) :
    complaintDeadlineModel.expected f = false := by
  simp [complaintDeadlineModel, h]

theorem complaint_late_no_service (f : ComplaintFacts)
    (h : 7 < f.elapsedWorkingDays) :
    statuteModel.expected f = .negated := by
  have h' : ¬ f.elapsedWorkingDays ≤ 7 := by omega
  simp [statuteModel, moduleJudgments, h']

theorem complaint_in_time_handled_notified (f : ComplaintFacts)
    (h7 : f.elapsedWorkingDays ≤ 7) (hh : f.handled = .established)
    (hn : f.notified = .established) :
    statuteModel.expected f = .established := by
  simp [statuteModel, moduleJudgments, h7, hh, hn, FactStatus.and_eq_established_iff]

/-! ## 二、第 53 条：预收款未按约定提供 -/

@[legal_model] structure PrepayFacts where
  /-- 经营者未按照约定提供商品或者服务。 -/
  failedAgreement : FactStatus
  /-- 消费者要求履行约定。 -/
  consumerDemandsPerformance : FactStatus
  /-- 消费者要求退回预付款。 -/
  consumerDemandsRefund : FactStatus
  /-- 已付预付款本金（分）。 -/
  prepaidFen : Nat
  /-- 预付款利息（分）。 -/
  interestFen : Nat
  /-- 消费者必须支付的合理费用（分）。 -/
  reasonableCostFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def prepayChoiceModel :
    LegalModel (PrepayFacts → FactStatus × FactStatus) :=
  ⟨{ source := art53
     methods := [.literal]
     conclusion := "未按照约定提供的，消费者可以选择要求履行约定或者退回预付款；两项请求均以未按约定提供为前提。"
     scopeNote := "只判断消费者两项请求是否成立，不判断消费者可否同时主张或请求的实际履行可能。"
     externalFacts := ["是否未按约定提供、消费者提出何种请求。"] },
   fun f =>
     (f.failedAgreement.and f.consumerDemandsPerformance,
      f.failedAgreement.and f.consumerDemandsRefund)⟩

@[legal_model] def prepayRefundAmountModel : LegalModel (PrepayFacts → Option Nat) :=
  ⟨{ source := art53
     methods := [.literal]
     conclusion := "消费者要求退回预付款且经营者未按约定提供的，退回本金并承担预付款利息及消费者必须支付的合理费用。"
     scopeNote := "只计算本金、利息与合理费用之和（分）；利息率与合理性由外部核定。"
     externalFacts := ["未按约定提供的事实、退款请求以及本金、利息、合理费用数额。"] },
   fun f =>
     if f.failedAgreement = .established ∧ f.consumerDemandsRefund = .established then
       some (f.prepaidFen + f.interestFen + f.reasonableCostFen)
     else none⟩

@[legal_model] def prepayAccessoryModel : LegalModel (PrepayFacts → Nat) :=
  ⟨{ source := art53
     methods := [.literal]
     conclusion := "未按照约定提供的，经营者应当承担预付款的利息、消费者必须支付的合理费用。"
     scopeNote := "只计算利息与合理费用之和（分），不重复计入预付款本金；未违约时为零。"
     externalFacts := ["未按约定提供的事实、利息与合理费用数额。"] },
   fun f => if f.failedAgreement = .established then f.interestFen + f.reasonableCostFen else 0⟩

theorem prepay_choice_iff (f : PrepayFacts) :
    (prepayChoiceModel.expected f).1 = .established ↔
      f.failedAgreement = .established ∧ f.consumerDemandsPerformance = .established := by
  simp [prepayChoiceModel, FactStatus.and_eq_established_iff]

theorem prepay_refund_due_iff (f : PrepayFacts) :
    (prepayChoiceModel.expected f).2 = .established ↔
      f.failedAgreement = .established ∧ f.consumerDemandsRefund = .established := by
  simp [prepayChoiceModel, FactStatus.and_eq_established_iff]

theorem prepay_refund_amount_eq (f : PrepayFacts)
    (h1 : f.failedAgreement = .established) (h2 : f.consumerDemandsRefund = .established) :
    prepayRefundAmountModel.expected f =
      some (f.prepaidFen + f.interestFen + f.reasonableCostFen) := by
  simp [prepayRefundAmountModel, h1, h2]

theorem prepay_refund_covers_principal (f : PrepayFacts)
    (h1 : f.failedAgreement = .established) (h2 : f.consumerDemandsRefund = .established) :
    ∃ x, prepayRefundAmountModel.expected f = some x ∧ f.prepaidFen ≤ x := by
  refine ⟨f.prepaidFen + f.interestFen + f.reasonableCostFen,
    prepay_refund_amount_eq f h1 h2, ?_⟩
  omega

theorem prepay_accessory_eq (f : PrepayFacts)
    (h : f.failedAgreement = .established) :
    prepayAccessoryModel.expected f = f.interestFen + f.reasonableCostFen := by
  simp [prepayAccessoryModel, h]

theorem prepay_not_guilty_no_accessory (f : PrepayFacts)
    (h : f.failedAgreement = .negated) :
    prepayAccessoryModel.expected f = 0 := by
  simp [prepayAccessoryModel, h]

/-! ## 三、第 54 条：经认定不合格商品的退货 -/

@[legal_model] structure ReturnFacts where
  /-- 经有关行政部门认定为不合格商品。 -/
  officiallyUnqualified : FactStatus
  /-- 消费者要求退货。 -/
  consumerRequestsReturn : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def returnModel : LegalModel (ReturnFacts → FactStatus) :=
  ⟨{ source := art54
     methods := [.literal]
     conclusion := "经有关行政部门认定为不合格的商品，消费者要求退货的，经营者应当负责退货。"
     scopeNote := "只判断退货义务；认定主体限于有关行政部门，不扩张至自行检验结论。"
     externalFacts := ["商品是否经有关行政部门认定为不合格、消费者是否要求退货。"] },
   fun f => f.officiallyUnqualified.and f.consumerRequestsReturn⟩

theorem return_iff (f : ReturnFacts) :
    returnModel.expected f = .established ↔
      f.officiallyUnqualified = .established ∧ f.consumerRequestsReturn = .established := by
  simp [returnModel, FactStatus.and_eq_established_iff]

theorem return_requires_request (f : ReturnFacts)
    (h : f.consumerRequestsReturn = .negated) :
    returnModel.expected f = .negated := by
  simp [returnModel, h, and_neg_right]

/-! ## 四、第 56 条：行政处罚、罚款区间与信用档案 -/

@[legal_model] structure EnforcementFacts where
  /-- 第56条第1款所列十项情形之一成立。 -/
  violation : FactStatus
  /-- 其他有关法律、法规对处罚机关和处罚方式有规定。 -/
  otherLawRegulates : FactStatus
  /-- 情节严重。 -/
  serious : FactStatus
  /-- 违法所得（分），0 表示没有违法所得。 -/
  illegalGainFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def enforcementScopeModel : LegalModel (EnforcementFacts → FactStatus) :=
  ⟨{ source := art56p1
     methods := [.literal]
     conclusion := "有第56条第1款所列十项情形之一，且其他有关法律、法规未对处罚机关和处罚方式作规定的，适用本条一般罚则。"
     scopeNote := "只判断本条一般罚则的适用；其他法律法规有规定时转依该规定。"
     externalFacts := ["十项情形之一是否成立、其他法律法规是否规定处罚机关和处罚方式。"] },
   fun f => f.violation.and f.otherLawRegulates.not⟩

@[legal_model] def fineRangeModel : LegalModel (EnforcementFacts → Option (Nat × Nat)) :=
  ⟨{ source := art56p1
     methods := [.literal]
     conclusion := "适用本条一般罚则时，有违法所得的，处违法所得一倍以上十倍以下罚款；没有违法所得的，处五十万元以下罚款，两档端点均含。"
     scopeNote := "只计算罚款法定区间（分）；警告、没收违法所得、责令改正等不受本模型排除，罚款为“可以”并处。"
     externalFacts := ["一般罚则是否适用、违法所得数额（分）。"] },
   fun f =>
     if f.violation = .established ∧ f.otherLawRegulates = .negated then
       some (if f.illegalGainFen = 0 then (0, 50000000)
             else (f.illegalGainFen, 10 * f.illegalGainFen))
     else none⟩

@[legal_model] def seriousSanctionModel : LegalModel (EnforcementFacts → FactStatus) :=
  ⟨{ source := art56p1
     methods := [.literal]
     conclusion := "适用本条一般罚则且情节严重的，责令停业整顿、吊销营业执照。"
     scopeNote := "只判断情节严重措施；不判断停业整顿与吊销营业执照之间的程序与裁量。"
     externalFacts := ["一般罚则是否适用、情节是否严重。"] },
   fun f => (f.violation.and f.otherLawRegulates.not).and f.serious⟩

@[legal_model] def creditRecordModel : LegalModel (EnforcementFacts → FactStatus) :=
  ⟨{ source := art56p2
     methods := [.literal]
     conclusion := "有前款规定情形的，除依法处罚外，处罚机关应当记入信用档案，向社会公布。"
     scopeNote := "信用档案记录与公布不以情节严重或实际罚款为条件；其他法律法规同时规定处罚时仍适用本级规范规定的记录义务，具体程序由外部核定。"
     externalFacts := ["第56条第1款情形之一是否成立。"] },
   fun f => f.violation⟩

theorem enforcement_scope_iff (f : EnforcementFacts) :
    enforcementScopeModel.expected f = .established ↔
      f.violation = .established ∧ f.otherLawRegulates = .negated := by
  simp [enforcementScopeModel, FactStatus.and_eq_established_iff, not_eq_established_iff]


theorem fine_none_if_violation_negated (f : EnforcementFacts)
    (h : f.violation = .negated) :
    fineRangeModel.expected f = none := by
  simp [fineRangeModel, h]

theorem fine_none_if_other_law (f : EnforcementFacts)
    (h : f.otherLawRegulates = .established) :
    fineRangeModel.expected f = none := by
  have h' : f.otherLawRegulates ≠ .negated := by simp [h]
  simp [fineRangeModel, h']

theorem fine_no_gain (f : EnforcementFacts)
    (h1 : f.violation = .established) (h2 : f.otherLawRegulates = .negated)
    (h3 : f.illegalGainFen = 0) :
    fineRangeModel.expected f = some (0, 50000000) := by
  simp [fineRangeModel, h1, h2, h3]

theorem fine_positive_gain (f : EnforcementFacts)
    (h1 : f.violation = .established) (h2 : f.otherLawRegulates = .negated)
    (h3 : 0 < f.illegalGainFen) :
    fineRangeModel.expected f = some (f.illegalGainFen, 10 * f.illegalGainFen) := by
  have hnz : f.illegalGainFen ≠ 0 := by omega
  simp [fineRangeModel, h1, h2, hnz]

theorem fine_bounds_ordered (f : EnforcementFacts) (l u : Nat)
    (h : fineRangeModel.expected f = some (l, u)) : l ≤ u := by
  by_cases hc : f.violation = .established ∧ f.otherLawRegulates = .negated
  · rw [show fineRangeModel.expected f =
        some (if f.illegalGainFen = 0 then (0, 50000000)
              else (f.illegalGainFen, 10 * f.illegalGainFen)) by
        simp [fineRangeModel, hc]] at h
    split at h
    · simp_all
      omega
    · simp_all
      omega
  · rw [show fineRangeModel.expected f = none by simp [fineRangeModel, hc]] at h
    simp at h

theorem serious_sanction_iff (f : EnforcementFacts) :
    seriousSanctionModel.expected f = .established ↔
      f.violation = .established ∧ f.otherLawRegulates = .negated ∧
        f.serious = .established := by
  simp [seriousSanctionModel, FactStatus.and_eq_established_iff, not_eq_established_iff, and_assoc]


theorem credit_record_iff (f : EnforcementFacts) :
    creditRecordModel.expected f = .established ↔ f.violation = .established := by
  rfl

theorem credit_record_independent_of_serious (f : EnforcementFacts) (s : FactStatus) :
    creditRecordModel.expected { f with serious := s } =
      creditRecordModel.expected f := rfl

end CnLaw.Semantics.ConsumerRemedies
