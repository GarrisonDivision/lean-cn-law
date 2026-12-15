import CnLaw.Semantics.CivilCommercial.ConsumerProtection.Editions
import CnLaw.Kernel.Edition
import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国消费者权益保护法》格式条款与信息义务（2013 修正）

2013-10-25 修正，2014-03-15 施行。建模第 26 条（格式条款的提示、内容禁止与无效）、
第 28 条（远程交易与金融经营者信息提供）、第 29 条（个人信息收集使用、保密与商业信息）。
法源定位使用 `cn_03_006`，版别日取修正通过日 2013-10-25。

范围：
- 第 26 条只判断条款载体的提示说明义务是否履行、第 2 款所列内容是否成立，
  以及由此产生的第 3 款无效。未履行第 1 款提示说明义务的私法后果（撤销、可撤销等）
  不由本条模型给出；条文原文第 3 款只指向第 2 款内容。
- 第 28 条以“网络、电视、电话、邮购等方式提供商品或者服务”与“证券、保险、银行等
  金融服务”作为外部核定的适用范围，八类信息均须以外部事实核定后才算完整。
- 第 29 条以三值事实分别核定各原则、同意、公开、违约与各项禁止行为；
  “合法、正当、必要”与“同意”均为并列独立要件，不由单独一项替代。
- 事实均为外部核定；`undetermined` 不等于否定。金额与期限不在本模块。
-/

namespace CnLaw.Semantics.ConsumerStandardTerms
open CnLaw.Semantics.ConsumerProtection.Editions

open CnLaw CnLaw.Organization

@[legal_source] def statuteText : LawSource.SourceText where
  provision := .fromFamily family .v2013 26 "2"
  quotation := "经营者不得以格式条款、通知、声明、店堂告示等方式，作出排除或者限制消费者权利、减轻或者免除经营者责任、加重消费者责任等对消费者不公平、不合理的规定，不得利用格式条款并借助技术手段强制交易。"

@[legal_source] def art26p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 26 "1"
  quotation := "经营者在经营活动中使用格式条款的，应当以显著方式提请消费者注意商品或者服务的数量和质量、价款或者费用、履行期限和方式、安全注意事项和风险警示、售后服务、民事责任等与消费者有重大利害关系的内容，并按照消费者的要求予以说明。"

@[legal_source] def art26p3 : LawSource.SourceText where
  provision := .fromFamily family .v2013 26 "3"
  quotation := "格式条款、通知、声明、店堂告示等含有前款所列内容的，其内容无效。"

@[legal_source] def art28 : LawSource.SourceText where
  provision := .fromFamily family .v2013 28 "1"
  quotation := "采用网络、电视、电话、邮购等方式提供商品或者服务的经营者，以及提供证券、保险、银行等金融服务的经营者，应当向消费者提供经营地址、联系方式、商品或者服务的数量和质量、价款或者费用、履行期限和方式、安全注意事项和风险警示、售后服务、民事责任等信息。"

@[legal_source] def art29p1 : LawSource.SourceText where
  provision := .fromFamily family .v2013 29 "1"
  quotation := "经营者收集、使用消费者个人信息，应当遵循合法、正当、必要的原则，明示收集、使用信息的目的、方式和范围，并经消费者同意。经营者收集、使用消费者个人信息，应当公开其收集、使用规则，不得违反法律、法规的规定和双方的约定收集、使用信息。"

@[legal_source] def art29p2 : LawSource.SourceText where
  provision := .fromFamily family .v2013 29 "2"
  quotation := "经营者及其工作人员对收集的消费者个人信息必须严格保密，不得泄露、出售或者非法向他人提供。经营者应当采取技术措施和其他必要措施，确保信息安全，防止消费者个人信息泄露、丢失。在发生或者可能发生信息泄露、丢失的情况时，应当立即采取补救措施。"

@[legal_source] def art29p3 : LawSource.SourceText where
  provision := .fromFamily family .v2013 29 "3"
  quotation := "经营者未经消费者同意或者请求，或者消费者明确表示拒绝的，不得向其发送商业性信息。"

/-! ## 一、第 26 条：格式条款、提示说明义务与无效 -/

@[legal_model] structure TermsFacts where
  /-- 存在格式条款、通知、声明、店堂告示等载体。 -/
  carrier : FactStatus
  /-- 以显著方式提请注意重大利害关系内容。 -/
  significantNotice : FactStatus
  /-- 按消费者要求予以说明。 -/
  explainOnRequest : FactStatus
  /-- 排除或者限制消费者权利。 -/
  excludesOrLimitsRights : FactStatus
  /-- 减轻或者免除经营者责任。 -/
  reducesOrExemptsLiability : FactStatus
  /-- 加重消费者责任。 -/
  addsConsumerLiability : FactStatus
  /-- 对消费者不公平、不合理。 -/
  unfairOrUnreasonable : FactStatus
  /-- 利用格式条款并借助技术手段强制交易。 -/
  forcesByTechnicalMeans : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "第26条第2款列举的三类不公平条款的择一组合"]
private def unfairSpecs (f : TermsFacts) : FactStatus :=
  (f.excludesOrLimitsRights.or f.reducesOrExemptsLiability).or f.addsConsumerLiability

@[legal_auxiliary "第26条第2款不公平格式条款的构成：载体、列举事项与总限定评价"]
private def unfairClause (f : TermsFacts) : FactStatus :=
  (f.carrier.and (unfairSpecs f)).and f.unfairOrUnreasonable

@[legal_auxiliary "第26条第2款技术手段强制交易的构成：载体与技术手段"]
private def coerciveClause (f : TermsFacts) : FactStatus :=
  f.carrier.and f.forcesByTechnicalMeans

@[legal_auxiliary "第26条第1款提示说明义务的违反：须显著提示并按要求说明"]
private def noticeBreach (f : TermsFacts) : FactStatus :=
  f.carrier.and (f.significantNotice.and f.explainOnRequest).not

/-- 第26条第3款的无效判断。 -/
@[legal_model] def moduleJudgments : TermsFacts → FactStatus := fun f =>
  (unfairClause f).or (coerciveClause f)

/-- 第26条第2款不公平条款的判定。 -/
@[legal_model] def unfairModel : LegalModel (TermsFacts → FactStatus) :=
  ⟨{ source := statuteText
     methods := [.literal]
     conclusion := "第2款前句以格式条款、通知、声明、店堂告示等为载体，列举排除或限制消费者权利、减轻或免除经营者责任、加重消费者责任等事项，并以不公平、不合理为总限定。"
     scopeNote := "只判断该款前句的不公平条款；不判断第1款提示说明义务是否履行。"
     externalFacts := ["载体是否存在。", "三类列举事项及不公平、不合理评价是否成立。"] },
   fun f => unfairClause f⟩

/-- 第26条第2款后句技术手段强制交易的判定。 -/
@[legal_model] def coercionModel : LegalModel (TermsFacts → FactStatus) :=
  ⟨{ source := statuteText
     methods := [.literal]
     conclusion := "第2款后句要求同时具备利用格式条款与借助技术手段强制交易。"
     scopeNote := "仅判断技术手段强制交易，不扩张为任何强制交易。"
     externalFacts := ["是否存在格式条款载体。", "是否借助技术手段强制交易。"] },
   fun f => coerciveClause f⟩

/-- 第26条第3款无效判断：前款所列内容。 -/
@[legal_model] def statuteModel : LegalModel (TermsFacts → FactStatus) :=
  ⟨{ source := art26p3
     methods := [.literal, .systematic]
     conclusion := "第3款指向第2款所列内容：含不公平条款或技术强制交易内容的，其内容无效。"
     scopeNote := "第1款提示说明义务的违反不在第3款无效原因之列；无第26条外壳载体的，不按本条无效。"
     externalFacts := ["载体是否存在。", "第2款所列内容是否成立。"] },
   moduleJudgments⟩

/-- 第26条第1款提示说明义务的违反判断。 -/
@[legal_model] def noticeModel : LegalModel (TermsFacts → FactStatus) :=
  ⟨{ source := art26p1
     methods := [.literal]
     conclusion := "使用格式条款的，须以显著方式提请注意重大利害关系内容，并按消费者要求说明；两者同时欠缺其一即违反。"
     scopeNote := "仅判断第1款义务是否履行，不直接推出条款无效。"
     externalFacts := ["是否存在格式条款载体。", "是否显著提示及是否按要求说明。"] },
   fun f => noticeBreach f⟩

@[legal_auxiliary "三值析取的通用逻辑等价，供各模型独立使用"]
private theorem or_established (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值析取的通用逻辑否定等价，供各模型独立使用"]
private theorem or_negated (x y : FactStatus) :
    x.or y = .negated ↔ x = .negated ∧ y = .negated := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值合取的单位元恒等式"]
private theorem and_est_left (x : FactStatus) : FactStatus.established.and x = x := by cases x <;> rfl

@[legal_auxiliary "三值合取的单位元恒等式"]
private theorem and_est_right (x : FactStatus) : x.and .established = x := by cases x <;> rfl

@[legal_auxiliary "三值合取的否定吸收恒等式"]
private theorem and_neg_left (x : FactStatus) : FactStatus.negated.and x = .negated := by cases x <;> rfl

@[legal_auxiliary "三值合取的否定吸收恒等式"]
private theorem and_neg_right (x : FactStatus) : x.and .negated = .negated := by cases x <;> rfl

@[legal_auxiliary "三值析取的成立吸收恒等式"]
private theorem or_est_left (x : FactStatus) : FactStatus.established.or x = .established := by cases x <;> rfl

@[legal_auxiliary "三值析取的成立吸收恒等式"]
private theorem or_est_right (x : FactStatus) : x.or .established = .established := by cases x <;> rfl

@[legal_auxiliary "三值析取的否定单位元恒等式"]
private theorem or_neg_left (x : FactStatus) : FactStatus.negated.or x = x := by cases x <;> rfl

@[legal_auxiliary "三值析取的否定单位元恒等式"]
private theorem or_neg_right (x : FactStatus) : x.or .negated = x := by cases x <;> rfl

@[legal_auxiliary "三值否定的恒等式"]
private theorem not_neg : FactStatus.negated.not = .established := by rfl

@[legal_auxiliary "三值否定的恒等式"]
private theorem not_est : FactStatus.established.not = .negated := by rfl

@[legal_auxiliary "三值否定后的成立条件"]
private theorem not_eq_est (x : FactStatus) : x.not = .established ↔ x = .negated := by
  cases x <;> decide

theorem statute_iff (f : TermsFacts) :
    statuteModel.expected f = .established ↔
      (f.carrier = .established ∧
        ((f.excludesOrLimitsRights = .established ∨ f.reducesOrExemptsLiability = .established ∨
          f.addsConsumerLiability = .established) ∧ f.unfairOrUnreasonable = .established)) ∨
      (f.carrier = .established ∧ f.forcesByTechnicalMeans = .established) := by
  simp only [statuteModel, moduleJudgments, unfairClause, coerciveClause, unfairSpecs,
    or_established, FactStatus.and_eq_established_iff]
  simp only [or_assoc, and_assoc]

theorem unfair_iff (f : TermsFacts) :
    unfairModel.expected f = .established ↔
      f.carrier = .established ∧
        (f.excludesOrLimitsRights = .established ∨ f.reducesOrExemptsLiability = .established ∨
          f.addsConsumerLiability = .established) ∧
        f.unfairOrUnreasonable = .established := by
  simp only [unfairModel, unfairClause, unfairSpecs, or_established, FactStatus.and_eq_established_iff]
  simp only [or_assoc, and_assoc]

theorem coercion_iff (f : TermsFacts) :
    coercionModel.expected f = .established ↔
      f.carrier = .established ∧ f.forcesByTechnicalMeans = .established := by
  simp only [coercionModel, coerciveClause, FactStatus.and_eq_established_iff]

/-- 即使已尽显著提示与说明义务，只要第2款所列内容成立，条款仍然无效。 -/
theorem notice_compliance_does_not_cure (f : TermsFacts)
    (h : unfairModel.expected f = .established) :
    statuteModel.expected f = .established := by
  have hu := (unfair_iff f).mp h
  exact (statute_iff f).mpr (Or.inl ⟨hu.1, hu.2⟩)

/-- 第3款无效与第1款提示状态无关。 -/
theorem void_independent_of_notice (f : TermsFacts) (s e : FactStatus) :
    statuteModel.expected { f with significantNotice := s, explainOnRequest := e } =
      statuteModel.expected f := rfl

theorem absent_carrier_no_invalidity (f : TermsFacts) (h : f.carrier = .negated) :
    statuteModel.expected f = .negated := by
  simp [statuteModel, moduleJudgments, unfairClause, coerciveClause, unfairSpecs,
    h, and_neg_left, or_neg_left]

theorem notice_omitted_breaches (f : TermsFacts)
    (hc : f.carrier = .established) (hn : f.significantNotice = .negated) :
    noticeModel.expected f = .established := by
  simp [noticeModel, noticeBreach, hc, hn, and_neg_left, not_neg, and_est_left]

theorem explanation_omitted_breaches (f : TermsFacts)
    (hc : f.carrier = .established) (hs : f.significantNotice = .established)
    (he : f.explainOnRequest = .negated) :
    noticeModel.expected f = .established := by
  simp [noticeModel, noticeBreach, hc, hs, he, and_neg_right, not_neg, and_est_left]

theorem notice_met_no_breach (f : TermsFacts)
    (hc : f.carrier = .established) (hs : f.significantNotice = .established)
    (he : f.explainOnRequest = .established) :
    noticeModel.expected f = .negated := by
  simp [noticeModel, noticeBreach, hc, hs, he, and_est_left, not_est, and_neg_right]

theorem absent_carrier_no_notice_breach (f : TermsFacts) (h : f.carrier = .negated) :
    noticeModel.expected f = .negated := by
  simp [noticeModel, noticeBreach, h, and_neg_left]

/-- 无第2款内容时，第1款义务未履行不能单独推出第3款无效。 -/
theorem notice_breach_not_invalidity (f : TermsFacts)
    (hu : f.unfairOrUnreasonable = .negated)
    (hc : f.forcesByTechnicalMeans = .negated) :
    statuteModel.expected f = .negated := by
  simp [statuteModel, moduleJudgments, unfairClause, coerciveClause, unfairSpecs,
    hu, hc, and_neg_right, or_neg_right]

theorem coercive_forces_invalidity (f : TermsFacts)
    (hc : f.carrier = .established) (hf : f.forcesByTechnicalMeans = .established) :
    statuteModel.expected f = .established := by
  have h := (statute_iff f).mpr (Or.inr ⟨hc, hf⟩)
  exact h

/-! ## 二、第 28 条：远程交易与金融经营者的信息提供义务 -/

@[legal_model] structure InfoFacts where
  /-- 网络、电视、电话、邮购等方式提供商品或服务，或证券、保险、银行等金融服务。 -/
  coveredBusiness : FactStatus
  businessAddress : FactStatus
  contact : FactStatus
  quantityQuality : FactStatus
  price : FactStatus
  performance : FactStatus
  safetyWarning : FactStatus
  afterSales : FactStatus
  civilLiability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def infoCompleteModel : LegalModel (InfoFacts → FactStatus) :=
  ⟨{ source := art28
     methods := [.literal]
     conclusion := "第28条列举的八类信息（经营地址、联系方式、数量质量、价款费用、履行期限方式、安全注意事项和风险警示、售后服务、民事责任）须同时提供。"
     scopeNote := "只判断八类信息是否提供，不判断其内容是否真实。"
     externalFacts := ["八类信息各自是否已提供。"] },
   fun f => FactStatus.all [f.businessAddress, f.contact, f.quantityQuality, f.price,
     f.performance, f.safetyWarning, f.afterSales, f.civilLiability]⟩

@[legal_model] def infoDutyModel : LegalModel (InfoFacts → FactStatus) :=
  ⟨{ source := art28
     methods := [.literal]
     conclusion := "适用第28条的经营者未完整提供八类信息的，构成义务违反；不适用者不产生本条义务。"
     scopeNote := "不判断真实、全面等其他条文义务；范围事实由外部核定。"
     externalFacts := ["是否属于第28条适用主体。", "八类信息是否已提供。"] },
   fun f => f.coveredBusiness.and
     (FactStatus.all [f.businessAddress, f.contact, f.quantityQuality, f.price,
       f.performance, f.safetyWarning, f.afterSales, f.civilLiability]).not⟩

theorem info_complete_iff (f : InfoFacts) :
    infoCompleteModel.expected f = .established ↔
      f.businessAddress = .established ∧ f.contact = .established ∧
      f.quantityQuality = .established ∧ f.price = .established ∧
      f.performance = .established ∧ f.safetyWarning = .established ∧
      f.afterSales = .established ∧ f.civilLiability = .established := by
  simp [infoCompleteModel, FactStatus.all_eq_established_iff]

theorem missing_contact_breaches (f : InfoFacts)
    (hc : f.coveredBusiness = .established) (hn : f.contact = .negated) :
    infoDutyModel.expected f = .established := by
  simp [infoDutyModel, FactStatus.all, hc, hn, and_neg_left, and_neg_right, not_neg, and_est_left]

theorem full_information_no_breach (f : InfoFacts)
    (hc : f.coveredBusiness = .established) (ha : f.businessAddress = .established)
    (hco : f.contact = .established) (hq : f.quantityQuality = .established)
    (hp : f.price = .established) (hf : f.performance = .established)
    (hs : f.safetyWarning = .established) (has : f.afterSales = .established)
    (hl : f.civilLiability = .established) :
    infoDutyModel.expected f = .negated := by
  simp [infoDutyModel, FactStatus.all, hc, ha, hco, hq, hp, hf, hs, has, hl,
    and_est_left, and_est_right, not_est]

theorem outside_scope_no_info_duty (f : InfoFacts) (h : f.coveredBusiness = .negated) :
    infoDutyModel.expected f = .negated := by
  simp [infoDutyModel, h, and_neg_left]

/-! ## 三、第 29 条：个人信息的收集使用、保密与商业信息 -/

@[legal_model] structure PrivacyFacts where
  /-- 收集、使用遵循合法原则。 -/
  lawful : FactStatus
  /-- 遵循正当原则。 -/
  legitimate : FactStatus
  /-- 遵循必要原则。 -/
  necessary : FactStatus
  /-- 明示收集、使用信息的目的、方式和范围。 -/
  disclosedPurpose : FactStatus
  /-- 经消费者同意。 -/
  consented : FactStatus
  /-- 公开收集、使用规则。 -/
  publicRules : FactStatus
  /-- 违反法律、法规规定或双方约定收集、使用信息。 -/
  violatesLawOrAgreement : FactStatus
  /-- 泄露消费者个人信息。 -/
  leaksInfo : FactStatus
  /-- 出售消费者个人信息。 -/
  sellsInfo : FactStatus
  /-- 非法向他人提供消费者个人信息。 -/
  illegallyProvides : FactStatus
  /-- 未采取技术措施和其他必要措施确保信息安全。 -/
  failsSecurity : FactStatus
  /-- 发生或者可能发生泄露、丢失时未立即采取补救措施。 -/
  failsRemedy : FactStatus
  /-- 未经同意或请求发送商业性信息。 -/
  withoutConsentOrRequest : FactStatus
  /-- 消费者明确表示拒绝。 -/
  explicitlyRefused : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def collectionModel : LegalModel (PrivacyFacts → FactStatus) :=
  ⟨{ source := art29p1
     methods := [.literal]
     conclusion := "第1款合规收集使用须同时满足合法、正当、必要，明示目的方式范围，经消费者同意，公开规则，且不违反法律法规或约定。"
     scopeNote := "仅判断该款各项要件是否齐备；不判断同意是否有效或其他合法性抗辩。"
     externalFacts := ["各原则、明示、同意、公开规则与违反事实分别核定。"] },
   fun f => FactStatus.all [f.lawful, f.legitimate, f.necessary, f.disclosedPurpose,
     f.consented, f.publicRules, f.violatesLawOrAgreement.not]⟩

@[legal_model] def confidentialityModel : LegalModel (PrivacyFacts → FactStatus) :=
  ⟨{ source := art29p2
     methods := [.literal]
     conclusion := "第2款经营者及其工作人员对个人信息严格保密，不得泄露、出售或非法提供，并须采取必要措施、发生风险时立即补救。"
     scopeNote := "只判断各项禁止与保护措施是否被违反，不判断损害赔偿。"
     externalFacts := ["泄露、出售、非法提供、安全措施缺失及未补救各自是否成立。"] },
   fun f => (f.leaksInfo.or f.sellsInfo).or ((f.illegallyProvides.or f.failsSecurity).or f.failsRemedy)⟩

@[legal_model] def marketingModel : LegalModel (PrivacyFacts → FactStatus) :=
  ⟨{ source := art29p3
     methods := [.literal]
     conclusion := "第3款禁止未经消费者同意或者请求发送商业性信息，也禁止消费者明确表示拒绝后发送。"
     scopeNote := "只判断发送商业性信息的禁止；不判断信息内容真实性。"
     externalFacts := ["是否经同意或请求、是否明确拒绝、是否发送。"] },
   fun f => f.withoutConsentOrRequest.or f.explicitlyRefused⟩

theorem collection_iff (f : PrivacyFacts) :
    collectionModel.expected f = .established ↔
      f.lawful = .established ∧ f.legitimate = .established ∧ f.necessary = .established ∧
      f.disclosedPurpose = .established ∧ f.consented = .established ∧
      f.publicRules = .established ∧ f.violatesLawOrAgreement = .negated := by
  simp [collectionModel, FactStatus.all_eq_established_iff, not_eq_est]

theorem confidentiality_iff (f : PrivacyFacts) :
    confidentialityModel.expected f = .established ↔
      f.leaksInfo = .established ∨ f.sellsInfo = .established ∨
      f.illegallyProvides = .established ∨ f.failsSecurity = .established ∨
      f.failsRemedy = .established := by
  simp only [confidentialityModel, or_established, or_assoc]

theorem missing_consent_not_compliant (f : PrivacyFacts)
    (h : f.consented = .negated) :
    collectionModel.expected f = .negated := by
  simp [collectionModel, FactStatus.all, h, and_neg_left, and_neg_right]

theorem missing_necessity_not_compliant (f : PrivacyFacts)
    (h : f.necessary = .negated) :
    collectionModel.expected f = .negated := by
  simp [collectionModel, FactStatus.all, h, and_neg_left, and_neg_right]

theorem marketing_forbidden_iff (f : PrivacyFacts) :
    marketingModel.expected f = .established ↔
      f.withoutConsentOrRequest = .established ∨ f.explicitlyRefused = .established := by
  simp [marketingModel, or_established]

theorem refusal_alone_forbids_marketing (f : PrivacyFacts)
    (h : f.explicitlyRefused = .established) :
    marketingModel.expected f = .established := by
  simp [marketingModel, h, or_est_right]

theorem lawful_consent_request_refusal_free (f : PrivacyFacts)
    (hc : f.withoutConsentOrRequest = .negated) (hr : f.explicitlyRefused = .negated) :
    marketingModel.expected f = .negated := by
  simp [marketingModel, hc, hr, or_neg_left]

theorem leak_breaches_confidentiality (f : PrivacyFacts)
    (h : f.leaksInfo = .established) :
    confidentialityModel.expected f = .established := by
  simp [confidentialityModel, h, or_est_left]

end CnLaw.Semantics.ConsumerStandardTerms
