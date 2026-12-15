import CnLaw.Kernel.Organization
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国消费者权益保护法》责任主体、追偿与清偿顺位（2013 修正）

2013-10-25 修正，2014-03-15 施行。建模第 40 条（销售者、生产者、服务者的赔偿请求与追偿）、
第 41 条（企业分立、合并后承受权利义务者的责任）、第 42 条（使用他人营业执照）、
第 43 条（展销会举办者、柜台出租者）、第 45 条（虚假广告责任）、第 58 条（民事赔偿责任优先）。

范围：
- 第 40 条区分购买使用商品受损、商品缺陷造成人身财产损害、接受服务受损三类，
  外部核定生产者、销售者、其他销售者各自责任归属；追偿权以已赔偿为前提。
- 第 41—43、45 条只判断法定赔偿请求对象及连带/替代责任是否成立，不判断过错程度或其他法域的竞合。
- 第 58 条以分为单位的民事赔偿、罚款罚金与财产不足时的受偿顺序；
  不判断罚款罚金是否合法定项目，也不处理破产程序。
- 所有事实与责任归属均为外部核定；`undetermined` 不等于否定。
-/

namespace CnLaw.Semantics.ConsumerLiability
open CnLaw CnLaw.Organization

@[legal_source] def statuteText : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 40, "1"⟩
  quotation := "消费者在购买、使用商品时，其合法权益受到损害的，可以向销售者要求赔偿。销售者赔偿后，属于生产者的责任或者属于向销售者提供商品的其他销售者的责任的，销售者有权向生产者或者其他销售者追偿。"

@[legal_source] def art40p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 40, "2"⟩
  quotation := "消费者或者其他受害人因商品缺陷造成人身、财产损害的，可以向销售者要求赔偿，也可以向生产者要求赔偿。属于生产者责任的，销售者赔偿后，有权向生产者追偿。属于销售者责任的，生产者赔偿后，有权向销售者追偿。"

@[legal_source] def art40p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 40, "3"⟩
  quotation := "消费者在接受服务时，其合法权益受到损害的，可以向服务者要求赔偿。"

@[legal_source] def art41 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 41, "1"⟩
  quotation := "消费者在购买、使用商品或者接受服务时，其合法权益受到损害，因原企业分立、合并的，可以向变更后承受其权利义务的企业要求赔偿。"

@[legal_source] def art42 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 42, "1"⟩
  quotation := "使用他人营业执照的违法经营者提供商品或者服务，损害消费者合法权益的，消费者可以向其要求赔偿，也可以向营业执照的持有人要求赔偿。"

@[legal_source] def art43 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 43, "1"⟩
  quotation := "消费者在展销会、租赁柜台购买商品或者接受服务，其合法权益受到损害的，可以向销售者或者服务者要求赔偿。展销会结束或者柜台租赁期满后，也可以向展销会的举办者、柜台的出租者要求赔偿。展销会的举办者、柜台的出租者赔偿后，有权向销售者或者服务者追偿。"

@[legal_source] def art45p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 45, "1"⟩
  quotation := "消费者因经营者利用虚假广告或者其他虚假宣传方式提供商品或者服务，其合法权益受到损害的，可以向经营者要求赔偿。广告经营者、发布者发布虚假广告的，消费者可以请求行政主管部门予以惩处。广告经营者、发布者不能提供经营者的真实名称、地址和有效联系方式的，应当承担赔偿责任。"

@[legal_source] def art45p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 45, "2"⟩
  quotation := "广告经营者、发布者设计、制作、发布关系消费者生命健康商品或者服务的虚假广告，造成消费者损害的，应当与提供该商品或者服务的经营者承担连带责任。"

@[legal_source] def art45p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 45, "3"⟩
  quotation := "社会团体或者其他组织、个人在关系消费者生命健康商品或者服务的虚假广告或者其他虚假宣传中向消费者推荐商品或者服务，造成消费者损害的，应当与提供该商品或者服务的经营者承担连带责任。"

@[legal_source] def art58 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_006", "2013-10-25", 58, "1"⟩
  quotation := "经营者违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金，其财产不足以同时支付的，先承担民事赔偿责任。"

@[legal_auxiliary "三值析取的通用逻辑等价，供本模块模型独立使用"]
private theorem or_established (x y : FactStatus) :
    x.or y = .established ↔ x = .established ∨ y = .established := by
  cases x <;> cases y <;> decide

@[legal_auxiliary "三值合取的通用逻辑等价，供本模块模型独立使用"]
private theorem and_established (x y : FactStatus) :
    x.and y = .established ↔ x = .established ∧ y = .established :=
  FactStatus.and_eq_established_iff x y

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

@[legal_auxiliary "三值否定的恒等式"]
private theorem not_est : FactStatus.established.not = .negated := by rfl

@[legal_auxiliary "三值否定后的成立条件"]
private theorem not_eq_established_iff (x : FactStatus) :
    x.not = .established ↔ x = .negated := by cases x <;> decide

/-! ## 一、第 40 条：销售者、生产者与服务者的赔偿责任及追偿 -/

@[legal_model] structure ProductLiabilityFacts where
  /-- 购买、使用商品时合法权益受到损害。 -/
  harmProductUse : FactStatus
  /-- 因商品缺陷造成人身、财产损害。 -/
  productDefectHarm : FactStatus
  /-- 接受服务时合法权益受到损害。 -/
  harmService : FactStatus
  /-- 属于生产者责任。 -/
  producerResponsible : FactStatus
  /-- 属于销售者责任。 -/
  sellerResponsible : FactStatus
  /-- 属于向销售者提供商品的其他销售者责任。 -/
  otherSellerResponsible : FactStatus
  /-- 销售者已经赔偿。 -/
  sellerPaid : FactStatus
  /-- 生产者已经赔偿。 -/
  producerPaid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def moduleJudgments : ProductLiabilityFacts → FactStatus :=
  fun f => f.harmProductUse.or f.productDefectHarm

@[legal_model] def statuteModel : LegalModel (ProductLiabilityFacts → FactStatus) :=
  ⟨{ source := statuteText
     methods := [.literal, .systematic]
     conclusion := "第1款购买、使用商品受损可向销售者请求；第2款商品缺陷造成人身、财产损害，可向销售者请求。"
     scopeNote := "只判断向销售者的赔偿请求；服务者请求单列于第3款模型。"
     supporting := [⟨art40p2, .relatedProvision, "商品缺陷情形下向销售者请求的依据。"⟩]
     externalFacts := ["是否存在购买、使用商品时的损害或商品缺陷造成的人身、财产损害。"] },
   moduleJudgments⟩

@[legal_model] def productProducerClaimModel :
    LegalModel (ProductLiabilityFacts → FactStatus) :=
  ⟨{ source := art40p2
     methods := [.literal]
     conclusion := "第2款商品缺陷造成人身、财产损害的，消费者或者其他受害人可以向生产者请求赔偿。"
     scopeNote := "仅商品缺陷造成人身、财产损害的情形；不含单纯商品使用损害。"
     externalFacts := ["是否存在商品缺陷造成的人身、财产损害。"] },
   fun f => f.productDefectHarm⟩

@[legal_model] def serviceClaimModel :
    LegalModel (ProductLiabilityFacts → FactStatus) :=
  ⟨{ source := art40p3
     methods := [.literal]
     conclusion := "第3款接受服务时合法权益受到损害的，可以向服务者要求赔偿。"
     scopeNote := "只判断向服务者的赔偿请求；不以商品缺陷为要件。"
     externalFacts := ["接受服务时是否受到合法权益损害。"] },
   fun f => f.harmService⟩

@[legal_model] def recourseModel :
    LegalModel (ProductLiabilityFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := statuteText
     methods := [.literal]
     conclusion := "第1款销售者赔偿后可向生产者或其他销售者追偿；第2款缺陷情形下，生产者责任则销售者向生产者追偿，销售者责任则生产者向销售者追偿。"
     scopeNote := "追偿以已实际赔偿和属于对应主体责任为前提；分量依次为销售者向生产者、销售者向其他销售者、生产者向销售者。"
     supporting := [⟨art40p2, .relatedProvision, "第2款双向追偿方向。"⟩]
     externalFacts := ["谁已赔偿以及责任属于生产者、销售者或其他销售者。"] },
   fun f =>
     (f.sellerPaid.and f.producerResponsible,
      f.sellerPaid.and f.otherSellerResponsible,
      f.producerPaid.and f.sellerResponsible)⟩

theorem seller_claim_iff (f : ProductLiabilityFacts) :
    statuteModel.expected f = .established ↔
      f.harmProductUse = .established ∨ f.productDefectHarm = .established := by
  simp [statuteModel, moduleJudgments, or_established]

theorem producer_claim_iff (f : ProductLiabilityFacts) :
    productProducerClaimModel.expected f = .established ↔
      f.productDefectHarm = .established := by
  rfl

theorem service_claim_iff (f : ProductLiabilityFacts) :
    serviceClaimModel.expected f = .established ↔
      f.harmService = .established := by
  rfl

theorem seller_recourse_producer_iff (f : ProductLiabilityFacts) :
    (recourseModel.expected f).1 = .established ↔
      f.sellerPaid = .established ∧ f.producerResponsible = .established := by
  simp [recourseModel, FactStatus.and_eq_established_iff]

theorem seller_recourse_other_seller_iff (f : ProductLiabilityFacts) :
    (recourseModel.expected f).2.1 = .established ↔
      f.sellerPaid = .established ∧ f.otherSellerResponsible = .established := by
  simp [recourseModel, FactStatus.and_eq_established_iff]

theorem producer_recourse_seller_iff (f : ProductLiabilityFacts) :
    (recourseModel.expected f).2.2 = .established ↔
      f.producerPaid = .established ∧ f.sellerResponsible = .established := by
  simp [recourseModel, FactStatus.and_eq_established_iff]

/-- 商品缺陷造成损害时，消费者向销售者与向生产者的请求并存，不互相排斥。 -/
theorem defect_claims_concurrent (f : ProductLiabilityFacts)
    (h : f.productDefectHarm = .established) :
    statuteModel.expected f = .established ∧
      productProducerClaimModel.expected f = .established := by
  constructor
  · simp [statuteModel, moduleJudgments, h, or_est_right]
  · exact h

/-- 未赔偿的销售者不享有追偿权。 -/
theorem seller_no_payment_no_recourse (f : ProductLiabilityFacts)
    (h : f.sellerPaid = .negated) :
    (recourseModel.expected f).1 = .negated ∧
      (recourseModel.expected f).2.1 = .negated := by
  constructor <;> simp [recourseModel, h, and_neg_left]

theorem no_harm_no_seller_claim (f : ProductLiabilityFacts)
    (h1 : f.harmProductUse = .negated) (h2 : f.productDefectHarm = .negated) :
    statuteModel.expected f = .negated := by
  simp [statuteModel, moduleJudgments, h1, h2, or_neg_left]

/-! ## 二、第 41 条：企业分立、合并后的责任承受 -/

@[legal_model] structure SuccessorFacts where
  /-- 购买、使用商品或者接受服务时合法权益受到损害。 -/
  harm : FactStatus
  /-- 原企业发生分立、合并。 -/
  splitOrMerger : FactStatus
  /-- 变更后存在承受其权利义务的企业。 -/
  successorExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def successorModel : LegalModel (SuccessorFacts → FactStatus) :=
  ⟨{ source := art41
     methods := [.literal]
     conclusion := "原企业分立、合并的，消费者可以向变更后承受其权利义务的企业要求赔偿。"
     scopeNote := "只判断变更后承受权利义务的企业作为赔偿对象；不判断分立合并程序效力。"
     externalFacts := ["损害发生于购买、使用商品或接受服务。", "原企业是否分立、合并以及变更后企业是否承受权利义务。"] },
   fun f => (f.harm.and f.splitOrMerger).and f.successorExists⟩

theorem successor_iff (f : SuccessorFacts) :
    successorModel.expected f = .established ↔
      f.harm = .established ∧ f.splitOrMerger = .established ∧
        f.successorExists = .established := by
  simp [successorModel, and_established, and_assoc]

theorem no_change_no_successor_claim (f : SuccessorFacts)
    (h : f.splitOrMerger = .negated) :
    successorModel.expected f = .negated := by
  simp [successorModel, h, and_neg_left, and_neg_right]

theorem successor_claim_requires_harm (f : SuccessorFacts)
    (h : f.harm = .negated) :
    successorModel.expected f = .negated := by
  simp [successorModel, h, and_neg_left]

/-! ## 三、第 42 条：使用他人营业执照的经营者与执照持有人 -/

@[legal_model] structure LicenseFacts where
  /-- 提供商品或者服务损害消费者合法权益。 -/
  harm : FactStatus
  /-- 违法经营者使用他人营业执照。 -/
  usesOtherLicense : FactStatus
  /-- 存在营业执照持有人。 -/
  holderExists : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def actualOperatorModel : LegalModel (LicenseFacts → FactStatus) :=
  ⟨{ source := art42
     methods := [.literal]
     conclusion := "使用他人营业执照的违法经营者提供商品或服务损害消费者权益的，消费者可以向其要求赔偿。"
     scopeNote := "只判断实际使用他人执照的经营者的赔偿责任。"
     externalFacts := ["是否使用他人营业执照并造成消费者权益损害。"] },
   fun f => f.harm.and f.usesOtherLicense⟩

@[legal_model] def licenseHolderModel : LegalModel (LicenseFacts → FactStatus) :=
  ⟨{ source := art42
     methods := [.literal]
     conclusion := "使用他人营业执照经营损害消费者的，消费者也可以向营业执照持有人要求赔偿。"
     scopeNote := "该请求并存，不要求先向实际经营者请求；不判断持有人与实际经营者内部追偿。"
     externalFacts := ["是否存在营业执照持有人以及使用他人执照致害的事实。"] },
   fun f => (f.harm.and f.usesOtherLicense).and f.holderExists⟩

theorem actual_operator_iff (f : LicenseFacts) :
    actualOperatorModel.expected f = .established ↔
      f.harm = .established ∧ f.usesOtherLicense = .established := by
  simp [actualOperatorModel, FactStatus.and_eq_established_iff]

theorem license_holder_iff (f : LicenseFacts) :
    licenseHolderModel.expected f = .established ↔
      f.harm = .established ∧ f.usesOtherLicense = .established ∧
        f.holderExists = .established := by
  simp [licenseHolderModel, and_established, and_assoc]

theorem license_claims_concurrent (f : LicenseFacts)
    (h1 : f.harm = .established) (h2 : f.usesOtherLicense = .established)
    (h3 : f.holderExists = .established) :
    actualOperatorModel.expected f = .established ∧
      licenseHolderModel.expected f = .established := by
  constructor
  · simp [actualOperatorModel, FactStatus.and_eq_established_iff, h1, h2]
  · simp [licenseHolderModel, FactStatus.and_eq_established_iff, h1, h2, h3]

/-! ## 四、第 43 条：展销会举办者与柜台出租者 -/

@[legal_model] structure FairFacts where
  /-- 在展销会、租赁柜台购买商品或者接受服务受到损害。 -/
  harm : FactStatus
  /-- 展销会已结束或者柜台租赁期已满。 -/
  ended : FactStatus
  /-- 存在展销会举办者或者柜台出租者。 -/
  organizerExists : FactStatus
  /-- 存在销售者或者服务者。 -/
  sellerExists : FactStatus
  /-- 举办者、出租者已经赔偿。 -/
  organizerPaid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def fairSellerModel : LegalModel (FairFacts → FactStatus) :=
  ⟨{ source := art43
     methods := [.literal]
     conclusion := "消费者在展销会、租赁柜台购买商品或接受服务受到损害的，可以向销售者或者服务者要求赔偿。"
     scopeNote := "销售者、服务者的赔偿请求不以展销会结束或租赁期满为要件。"
     externalFacts := ["损害是否发生于展销会或租赁柜台交易。"] },
   fun f => f.harm⟩

@[legal_model] def fairOrganizerModel : LegalModel (FairFacts → FactStatus) :=
  ⟨{ source := art43
     methods := [.literal]
     conclusion := "展销会结束或者柜台租赁期满后，消费者也可以向展销会举办者、柜台出租者要求赔偿。"
     scopeNote := "只判断展销会结束或租赁期满后的举办者、出租者赔偿责任。"
     externalFacts := ["展销会是否结束或柜台租赁期是否届满、举办者或出租者是否存在。"] },
   fun f => (f.harm.and f.ended).and f.organizerExists⟩

@[legal_model] def fairRecourseModel : LegalModel (FairFacts → FactStatus) :=
  ⟨{ source := art43
     methods := [.literal]
     conclusion := "展销会举办者、柜台出租者赔偿后，有权向销售者或者服务者追偿。"
     scopeNote := "追偿以举办者、出租者已赔偿且销售者、服务者存在为前提。"
     externalFacts := ["举办者或出租者是否已经赔偿、销售者或服务者是否存在。"] },
   fun f => f.organizerPaid.and f.sellerExists⟩

theorem fair_seller_iff (f : FairFacts) :
    fairSellerModel.expected f = .established ↔ f.harm = .established := by
  simp [fairSellerModel]

theorem fair_organizer_iff (f : FairFacts) :
    fairOrganizerModel.expected f = .established ↔
      f.harm = .established ∧ f.ended = .established ∧
        f.organizerExists = .established := by
  simp [fairOrganizerModel, and_established, and_assoc]

theorem fair_recourse_iff (f : FairFacts) :
    fairRecourseModel.expected f = .established ↔
      f.organizerPaid = .established ∧ f.sellerExists = .established := by
  simp [fairRecourseModel, FactStatus.and_eq_established_iff]

theorem fair_organizer_after_end (f : FairFacts)
    (h1 : f.harm = .established) (h2 : f.ended = .established)
    (h3 : f.organizerExists = .established) :
    fairOrganizerModel.expected f = .established := by
  simp [fairOrganizerModel, FactStatus.and_eq_established_iff, h1, h2, h3]

theorem fair_running_no_organizer_claim (f : FairFacts)
    (h : f.ended = .negated) :
    fairOrganizerModel.expected f = .negated := by
  simp [fairOrganizerModel, h, and_neg_left, and_neg_right]

/-! ## 五、第 45 条：虚假广告的赔偿责任 -/

@[legal_model] structure AdFacts where
  /-- 因虚假广告或者其他虚假宣传提供商品或服务受到损害。 -/
  harm : FactStatus
  /-- 存在虚假广告或者其他虚假宣传。 -/
  falseAd : FactStatus
  /-- 存在广告经营者、发布者。 -/
  adExists : FactStatus
  /-- 广告经营者、发布者能提供经营者的真实名称、地址和有效联系方式。 -/
  canIdentifyOperator : FactStatus
  /-- 关系消费者生命健康商品或者服务的虚假广告。 -/
  lifeHealth : FactStatus
  /-- 社会团体或者其他组织、个人向消费者推荐。 -/
  socialRecommends : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def adOperatorModel : LegalModel (AdFacts → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "因经营者利用虚假广告或者其他虚假宣传提供商品或者服务受到损害的，可以向经营者要求赔偿。"
     scopeNote := "只判断对经营者的赔偿请求。"
     externalFacts := ["是否存在虚假广告或其他虚假宣传以及消费者因此受到的损害。"] },
   fun f => f.harm.and f.falseAd⟩

@[legal_model] def adPublisherModel : LegalModel (AdFacts → FactStatus) :=
  ⟨{ source := art45p1
     methods := [.literal]
     conclusion := "广告经营者、发布者不能提供经营者真实名称、地址和有效联系方式的，承担赔偿责任。"
     scopeNote := "以不能提供为条件；能提供时不产生本条该句的赔偿责任。"
     externalFacts := ["是否存在广告经营者、发布者。", "其是否能提供经营者的真实名称、地址和有效联系方式。"] },
   fun f => (f.harm.and f.falseAd).and (f.adExists.and f.canIdentifyOperator.not)⟩

@[legal_model] def adLifeHealthJointModel : LegalModel (AdFacts → FactStatus) :=
  ⟨{ source := art45p2
     methods := [.literal]
     conclusion := "广告经营者、发布者设计、制作、发布关系消费者生命健康商品或服务的虚假广告，造成损害的，与经营者承担连带责任。"
     scopeNote := "仅限关系生命健康商品或服务的虚假广告；不扩展到其他广告。"
     externalFacts := ["广告是否关系生命健康商品或服务、是否造成损害、是否存在广告经营者或发布者。"] },
   fun f => ((f.harm.and f.falseAd).and f.adExists).and f.lifeHealth⟩

@[legal_model] def adRecommenderJointModel : LegalModel (AdFacts → FactStatus) :=
  ⟨{ source := art45p3
     methods := [.literal]
     conclusion := "社会团体或者其他组织、个人在关系消费者生命健康商品或服务的虚假广告或其他虚假宣传中推荐商品或服务，造成损害的，与经营者承担连带责任。"
     scopeNote := "仅限关系生命健康的虚假广告或其他虚假宣传中的推荐行为。"
     externalFacts := ["是否关系生命健康、是否属于虚假广告或其他虚假宣传、是否存在推荐及损害。"] },
   fun f => (f.harm.and f.falseAd).and (f.lifeHealth.and f.socialRecommends)⟩

theorem ad_operator_iff (f : AdFacts) :
    adOperatorModel.expected f = .established ↔
      f.harm = .established ∧ f.falseAd = .established := by
  simp [adOperatorModel, FactStatus.and_eq_established_iff]

theorem ad_publisher_iff (f : AdFacts) :
    adPublisherModel.expected f = .established ↔
      f.harm = .established ∧ f.falseAd = .established ∧ f.adExists = .established ∧
        f.canIdentifyOperator = .negated := by
  constructor
  · intro h
    simp only [adPublisherModel, FactStatus.and_eq_established_iff,
      not_eq_established_iff] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4⟩
    simp [adPublisherModel, FactStatus.and_eq_established_iff, not_eq_established_iff,
      h1, h2, h3, h4]

theorem ad_can_identify_no_publisher_liability (f : AdFacts)
    (h : f.canIdentifyOperator = .established) :
    adPublisherModel.expected f = .negated := by
  simp [adPublisherModel, h, not_est, and_neg_right]

theorem ad_lifehealth_joint_iff (f : AdFacts) :
    adLifeHealthJointModel.expected f = .established ↔
      f.harm = .established ∧ f.falseAd = .established ∧ f.adExists = .established ∧
        f.lifeHealth = .established := by
  simp [adLifeHealthJointModel, and_established, and_assoc]

theorem ad_recommender_joint_iff (f : AdFacts) :
    adRecommenderJointModel.expected f = .established ↔
      f.harm = .established ∧ f.falseAd = .established ∧ f.lifeHealth = .established ∧
        f.socialRecommends = .established := by
  simp [adRecommenderJointModel, and_established, and_assoc]

theorem ad_lifehealth_joint (f : AdFacts)
    (h1 : f.harm = .established) (h2 : f.falseAd = .established)
    (h3 : f.adExists = .established) (h4 : f.lifeHealth = .established) :
    adLifeHealthJointModel.expected f = .established := by
  simp [adLifeHealthJointModel, FactStatus.and_eq_established_iff, h1, h2, h3, h4]

theorem ad_non_lifehealth_no_joint (f : AdFacts) (h : f.lifeHealth = .negated) :
    adLifeHealthJointModel.expected f = .negated ∧
      adRecommenderJointModel.expected f = .negated := by
  constructor <;> simp [adLifeHealthJointModel, adRecommenderJointModel, h,
    and_neg_left, and_neg_right]

/-! ## 六、第 58 条：民事赔偿责任优先于罚款、罚金 -/

@[legal_model] structure PriorityFacts where
  /-- 应承担的民事赔偿额（分）。 -/
  civilFen : Nat
  /-- 应缴纳的罚款、罚金（分）。 -/
  fineFen : Nat
  /-- 可用于同时支付的财产总额（分）。 -/
  assetsFen : Nat
  deriving DecidableEq, Repr

@[legal_auxiliary "第58条先民事赔偿后罚款罚金的清偿额计算（分）"]
private def civilPaidFn (f : PriorityFacts) : Nat := min f.assetsFen f.civilFen

@[legal_auxiliary "第58条民事赔偿清偿后剩余财产用于罚款罚金（分）"]
private def finePaidFn (f : PriorityFacts) : Nat :=
  min (f.assetsFen - min f.assetsFen f.civilFen) f.fineFen

@[legal_model] def priorityModel : LegalModel (PriorityFacts → Nat × Nat) :=
  ⟨{ source := art58
     methods := [.literal, .systematic]
     conclusion := "财产不足以同时支付民事赔偿责任和罚款、罚金时，先承担民事赔偿责任；财产先清偿民事赔偿，剩余部分才用于罚款罚金。"
     scopeNote := "只计算民事赔偿与罚款罚金之间的受偿金额；不判断债权优先于其他费用，也不改变法定应赔应罚数额。"
     externalFacts := ["经核定的民事赔偿额、罚款罚金额与可供同时支付的财产。"] },
   fun f => (civilPaidFn f, finePaidFn f)⟩

theorem civil_paid_eq (f : PriorityFacts) :
    (priorityModel.expected f).1 = min f.assetsFen f.civilFen := rfl

theorem fine_paid_eq (f : PriorityFacts) :
    (priorityModel.expected f).2 =
      min (f.assetsFen - min f.assetsFen f.civilFen) f.fineFen := rfl

theorem insufficient_for_civil (f : PriorityFacts)
    (h : f.assetsFen ≤ f.civilFen) :
    (priorityModel.expected f).1 = f.assetsFen ∧ (priorityModel.expected f).2 = 0 := by
  constructor
  · simp [priorityModel, civilPaidFn, Nat.min_eq_left h]
  · simp [priorityModel, finePaidFn, Nat.min_eq_left h]

theorem enough_for_both (f : PriorityFacts)
    (h : f.civilFen + f.fineFen ≤ f.assetsFen) :
    (priorityModel.expected f).1 = f.civilFen ∧
      (priorityModel.expected f).2 = f.fineFen := by
  have hc : f.civilFen ≤ f.assetsFen := Nat.le_trans (Nat.le_add_right _ _) h
  have hf : f.fineFen ≤ f.assetsFen - f.civilFen := by omega
  constructor
  · simp [priorityModel, civilPaidFn, Nat.min_eq_right hc]
  · simp [priorityModel, finePaidFn, Nat.min_eq_right hc, Nat.min_eq_right hf]

/-- 无论罚款罚金多少，民事赔偿不受其挤占。 -/
theorem civil_priority_independent_of_fine (f : PriorityFacts) (n : Nat) :
    (priorityModel.expected { f with fineFen := n }).1 =
      (priorityModel.expected f).1 := rfl

/-- 同时支付时，受偿总额不超过财产总额。 -/
theorem total_within_assets (f : PriorityFacts) :
    (priorityModel.expected f).1 + (priorityModel.expected f).2 ≤ f.assetsFen := by
  simp only [priorityModel, civilPaidFn, finePaidFn]
  by_cases hc : f.assetsFen ≤ f.civilFen
  · have hm : min f.assetsFen f.civilFen = f.assetsFen := Nat.min_eq_left hc
    rw [hm]
    simp
  · have hc' : f.civilFen ≤ f.assetsFen := Nat.le_of_not_le hc
    have hm : min f.assetsFen f.civilFen = f.civilFen := Nat.min_eq_right hc'
    rw [hm]
    have hle := Nat.min_le_right (f.assetsFen - f.civilFen) f.fineFen
    omega

end CnLaw.Semantics.ConsumerLiability
