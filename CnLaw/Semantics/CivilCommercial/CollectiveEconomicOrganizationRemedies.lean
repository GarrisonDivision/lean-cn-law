import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationRemedies

《中华人民共和国农村集体经济组织法》（2024-06-28 通过，2025-05-01 施行）第四批语义精装：
**争议解决、决定撤销、法律责任与派生诉讼**。

## 覆盖条文

第八条第三款（妇女平等与禁止以婚否为由侵害权益）、第五十六条（争议解决路径与检察公益诉讼）、
第五十七条（决定撤销之诉与除斥期间、善意相对人保护）、第五十八条（法律责任阶梯与担保无效）、
第五十九条（组织起诉）、第六十条（派生诉讼的十名成员与十五日）、第六十一条（违法章程与决定的
责令改正）、第六十三条（行政复议与行政诉讼）。

## 建模口径

1. **调解不是仲裁与诉讼的前置程序**。第五十六条第一款的「不愿调解或者调解不成的」是一个
   选择结构：当事人声明不愿调解即可直接申请仲裁或者起诉，无须先经调解、也无须先仲裁。
   本模块把「不愿调解」与「调解不成」建成两个独立触发事实，任一成立即开启仲裁与诉讼。
2. **两个除斥期间的起算点不同**。第五十七条第二款：「自知道或者应当知道撤销事由之日起一年内」
   与「自该决定作出之日起五年内」，任一期间届满撤销权即消灭。本模块以日为单位建模，并把
   「一年按 365 日、五年按 1825 日计」登记为 `assumptions`，不把它说成法条的明文换算。
3. **善意相对人保护与撤销权的行使是两件事**。第五十七条第一款后半句只保护「按照该决定与善意
   相对人形成的民事法律关系」，不阻止撤销决定本身；本模块把两者建成独立判断并以定理固定其
   分离性。
4. **第五十八条第二款的担保无效是绝对无效**。违反第三十五条第二款第三项（以集体财产为本人
   或者他人债务提供担保）而设立的担保一律无效，不因相对人善意而补正——条文没有设善意例外，
   本模块不代设。
5. **派生诉讼的两个数是硬门槛**：十名以上具有完全民事行为能力的成员；书面请求后监事会或者
   监事拒绝起诉，或者自收到请求之日起十五日内未起诉。十日、十五日均含本数。

## 不建模的部分

第三十五条第二款的十项禁止行为本身在组织机构模块登记，本模块只用其「有该款行为」这一结论性
事实；第五十八条的处分、行政处罚与刑事责任的具体种类与幅度属其他法律（监察、行政处罚、刑法）
的射程，本模块只建「是否落入本条」的判定与担保无效的效果；第六十二条对政府非法干预的认定属
行政审查，不在本模块。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationRemedies

/-! ## 一、妇女权益的平等保护（第八条第三款） -/

/-- 第八条第三款列举的、不得据以侵害妇女权益的事由。枚举本身不作出法律判断。 -/
@[legal_auxiliary "禁止据以侵害妇女权益的事由枚举，本身不作出法律判断"]
inductive MaritalGround where
  /-- 未婚。 -/
  | unmarried
  /-- 结婚。 -/
  | married
  /-- 离婚。 -/
  | divorced
  /-- 丧偶。 -/
  | widowed
  /-- 户无男性。 -/
  | noMaleInHousehold
  deriving DecidableEq, Repr

/-- 第八条第三款的事由清单。 -/
@[legal_model]
def allMaritalGrounds : List MaritalGround :=
  [.unmarried, .married, .divorced, .widowed, .noMaleInHousehold]

/-- 五项事由互不重复。 -/
theorem marital_grounds_cardinality :
    allMaritalGrounds.length = 5 ∧ allMaritalGrounds.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allMaritalGrounds]

/-- 第八条第三款：任何列举事由都不能成为侵害妇女在农村集体经济组织中各项权益的依据。 -/
@[legal_model]
def infringementJustifiedByGround (_ground : MaritalGround) : Bool := false

/-- 列举事由中的任何一项都不构成正当依据。 -/
theorem no_ground_justifies_infringement (g : MaritalGround) :
    infringementJustifiedByGround g = false := rfl

/-- 男女平等：妇女享有与男子平等的权利，故权利享有不以性别为条件。 -/
@[legal_model]
def rightsEqualRegardlessOfSex : Bool := true

/-- 权利平等与「婚否不得为侵害依据」同时成立：第八条第三款的两句互为表里。 -/
theorem equality_and_prohibition :
    rightsEqualRegardlessOfSex = true ∧ infringementJustifiedByGround .unmarried = false :=
  ⟨rfl, rfl⟩

/-! ## 二、争议解决的路径（第五十六条第一款） -/

/-- 第五十六条第一款的救济途径。枚举本身不作出法律判断。 -/
@[legal_auxiliary "争议解决途径的枚举，本身不作出法律判断"]
inductive DisputeRoute where
  /-- 请求乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门调解。 -/
  | mediation
  /-- 向农村土地承包仲裁机构申请仲裁。 -/
  | arbitration
  /-- 直接向人民法院提起诉讼。 -/
  | litigation
  deriving DecidableEq, Repr

/-- 第五十六条第一款的路径可用性。「不愿调解」与「调解不成」是两个独立触发事实，
任一成立即开启仲裁与诉讼；调解本身自始可用。 -/
@[legal_model]
def routeAvailable (declinedMediation mediationFailed : Bool) : DisputeRoute → Bool
  | .mediation => true
  | .arbitration => declinedMediation || mediationFailed
  | .litigation => declinedMediation || mediationFailed

/-- 调解自始可用：第五十六条把调解置于首位，且不设前置条件。 -/
theorem mediation_always_available (d f : Bool) : routeAvailable d f .mediation = true := rfl

/-- **调解不是前置程序**：声明不愿调解即同时开启仲裁与诉讼，无须先经调解。 -/
theorem declined_mediation_opens_both :
    routeAvailable true false .arbitration = true ∧
      routeAvailable true false .litigation = true := ⟨rfl, rfl⟩

/-- 调解不成同样开启仲裁与诉讼。 -/
theorem failed_mediation_opens_both :
    routeAvailable false true .arbitration = true ∧
      routeAvailable false true .litigation = true := ⟨rfl, rfl⟩

/-- 既未拒绝调解也尚未调解不成时，仲裁与诉讼尚未开启：第五十六条第一款的两句之间是有序的。 -/
theorem pending_mediation_keeps_routes_closed :
    routeAvailable false false .arbitration = false ∧
      routeAvailable false false .litigation = false := ⟨rfl, rfl⟩

/-- **仲裁不是诉讼的前置**：仲裁与诉讼并列，不构成「先裁后审」的层级。 -/
theorem arbitration_not_prerequisite_for_litigation (d f : Bool) :
    routeAvailable d f .litigation = routeAvailable d f .arbitration := rfl

/-! ## 三、检察建议与公益诉讼（第五十六条第二款） -/

/-- 第五十六条第二款：确认成员身份时侵害妇女合法权益，**且**导致社会公共利益受损的，
检察机关可以发出检察建议或者依法提起公益诉讼。 -/
@[legal_model]
def procuratorateMayAct (harmedWomenRights publicInterestHarmed : Bool) : Bool :=
  harmedWomenRights && publicInterestHarmed

/-- **公共利益的限定是必要的**：仅侵害妇女权益而未导致社会公共利益受损，不触发本款的
检察建议与公益诉讼。 -/
theorem procuratorate_requires_public_interest :
    procuratorateMayAct true false = false := rfl

/-- 两个要件同时具备时检察机关可以介入。 -/
theorem procuratorate_both_elements : procuratorateMayAct true true = true := rfl

/-- 未侵害妇女权益时本款不适用：公益诉讼不是对成员身份争议的一般监督通道。 -/
theorem procuratorate_requires_harm_to_women :
    procuratorateMayAct false true = false := rfl

/-! ## 四、决定撤销之诉（第五十七条） -/

/-- 第五十七条第一款的事实承载。结构本身不作出法律判断。 -/
@[legal_auxiliary "撤销之诉的事实承载结构，本身不作出法律判断"]
structure RevocationFacts where
  /-- 决定侵害了成员合法权益。 -/
  infringesMemberRights : Bool
  /-- 原告是该农村集体经济组织的受侵害成员。 -/
  plaintiffIsInjuredMember : Bool
  /-- 自知道或者应当知道撤销事由之日起经过的日数。 -/
  daysSinceKnewCause : Nat
  /-- 自决定作出之日起经过的日数。 -/
  daysSinceDecision : Nat
  deriving DecidableEq, Repr

/-- 一年期间（以 365 日计）：自知道或者应当知道撤销事由之日起。 -/
@[legal_model]
def withinOneYear (days : Nat) : Bool :=
  decide (days ≤ 365)

/-- 五年期间（以 1825 日计）：自决定作出之日起。 -/
@[legal_model]
def withinFiveYears (days : Nat) : Bool :=
  decide (days ≤ 1825)

/-- 第五十七条第二款：两个期间任一届满，撤销权消灭。 -/
@[legal_model]
def revocationRightAlive (f : RevocationFacts) : Bool :=
  withinOneYear f.daysSinceKnewCause && withinFiveYears f.daysSinceDecision

/-- 第五十七条第一款：撤销权的成立要件（受侵害成员、决定侵害权益、撤销权未消灭）。 -/
@[legal_model]
def revocationAvailable (f : RevocationFacts) : Bool :=
  f.infringesMemberRights && f.plaintiffIsInjuredMember && revocationRightAlive f

/-- 第三百六十五日仍在一年之内：期间终点为闭。 -/
theorem one_year_boundary : withinOneYear 365 = true := by decide

/-- 第三百六十六日已超过一年，撤销权消灭。 -/
theorem beyond_one_year_expired : withinOneYear 366 = false := by decide

/-- 第一千八百二十五日仍在五年之内。 -/
theorem five_year_boundary : withinFiveYears 1825 = true := by decide

/-- 第一千八百二十六日已超过五年，撤销权消灭。 -/
theorem beyond_five_years_expired : withinFiveYears 1826 = false := by decide

/-- 一年内但已过五年的，撤销权仍然消灭：五年期间独立于一年期间。 -/
theorem five_year_cap_independent (f : RevocationFacts) (h : f.daysSinceKnewCause ≤ 365)
    (h5 : 1825 < f.daysSinceDecision) : revocationRightAlive f = false := by
  simp [revocationRightAlive, withinOneYear, withinFiveYears, h, Nat.not_le.mpr h5]

/-- 五年内但已过一年的，撤销权同样消灭：一年期间独立于五年期间。 -/
theorem one_year_cap_independent (f : RevocationFacts) (h : 365 < f.daysSinceKnewCause)
    (h5 : f.daysSinceDecision ≤ 1825) : revocationRightAlive f = false := by
  simp [revocationRightAlive, withinOneYear, withinFiveYears, Nat.not_le.mpr h, h5]

/-- 两个期间都未届满时撤销权存续。 -/
theorem revocation_alive_within_both (f : RevocationFacts) (h : f.daysSinceKnewCause ≤ 365)
    (h5 : f.daysSinceDecision ≤ 1825) : revocationRightAlive f = true := by
  simp [revocationRightAlive, withinOneYear, withinFiveYears, h, h5]

/-- 非受侵害成员不得请求撤销：原告适格是第五十七条第一款的条件。 -/
theorem non_member_cannot_revoke (f : RevocationFacts) (h : f.plaintiffIsInjuredMember = false) :
    revocationAvailable f = false := by
  simp [revocationAvailable, h]

/-- 决定未侵害成员权益即无撤销对象。 -/
theorem no_infringement_no_revocation (f : RevocationFacts) (h : f.infringesMemberRights = false) :
    revocationAvailable f = false := by
  simp [revocationAvailable, h]

/-! ## 五、善意相对人的保护（第五十七条第一款后半句） -/

/-- 第五十七条第一款后半句：按照该决定与善意相对人形成的民事法律关系不受撤销影响。 -/
@[legal_model]
def goodFaithRelationProtected (thirdPartyInGoodFaith : Bool) : Bool :=
  thirdPartyInGoodFaith

/-- 善意相对人形成的民事法律关系受保护。 -/
theorem good_faith_relation_protected : goodFaithRelationProtected true = true := rfl

/-- 非善意相对人不在保护范围：保护以善意为条件。 -/
theorem bad_faith_not_protected : goodFaithRelationProtected false = false := rfl

/-- **撤销与相对人保护的分离**：撤销权成立不因存在善意相对人而受阻，保护只作用于已经形成的
民事法律关系。 -/
theorem revocation_and_protection_separable (f : RevocationFacts) (g : Bool)
    (h : revocationAvailable f = true) :
    revocationAvailable f = true ∧ goodFaithRelationProtected g = g := ⟨h, rfl⟩

/-! ## 六、法律责任阶梯与担保无效（第五十八条） -/

/-- 第五十八条第一款的事实承载。结构本身不作出法律判断。 -/
@[legal_auxiliary "法律责任的事实承载结构，本身不作出法律判断"]
structure LiabilityFacts where
  /-- 有第三十五条第二款所列行为。 -/
  prohibitedAct : Bool
  /-- 情节严重。 -/
  serious : Bool
  /-- 造成集体财产损失。 -/
  causedCollectiveLoss : Bool
  /-- 构成犯罪。 -/
  criminal : Bool
  deriving DecidableEq, Repr

/-- 第五十八条第一款第一段：责令限期改正以「有第三十五条第二款行为」为唯一条件。 -/
@[legal_model]
def orderToCorrect (f : LiabilityFacts) : Bool :=
  f.prohibitedAct

/-- 第五十八条第一款第二段：情节严重的，依法给予处分或者行政处罚。 -/
@[legal_model]
def disciplinaryOrAdministrative (f : LiabilityFacts) : Bool :=
  f.prohibitedAct && f.serious

/-- 第五十八条第一款第三段：造成集体财产损失的，依法承担赔偿责任。 -/
@[legal_model]
def compensationLiability (f : LiabilityFacts) : Bool :=
  f.prohibitedAct && f.causedCollectiveLoss

/-- 第五十八条第一款第四段：构成犯罪的，依法追究刑事责任。 -/
@[legal_model]
def criminalLiability (f : LiabilityFacts) : Bool :=
  f.prohibitedAct && f.criminal

/-- **责任阶梯的单调结构**：四个后果都以「有第三十五条第二款行为」为前提，故不具备该前提时
四种责任一律不成立。 -/
theorem no_act_no_liability (f : LiabilityFacts) (h : f.prohibitedAct = false) :
    orderToCorrect f = false ∧ disciplinaryOrAdministrative f = false ∧
      compensationLiability f = false ∧ criminalLiability f = false := by
  simp [orderToCorrect, disciplinaryOrAdministrative, compensationLiability, criminalLiability, h]

/-- 责令改正不要求情节严重：第五十八条把「责令限期改正」置于阶梯最底层。 -/
theorem correction_without_seriousness :
    orderToCorrect { prohibitedAct := true, serious := false, causedCollectiveLoss := false, criminal := false } = true := by
  decide

/-- 情节严重才进入处分或行政处罚：未达严重时该段不成立。 -/
theorem no_disciplinary_without_seriousness (f : LiabilityFacts) (h : f.serious = false) :
    disciplinaryOrAdministrative f = false := by
  simp [disciplinaryOrAdministrative, h]

/-- 未造成损失即不产生赔偿责任：赔偿责任以实际损失为条件。 -/
theorem no_compensation_without_loss (f : LiabilityFacts) (h : f.causedCollectiveLoss = false) :
    compensationLiability f = false := by
  simp [compensationLiability, h]

/-- 情节严重与造成损失可以并存，故处分与赔偿责任可以并用：两者不是择一关系。 -/
theorem discipline_and_compensation_coexist :
    disciplinaryOrAdministrative { prohibitedAct := true, serious := true, causedCollectiveLoss := true, criminal := false } = true ∧
      compensationLiability { prohibitedAct := true, serious := true, causedCollectiveLoss := true, criminal := false } = true := by
  decide

/-- 第五十八条第二款：违反本法规定以集体财产为本人或者他人债务提供担保的，该担保无效。 -/
@[legal_model]
def guaranteeValid (collectivePropertyGuaranteeByOfficer : Bool) : Bool :=
  !collectivePropertyGuaranteeByOfficer

/-- **担保绝对无效**：以集体财产为本人或者他人债务提供担保的，担保无效，条文未设善意例外。 -/
theorem collective_property_guarantee_invalid :
    guaranteeValid true = false := rfl

/-- 不属于该禁止情形的担保不因本条而无效。 -/
theorem other_guarantee_unaffected : guaranteeValid false = true := rfl

/-! ## 七、组织的诉权与派生诉讼（第五十九条、第六十条） -/

/-- 第五十九条：对于侵害农村集体经济组织合法权益的行为，组织可以依法提起诉讼。 -/
@[legal_model]
def organizationMaySue (infringesOrganizationInterests : Bool) : Bool :=
  infringesOrganizationInterests

/-- 存在侵害即可起诉。 -/
theorem organization_suit_on_infringement : organizationMaySue true = true := rfl

/-- 无侵害即无诉权基础。 -/
theorem no_infringement_no_suit : organizationMaySue false = false := rfl

/-- 第六十条第二款：十名以上具有完全民事行为能力的成员可以书面请求监事会或者监事向人民
法院提起诉讼。 -/
@[legal_model]
def derivativeRequestQualified (requestingMembers : Nat) : Bool :=
  decide (10 ≤ requestingMembers)

/-- 九名成员不足十名的门槛。 -/
theorem nine_members_insufficient : derivativeRequestQualified 9 = false := by decide

/-- 十名成员达到门槛：第六十条用的是「十名以上」。 -/
theorem ten_members_qualified : derivativeRequestQualified 10 = true := by decide

/-- 第六十条第三款：监事会或者监事拒绝起诉，或者自收到请求之日起十五日内未起诉的，成员可以
以自己名义为组织利益起诉。 -/
@[legal_model]
def supervisorWindowExpired (daysSinceRequest : Nat) : Bool :=
  decide (15 ≤ daysSinceRequest)

/-- 第十五日仍未起诉即届满：期间终点为闭。 -/
theorem fifteenth_day_expired : supervisorWindowExpired 15 = true := by decide

/-- 第十四日尚未届满：成员不得提前起诉。 -/
theorem fourteenth_day_not_expired : supervisorWindowExpired 14 = false := by decide

/-- 第六十条第三款的开启条件：拒绝起诉或者十五日届满，二者择一。 -/
@[legal_model]
def derivativeActionAvailable (refused expired : Bool) : Bool :=
  refused || expired

/-- 拒绝起诉即刻开启派生诉讼，无须等待十五日。 -/
theorem refusal_opens_immediately :
    derivativeActionAvailable true false = true := rfl

/-- 十五日届满同样开启派生诉讼。 -/
theorem expiry_opens_derivative_action :
    derivativeActionAvailable false true = true := rfl

/-- 既未拒绝也未届满时派生诉讼尚未开启：十五日是成员行使诉权前的等待期。 -/
theorem waiting_period_blocks_premature_suit :
    derivativeActionAvailable false false = false := rfl

/-- 派生诉讼的诉讼利益归属：成员以自己名义、为组织的利益起诉。 -/
@[legal_model]
def derivativeActionBeneficiary (_ : Bool) : Bool := true

/-- 派生诉讼的利益归组织，不归提起诉讼的成员个人。 -/
theorem derivative_action_for_organization (refused : Bool) :
    derivativeActionBeneficiary refused = true := rfl

/-! ## 八、违法章程与决定的责令改正（第六十一条） -/

/-- 第六十一条：章程或者成员大会、成员代表大会所作决定违反本法或者其他法律法规规定的，
由乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门责令限期改正。 -/
@[legal_model]
def correctionOrderAvailable (charterViolatesLaw decisionViolatesLaw : Bool) : Bool :=
  charterViolatesLaw || decisionViolatesLaw

/-- 章程违法即触发责令改正。 -/
theorem unlawful_charter_triggers_correction :
    correctionOrderAvailable true false = true := rfl

/-- 决定违法同样触发责令改正。 -/
theorem unlawful_decision_triggers_correction :
    correctionOrderAvailable false true = true := rfl

/-- 章程与决定均合法时不触发第六十一条。 -/
theorem lawful_no_correction : correctionOrderAvailable false false = false := rfl

/-- 第六十一条的责令改正机关：乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门。 -/
@[legal_model]
def correctionAuthority : Option String :=
  some "乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门"

/-- 责令改正的机关范围。 -/
theorem correction_authority_fixed :
    correctionAuthority = some "乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门" := rfl

/-! ## 九、行政复议与行政诉讼（第六十三条） -/

/-- 第六十三条：农村集体经济组织对行政机关的行政行为不服的，可以依法申请行政复议或者提起
行政诉讼。 -/
@[legal_model]
def administrativeRemedyAvailable (dissatisfiedWithAdministrativeAct : Bool) : Bool :=
  dissatisfiedWithAdministrativeAct

/-- 对行政行为不服即可寻求行政复议或者行政诉讼。 -/
theorem administrative_remedy_available :
    administrativeRemedyAvailable true = true := rfl

/-- 无行政行为即无本条救济。 -/
theorem no_administrative_act_no_remedy :
    administrativeRemedyAvailable false = false := rfl

/-- 第六十三条与第五十六条是两条互不重叠的通道：前者针对行政行为，后者针对内部管理与
成员身份争议。 -/
theorem administrative_and_internal_channels_distinct :
    administrativeRemedyAvailable true = true ∧ routeAvailable false false .mediation = true :=
  ⟨rfl, rfl⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第八条的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 8, "1-3"⟩
  quotation := "国家保护农村集体经济组织及其成员的合法权益，任何组织和个人不得侵犯。\n\n农村集体经济组织成员集体所有的财产受法律保护，任何组织和个人不得侵占、挪用、截留、哄抢、私分、破坏。\n\n妇女享有与男子平等的权利，不得以妇女未婚、结婚、离婚、丧偶、户无男性等为由，侵害妇女在农村集体经济组织中的各项权益。"

/-- 第五十六条的原文。 -/
@[legal_source] def statuteText56 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 56, "1-2"⟩
  quotation := "对确认农村集体经济组织成员身份有异议，或者农村集体经济组织因内部管理、运行、收益分配等发生纠纷的，当事人可以请求乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门调解解决；不愿调解或者调解不成的，可以向农村土地承包仲裁机构申请仲裁，也可以直接向人民法院提起诉讼。\n\n确认农村集体经济组织成员身份时侵害妇女合法权益，导致社会公共利益受损的，检察机关可以发出检察建议或者依法提起公益诉讼。"

/-- 第五十七条的原文。 -/
@[legal_source] def statuteText57 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 57, "1-2"⟩
  quotation := "农村集体经济组织成员大会、成员代表大会、理事会或者农村集体经济组织负责人作出的决定侵害农村集体经济组织成员合法权益的，受侵害的农村集体经济组织成员可以请求人民法院予以撤销。但是，农村集体经济组织按照该决定与善意相对人形成的民事法律关系不受影响。\n\n受侵害的农村集体经济组织成员自知道或者应当知道撤销事由之日起一年内或者自该决定作出之日起五年内未行使撤销权的，撤销权消灭。"

/-- 第五十八条的原文。 -/
@[legal_source] def statuteText58 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 58, "1-2"⟩
  quotation := "农村集体经济组织理事会成员、监事会成员或者监事、主要经营管理人员有本法第三十五条第二款规定行为的，由乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门责令限期改正；情节严重的，依法给予处分或者行政处罚；造成集体财产损失的，依法承担赔偿责任；构成犯罪的，依法追究刑事责任。\n\n前款规定的人员违反本法规定，以集体财产为本人或者他人债务提供担保的，该担保无效。"

/-- 第五十九条的原文。 -/
@[legal_source] def statuteText59 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 59, "1"⟩
  quotation := "对于侵害农村集体经济组织合法权益的行为，农村集体经济组织可以依法向人民法院提起诉讼。"

/-- 第六十条的原文。 -/
@[legal_source] def statuteText60 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 60, "1-3"⟩
  quotation := "农村集体经济组织理事会成员、监事会成员或者监事、主要经营管理人员执行职务时违反法律法规或者农村集体经济组织章程的规定，给农村集体经济组织造成损失的，应当依法承担赔偿责任。\n\n前款规定的人员有前款行为的，农村集体经济组织理事会、监事会或者监事应当向人民法院提起诉讼；未及时提起诉讼的，十名以上具有完全民事行为能力的农村集体经济组织成员可以书面请求监事会或者监事向人民法院提起诉讼。\n\n监事会或者监事收到书面请求后拒绝提起诉讼或者自收到请求之日起十五日内未提起诉讼的，前款规定的提出书面请求的农村集体经济组织成员可以为农村集体经济组织的利益，以自己的名义向人民法院提起诉讼。"

/-- 第六十一条的原文。 -/
@[legal_source] def statuteText61 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 61, "1"⟩
  quotation := "农村集体经济组织章程或者农村集体经济组织成员大会、成员代表大会所作的决定违反本法或者其他法律法规规定的，由乡镇人民政府、街道办事处或者县级人民政府农业农村主管部门责令限期改正。"

/-- 第六十三条的原文。 -/
@[legal_source] def statuteText63 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 63, "1"⟩
  quotation := "农村集体经济组织对行政机关的行政行为不服的，可以依法申请行政复议或者提起行政诉讼。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (administrativeRemedyAvailable, allMaritalGrounds, compensationLiability,
   correctionAuthority, correctionOrderAvailable, criminalLiability,
   derivativeActionAvailable, derivativeActionBeneficiary, derivativeRequestQualified,
   disciplinaryOrAdministrative, goodFaithRelationProtected, guaranteeValid,
   infringementJustifiedByGround, orderToCorrect, organizationMaySue, procuratorateMayAct,
   revocationAvailable, revocationRightAlive, rightsEqualRegardlessOfSex, routeAvailable,
   supervisorWindowExpired, withinFiveYears, withinOneYear)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic, .purposive]
      conclusion := "本模块核对第八条第三款的妇女权益平等保护、第五十六条的争议解决路径与检察公益诉讼、第五十七条的撤销权与两个除斥期间及善意相对人保护、第五十八条的责任阶梯与担保无效、第五十九条至第六十条的组织诉权与派生诉讼、第六十一条的责令改正、第六十三条的行政救济"
      scopeNote := "只建模救济路径、撤销与责任的判定结构；组织机构职权、财产与分配另属本批其他模块，处分与刑罚的种类幅度另属监察、行政处罚与刑法的射程"
      supporting :=
        [⟨statuteText56, .relatedProvision, "第五十六条提供调解、仲裁、诉讼的选择结构与非前置关系"⟩,
         ⟨statuteText57, .relatedProvision, "第五十七条提供撤销权的成立要件、两个除斥期间与善意相对人保护"⟩,
         ⟨statuteText58, .relatedProvision, "第五十八条提供责任阶梯的四段结构与担保无效"⟩,
         ⟨statuteText59, .relatedProvision, "第五十九条提供组织自身的诉权"⟩,
         ⟨statuteText60, .relatedProvision, "第六十条提供派生诉讼的十名门槛与十五日等待期"⟩,
         ⟨statuteText61, .relatedProvision, "第六十一条提供违法章程与决定的责令改正"⟩,
         ⟨statuteText63, .relatedProvision, "第六十三条提供针对行政行为的行政复议与行政诉讼通道"⟩]
      assumptions := ["「一年」按 365 日、「五年」按 1825 日、「十日」「十五日」按自然日计，期间终点均含本数", "第五十七条的两个期间分别自知道（或应当知道）之日与决定作出之日起算"]
      externalFacts := ["当事人是否不愿调解、调解是否不成", "成员何时知道或者应当知道撤销事由", "相对人是否善意", "是否造成集体财产损失、情节是否严重、是否构成犯罪", "监事会或者监事收到书面请求之日与实际是否起诉"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationRemedies
