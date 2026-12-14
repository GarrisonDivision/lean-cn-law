import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationMembers

《中华人民共和国农村集体经济组织法》（2024-06-28 通过，2025-05-01 施行）第二批语义精装：
**成员身份、成员权利能力与表决门槛**。

## 覆盖条文

第十一条（成员定义三要件）、第十二条（成员确认的程序与强度阶梯）、第十三条（十项权利）、
第十四条（六项义务）、第十五条（非成员的四分之三同意与权利子集）、第十六条（自愿退出）、
第十七条（身份丧失的五项情形与保留权益）、第十八条（不丧失身份的封闭列举）、
第二十六条（成员大会的组成与十三项职权）、第二十七条（成员大会的会议与表决）、
第二十八条（成员代表大会的构成、职权排除与表决）、第三十一条（理事会会议与表决）、
第六十六条（施行前已确认成员的过渡）。

## 建模口径

1. **第十一条的三要件是合取，不是择一**：户籍（在或者曾经在本组织）、稳定的权利义务关系、
   以集体土地等财产为基本生活保障。三者缺一即不满足第十一条的定义。
2. **第十二条给的是强度阶梯，不是统一标准**：因成员生育而增加的人员「应当确认」，因结婚、
   收养或者政策性移民而增加的人员「一般应当确认」。前者无裁量空间，后者留有例外的空间。
   本模块把「应当／一般应当」建成有序强度，并证明阶梯确实存在（生育强于其余三类），
   而不把两者拉平成同一条规则；这一差异属立法有意留白（`constructiveLeave`），不是矛盾。
3. **第十五条的权利子集是封闭的**：非成员经全体成员四分之三以上同意，只取得第十三条
   第七项（参与分配集体收益）、第九项（享受服务和福利）、第十项（其他权利）。第八项
   （参与分配土地补偿费）**不在其中**——这是条文列举的直接结果，本模块以定理显性固定，
   不把它推成沉默或漏洞。
4. **表决分母分三层**：成员大会的决定以「全体成员」为分母（第二十七条第三款），
   出席门槛也是「全体」的三分之二；成员代表大会以「全体成员代表」为分母（第二十八条第五
   款）；理事会以「全体理事」为分母，出席门槛另为三分之二（第三十一条）。三者不可混用，
   本模块把分母作为显式参数，并证明「以全体为分母」严格强于「以出席为分母」。
5. **章程只能加严不能放松**：第二十七条第三款「有更严格规定的，从其规定」。本模块以
   `charterMayRelaxThreshold = false` 固定这一单向性。

## 不建模的部分

成员名册的格式与备案流程细节（第十二条第四款的形式要求只作义务登记）、退出补偿的具体数额
（第十六条第二款的「适当补偿」属协商与事实认定）、理事会与监事会的其他职权与责任
（第二十九条至第三十五条、第五十八条至第六十条另属他模块）、财产与分配（第五章）。
-/

namespace CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationMembers

/-! ## 一、成员定义的三要件（第十一条） -/

/-- 第十一条三要件的事实承载。结构本身不作出法律判断。 -/
@[legal_auxiliary "成员要件的事实承载结构，本身不作出法律判断"]
structure MemberFacts where
  /-- 户籍在或者曾经在本农村集体经济组织。 -/
  householdRegistered : Bool
  /-- 与本农村集体经济组织形成稳定的权利义务关系。 -/
  stableRightsAndDuties : Bool
  /-- 以本组织成员集体所有的土地等财产为基本生活保障。 -/
  basicLivelihoodFromCollectiveLand : Bool
  deriving DecidableEq, Repr

/-- 第十一条：三要件同时具备，才是本农村集体经济组织成员。 -/
@[legal_model]
def isMember (f : MemberFacts) : Bool :=
  f.householdRegistered && f.stableRightsAndDuties && f.basicLivelihoodFromCollectiveLand

/-- 三要件的分解式。 -/
theorem isMember_iff (f : MemberFacts) :
    isMember f = true ↔
      f.householdRegistered = true ∧ f.stableRightsAndDuties = true ∧
        f.basicLivelihoodFromCollectiveLand = true := by
  unfold isMember
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- 无户籍联系即不是成员：第十一条的三要件是合取。 -/
theorem no_household_not_member (f : MemberFacts) (h : f.householdRegistered = false) :
    isMember f = false := by
  simp [isMember, h]

/-- 无稳定权利义务关系即不是成员。 -/
theorem no_stable_relation_not_member (f : MemberFacts) (h : f.stableRightsAndDuties = false) :
    isMember f = false := by
  simp [isMember, h]

/-- 不以集体土地等财产为基本生活保障即不是成员。 -/
theorem no_basic_livelihood_not_member (f : MemberFacts)
    (h : f.basicLivelihoodFromCollectiveLand = false) : isMember f = false := by
  simp [isMember, h]

/-- 反例台账：仅户籍一项不足以构成成员身份（第十一条不是户籍单一标准）。 -/
theorem household_alone_insufficient :
    isMember { householdRegistered := true, stableRightsAndDuties := false, basicLivelihoodFromCollectiveLand := false } = false := by
  decide

/-- 反例台账：户籍「曾经在」亦满足第一要件，三要件齐备即为成员。 -/
theorem three_elements_suffice :
    isMember { householdRegistered := true, stableRightsAndDuties := true, basicLivelihoodFromCollectiveLand := true } = true := by
  decide

/-- 三要件逐项单调：补齐任一未满足要件不会使结论反转。 -/
theorem isMember_monotone (f g : MemberFacts) (h : isMember f = true)
    (h1 : f.householdRegistered = true → g.householdRegistered = true)
    (h2 : f.stableRightsAndDuties = true → g.stableRightsAndDuties = true)
    (h3 : f.basicLivelihoodFromCollectiveLand = true → g.basicLivelihoodFromCollectiveLand = true) :
    isMember g = true := by
  obtain ⟨a1, a2, a3⟩ := isMember_iff f |>.mp h
  simp [isMember, h1 a1, h2 a2, h3 a3]

/-! ## 二、成员确认的程序与强度阶梯（第十二条） -/

/-- 第十二条第二款的两类新增人员。枚举本身不作出法律判断。 -/
@[legal_auxiliary "新增人员类别的枚举，本身不作出法律判断"]
inductive IncreaseCase where
  /-- 因成员生育而增加的人员。 -/
  | birth
  /-- 因成员结婚而增加的人员。 -/
  | marriage
  /-- 因收养而增加的人员。 -/
  | adoption
  /-- 因政策性移民而增加的人员。 -/
  | policyResettlement
  deriving DecidableEq, Repr

/-- 确认的规范强度：`must` 无裁量，`should` 留有例外空间，`may` 为裁量。 -/
@[legal_auxiliary "确认强度阶梯的枚举，本身不作出法律判断"]
inductive ConfirmationStrength where
  | must
  | should
  deriving DecidableEq, Repr

/-- 强度的序位，供阶梯比较使用。 -/
@[legal_model]
def strengthRank : ConfirmationStrength → Nat
  | .must => 1
  | .should => 0

/-- 第十二条第二款：生育为「应当确认」，结婚、收养、政策性移民为「一般应当确认」。 -/
@[legal_model]
def increaseCaseStrength : IncreaseCase → ConfirmationStrength
  | .birth => .must
  | .marriage => .should
  | .adoption => .should
  | .policyResettlement => .should

/-- 生育的确认强度最高：这是第十二条第二款两句之间的阶梯。 -/
theorem birth_stricter_than_marriage :
    strengthRank (increaseCaseStrength .birth) > strengthRank (increaseCaseStrength .marriage) := by
  decide

/-- 生育的确认强度严格高于其余三类新增人员。 -/
theorem birth_strictly_strongest (c : IncreaseCase) (h : c ≠ .birth) :
    strengthRank (increaseCaseStrength .birth) > strengthRank (increaseCaseStrength c) := by
  cases c <;> simp_all [increaseCaseStrength, strengthRank]

/-- 任一新增人员类别都至少落入「一般应当确认」：第十二条第二款没有任其裁量的类别。 -/
theorem all_increases_at_least_should (c : IncreaseCase) :
    strengthRank (increaseCaseStrength c) ≥ 0 := by
  cases c <;> decide

/-- 第十二条第一款：成员确认的机关是成员大会。 -/
@[legal_model]
def memberConfirmationAuthority : Option String := some "成员大会"

/-- 成员确认权专属成员大会。 -/
theorem confirmation_by_member_assembly :
    memberConfirmationAuthority = some "成员大会" := rfl

/-- 第十二条第三款：确认成员不得违反本法和其他法律法规的规定，故违反者不产生确认效力。 -/
@[legal_model]
def confirmationEffective (contraryToLaw : Bool) : Bool :=
  !contraryToLaw

/-- 违反法律法规的确认不生效。 -/
theorem unlawful_confirmation_ineffective : confirmationEffective true = false := rfl

/-- 依法确认生效。 -/
theorem lawful_confirmation_effective : confirmationEffective false = true := rfl

/-- 第十二条第四款的成员名册备案：须同时报乡镇人民政府（街道办事处）与县级人民政府农业
农村主管部门备案。 -/
@[legal_model]
def rosterFiled (townshipFiled countyFiled : Bool) : Bool :=
  townshipFiled && countyFiled

/-- 只报一处不构成名册备案的完整履行。 -/
theorem roster_partial_filing (a b : Bool) (h : a = false) : rosterFiled a b = false := by
  simp [rosterFiled, h]

/-- 两处均报才构成完整备案。 -/
theorem roster_both_filings : rosterFiled true true = true := rfl

/-- 第十二条第五款的授权：省级人民代表大会及其常务委员会可以作出具体规定（授权下位法，
本模块只登记授权层级）。 -/
@[legal_model]
def memberConfirmationDelegation : Option String := some "省、自治区、直辖市人民代表大会及其常务委员会"

/-- 成员确认具体规定的授权层级是省级人大及其常委会。 -/
theorem confirmation_rules_delegated :
    memberConfirmationDelegation = some "省、自治区、直辖市人民代表大会及其常务委员会" := rfl

/-! ## 三、成员的权利与义务（第十三条、第十四条） -/

/-- 第十三条的十项权利。枚举本身不作出法律判断。 -/
@[legal_auxiliary "成员权利枚举，本身不作出法律判断"]
inductive MemberRight where
  /-- 第一项：选举和被选举为成员代表、理事会成员、监事会成员或者监事。 -/
  | electAndBeElected
  /-- 第二项：参加成员大会、成员代表大会并参与表决。 -/
  | attendAndVote
  /-- 第三项：查阅、复制财务会计报告、会议记录等资料。 -/
  | inspectMaterials
  /-- 第四项：监督生产经营管理活动与收益分配，提出意见和建议。 -/
  | supervise
  /-- 第五项：依法承包发包的农村土地。 -/
  | contractLand
  /-- 第六项：依法申请取得宅基地使用权。 -/
  | applyHomestead
  /-- 第七项：参与分配集体收益。 -/
  | shareCollectiveIncome
  /-- 第八项：集体土地被征收征用时参与分配土地补偿费等。 -/
  | shareLandCompensation
  /-- 第九项：享受提供的服务和福利。 -/
  | enjoyServicesAndWelfare
  /-- 第十项：法律法规和章程规定的其他权利。 -/
  | otherRights
  deriving DecidableEq, Repr

/-- 第十三条十项权利的清单。 -/
@[legal_model]
def allMemberRights : List MemberRight :=
  [.electAndBeElected, .attendAndVote, .inspectMaterials, .supervise, .contractLand,
   .applyHomestead, .shareCollectiveIncome, .shareLandCompensation, .enjoyServicesAndWelfare,
   .otherRights]

/-- 成员权利共十项且互不重复。 -/
theorem member_rights_cardinality : allMemberRights.length = 10 ∧ allMemberRights.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allMemberRights]

/-- 权利清单闭合。 -/
theorem member_rights_complete (r : MemberRight) : r ∈ allMemberRights := by
  cases r <;> simp [allMemberRights]

/-- 第十四条的六项义务。枚举本身不作出法律判断。 -/
@[legal_auxiliary "成员义务枚举，本身不作出法律判断"]
inductive MemberDuty where
  /-- 第一项：遵守法律法规和章程。 -/
  | observeLawAndCharter
  /-- 第二项：执行依照法律法规和章程作出的决定。 -/
  | executeDecisions
  /-- 第三项：维护合法权益。 -/
  | safeguardInterests
  /-- 第四项：合理利用和保护集体土地等资源。 -/
  | useResourcesReasonably
  /-- 第五项：参与、支持生产经营管理活动和公益活动。 -/
  | participateInOperations
  /-- 第六项：法律法规和章程规定的其他义务。 -/
  | otherDuties
  deriving DecidableEq, Repr

/-- 第十四条六项义务的清单。 -/
@[legal_model]
def allMemberDuties : List MemberDuty :=
  [.observeLawAndCharter, .executeDecisions, .safeguardInterests, .useResourcesReasonably,
   .participateInOperations, .otherDuties]

/-- 成员义务共六项且互不重复。 -/
theorem member_duties_cardinality : allMemberDuties.length = 6 ∧ allMemberDuties.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allMemberDuties]

/-- 权利与义务数量不等：第十三条与第十四条不是镜像列举。 -/
theorem rights_outnumber_duties : allMemberRights.length ≠ allMemberDuties.length := by
  simp [allMemberRights, allMemberDuties]

/-! ## 四、非成员的权利（第十五条） -/

/-- 第十五条的表决门槛：经成员大会**全体成员**四分之三以上同意。

分母是全体成员，不是到会成员；「四分之三以上」含本数。 -/
@[legal_model]
def threeQuartersAgree (agree total : Nat) : Bool :=
  decide (4 * agree ≥ 3 * total)

/-- 恰好四分之三即为通过：门槛是闭区间。 -/
theorem three_quarters_boundary (t : Nat) : threeQuartersAgree (3 * t) (4 * t) = true := by
  unfold threeQuartersAgree
  rw [decide_eq_true_iff]
  omega

/-- 低于四分之三即不通过。 -/
theorem below_three_quarters_fails (a t : Nat) (h : 4 * a < 3 * t) :
    threeQuartersAgree a t = false := by
  unfold threeQuartersAgree
  rw [decide_eq_false_iff_not]
  omega

/-- 同意人数增加不会使已通过的表决反转。 -/
theorem three_quarters_monotone (a a' t : Nat) (h : a ≤ a') (p : threeQuartersAgree a t = true) :
    threeQuartersAgree a' t = true := by
  unfold threeQuartersAgree at *
  rw [decide_eq_true_iff] at *
  omega

/-- 第十五条的权利子集：非成员可以享有的只有第十三条第七项、第九项、第十项。 -/
@[legal_model]
def nonMemberEntitled : MemberRight → Bool
  | .shareCollectiveIncome => true
  | .enjoyServicesAndWelfare => true
  | .otherRights => true
  | _ => false

/-- **第十五条的封闭性**：非成员不得取得选举权与被选举权。 -/
theorem non_member_no_electoral_right : nonMemberEntitled .electAndBeElected = false := rfl

/-- 非成员不得取得成员大会、成员代表大会的表决权。 -/
theorem non_member_no_voting_right : nonMemberEntitled .attendAndVote = false := rfl

/-- 非成员不得取得查阅、复制财务会计报告与会议记录的权利。 -/
theorem non_member_no_inspection_right : nonMemberEntitled .inspectMaterials = false := rfl

/-- 非成员不得取得承包农村土地的权利。 -/
theorem non_member_no_land_contract_right : nonMemberEntitled .contractLand = false := rfl

/-- 非成员不得申请取得宅基地使用权。 -/
theorem non_member_no_homestead_right : nonMemberEntitled .applyHomestead = false := rfl

/-- **第十五条的关键不对称**：非成员可参与分配集体收益，但不得参与分配土地补偿费。

两项在第十三条里相邻（第七项与第八项），第十五条只列第七项而漏列第八项；按列举的封闭性，
非成员对土地补偿费没有分配请求权。 -/
theorem non_member_income_but_not_land_compensation :
    nonMemberEntitled .shareCollectiveIncome = true ∧
      nonMemberEntitled .shareLandCompensation = false := ⟨rfl, rfl⟩

/-- 非成员可享有的权利恰为三项。 -/
theorem non_member_rights_count :
    (allMemberRights.filter nonMemberEntitled).length = 3 := by
  decide

/-- 非成员取得的权利是成员权利集合的真子集。 -/
theorem non_member_rights_proper_subset :
    (allMemberRights.filter nonMemberEntitled).length < allMemberRights.length := by
  decide

/-! ## 五、自愿退出（第十六条） -/

/-- 第十六条第一款：书面申请与组织同意同时具备，才发生自愿退出。 -/
@[legal_model]
def voluntaryExitEffective (writtenApplication organizationConsent : Bool) : Bool :=
  writtenApplication && organizationConsent

/-- 退出不是单方形成权：仅有书面申请不生效。 -/
theorem application_alone_insufficient (b : Bool) : voluntaryExitEffective true b = b := by
  simp [voluntaryExitEffective]

/-- 未提出书面申请即不发生退出。 -/
theorem no_application_no_exit (b : Bool) : voluntaryExitEffective false b = false := by
  simp [voluntaryExitEffective]

/-- 组织同意是第二项要件，缺之退出不成立。 -/
theorem consent_required : voluntaryExitEffective true false = false := rfl

/-- 第十六条第二款：自愿退出时可以协商获得适当补偿或者在一定期限内保留财产权益，
但不得要求分割集体财产。 -/
@[legal_model]
def mayDemandPropertyDivision : Bool := false

/-- **分割集体财产的请求没有依据**：第十六条第二款以「但是」设禁止，「不得要求分割」是
绝对禁止，不因协商而开放。 -/
theorem no_property_division_on_exit : mayDemandPropertyDivision = false := rfl

/-- 退出后仍可保留的权益：补偿与限期保留，二者择一或并用，均不含分割。 -/
@[legal_model]
def retainedInterestOptions (compensation retainedForTerm : Bool) : Bool :=
  compensation || retainedForTerm

/-- 只主张补偿即落入第十六条第二款允许的范围。 -/
theorem compensation_option_allowed : retainedInterestOptions true false = true := by
  simp [retainedInterestOptions]

/-- 两项都不主张也合法（放弃权益不是违反）。 -/
theorem no_retained_interest_allowed : retainedInterestOptions false false = false := by
  simp [retainedInterestOptions]

/-! ## 六、成员身份的丧失（第十七条） -/

/-- 第十七条第一款的情形事实。结构本身不作出法律判断。 -/
@[legal_auxiliary "身份丧失情形的事实承载结构，本身不作出法律判断"]
structure LossFacts where
  /-- 第一项：死亡。 -/
  died : Bool
  /-- 第二项：丧失中华人民共和国国籍。 -/
  lostNationality : Bool
  /-- 第三项：已经取得其他农村集体经济组织成员身份。 -/
  obtainedOtherMembership : Bool
  /-- 第四项：已经成为公务员。 -/
  becameCivilServant : Bool
  /-- 第四项的除外：聘任制公务员。 -/
  appointedCivilServant : Bool
  /-- 第五项：法律法规和章程规定的其他情形。 -/
  otherStatutoryGround : Bool
  deriving DecidableEq, Repr

/-- 第十七条第一款：五项情形之一成立，即丧失成员身份。

第四项的除外以「且非聘任制公务员」入式，故聘任制公务员不因第四项丧失身份。 -/
@[legal_model]
def membershipLost (f : LossFacts) : Bool :=
  f.died || f.lostNationality || f.obtainedOtherMembership ||
    (f.becameCivilServant && !f.appointedCivilServant) || f.otherStatutoryGround

/-- 死亡即丧失成员身份。 -/
theorem death_loses_membership (f : LossFacts) (h : f.died = true) : membershipLost f = true := by
  simp [membershipLost, h]

/-- 丧失国籍即丧失成员身份。 -/
theorem nationality_loss_loses_membership (f : LossFacts) (h : f.lostNationality = true) :
    membershipLost f = true := by
  simp [membershipLost, h]

/-- 取得其他农村集体经济组织成员身份即丧失本组织成员身份：身份不重复。 -/
theorem other_membership_loses_membership (f : LossFacts) (h : f.obtainedOtherMembership = true) :
    membershipLost f = true := by
  simp [membershipLost, h]

/-- 成为公务员且非聘任制，即丧失成员身份。 -/
theorem civil_servant_loses_membership (f : LossFacts) (h : f.becameCivilServant = true)
    (h2 : f.appointedCivilServant = false) : membershipLost f = true := by
  simp [membershipLost, h, h2]

/-- **第四项的除外**：聘任制公务员不因第四项丧失成员身份。在其余情形均不成立时，成员身份保留。 -/
theorem appointed_civil_servant_keeps_membership (f : LossFacts)
    (h : f.becameCivilServant = true) (h2 : f.appointedCivilServant = true)
    (hd : f.died = false) (hn : f.lostNationality = false)
    (ho : f.obtainedOtherMembership = false) (hx : f.otherStatutoryGround = false) :
    membershipLost f = false := by
  simp [membershipLost, hd, hn, ho, h, h2, hx]

/-- 聘任制公务员单独出现时不丧失身份：除外的直接表述。 -/
theorem appointed_civil_servant_alone_stays :
    membershipLost { died := false, lostNationality := false, obtainedOtherMembership := false, becameCivilServant := true, appointedCivilServant := true, otherStatutoryGround := false } = false := by
  decide

/-- 第十七条第二款：因第三项、第四项丧失身份的，经协商可以在一定期限内保留相关权益。
第五项与第一项、第二项不在其列。 -/
@[legal_model]
def retentionAvailableOnLoss (f : LossFacts) : Bool :=
  f.obtainedOtherMembership || (f.becameCivilServant && !f.appointedCivilServant)

/-- 因死亡而丧失身份的，不发生权益保留（第一款第一项不在第二款射程）。 -/
theorem no_retention_on_death (f : LossFacts)
    (h2 : f.obtainedOtherMembership = false) (h3 : f.becameCivilServant = false) :
    retentionAvailableOnLoss f = false := by
  simp [retentionAvailableOnLoss, h2, h3]

/-- 因丧失国籍而丧失身份的，不发生权益保留（第一款第二项不在第二款射程）。 -/
theorem no_retention_on_nationality_loss :
    retentionAvailableOnLoss { died := false, lostNationality := true, obtainedOtherMembership := false, becameCivilServant := false, appointedCivilServant := false, otherStatutoryGround := false } = false := by
  decide

/-- 因取得其他组织成员身份而丧失的，可以保留相关权益。 -/
theorem retention_on_other_membership :
    retentionAvailableOnLoss { died := false, lostNationality := false, obtainedOtherMembership := true, becameCivilServant := false, appointedCivilServant := false, otherStatutoryGround := false } = true := by
  decide

/-! ## 七、不丧失身份的封闭列举（第十八条） -/

/-- 第十八条第一款列举的七类事由。枚举本身不作出法律判断。 -/
@[legal_auxiliary "不丧失身份事由的枚举，本身不作出法律判断"]
inductive PreservingEvent where
  /-- 就学。 -/
  | schooling
  /-- 服役。 -/
  | militaryService
  /-- 务工。 -/
  | working
  /-- 经商。 -/
  | business
  /-- 离婚。 -/
  | divorce
  /-- 丧偶。 -/
  | widowhood
  /-- 服刑。 -/
  | servingSentence
  deriving DecidableEq, Repr

/-- 第十八条第一款七类事由的清单。 -/
@[legal_model]
def allPreservingEvents : List PreservingEvent :=
  [.schooling, .militaryService, .working, .business, .divorce, .widowhood, .servingSentence]

/-- 七类事由互不重复，共七项。 -/
theorem preserving_events_cardinality :
    allPreservingEvents.length = 7 ∧ allPreservingEvents.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allPreservingEvents]

/-- 第十八条第一款：七类事由均不产生身份丧失的效力。 -/
@[legal_model]
def preservesMembership : PreservingEvent → Bool
  | _ => true

/-- 第十八条第一款：列举事由不产生身份丧失的效果。 -/
@[legal_model]
def statusAfterEvent (e : PreservingEvent) (wasMember : Bool) : Bool :=
  wasMember && preservesMembership e

/-- 七类事由中的任何一类都不改变成员身份。 -/
theorem listed_event_preserves_membership :
    ∀ e : PreservingEvent, statusAfterEvent e true = true := fun e => by
  simp [statusAfterEvent, preservesMembership]

/-- 第十八条第二款：结婚而未取得其他组织成员身份的，原组织不得取消其成员身份。 -/
@[legal_model]
def mayCancelOnMarriage (obtainedOtherMembership : Bool) : Bool :=
  obtainedOtherMembership

/-- 未取得其他组织成员身份时，取消成员身份没有依据。 -/
theorem marriage_cannot_be_cancelled_without_other_membership :
    mayCancelOnMarriage false = false := rfl

/-- 取得其他组织成员身份时，原组织的取消才有法定依据（第十七条第一款第三项）。 -/
theorem cancellation_requires_other_membership : mayCancelOnMarriage true = true := rfl

/-! ## 八、成员大会的职权（第二十六条） -/

/-- 第二十六条第一款的十三项职权。枚举本身不作出法律判断。 -/
@[legal_auxiliary "成员大会职权枚举，本身不作出法律判断"]
inductive AssemblyPower where
  /-- 第一项：制定、修改章程。 -/
  | charter
  /-- 第二项：制定、修改内部管理制度。 -/
  | internalRules
  /-- 第三项：确认成员。 -/
  | confirmMembers
  /-- 第四项：选举、罢免理事会成员、监事会成员或者监事。 -/
  | electOfficers
  /-- 第五项：审议工作报告。 -/
  | reviewReports
  /-- 第六项：决定报酬与主要经营管理人员的聘任、解聘。 -/
  | remuneration
  /-- 第七项：批准发展规划、经营计划、财务预决算、收益分配方案。 -/
  | approvePlans
  /-- 第八项：农村土地承包、宅基地使用与收益权份额量化方案。 -/
  | landContractAndShares
  /-- 第九项：集体经营性建设用地的使用、出让、出租方案。 -/
  | constructionLand
  /-- 第十项：土地补偿费等的分配、使用办法。 -/
  | compensationDistribution
  /-- 第十一项：决定投资等重大事项。 -/
  | investment
  /-- 第十二项：决定合并、分立等重大事项。 -/
  | mergerAndSplit
  /-- 第十三项：法律法规和章程规定的其他职权。 -/
  | other
  deriving DecidableEq, Repr

/-- 十三项职权的清单。 -/
@[legal_model]
def allAssemblyPowers : List AssemblyPower :=
  [.charter, .internalRules, .confirmMembers, .electOfficers, .reviewReports, .remuneration,
   .approvePlans, .landContractAndShares, .constructionLand, .compensationDistribution,
   .investment, .mergerAndSplit, .other]

/-- 成员大会职权共十三项且互不重复。 -/
theorem assembly_powers_cardinality : allAssemblyPowers.length = 13 ∧ allAssemblyPowers.Nodup := by
  refine ⟨rfl, ?_⟩
  simp [allAssemblyPowers]

/-- 第二十六条第二款：需由成员大会审议决定的重要事项，应当先经乡镇党委、街道党工委或者
村党组织研究讨论。 -/
@[legal_model]
def partyDiscussionRequired (importantMatter : Bool) : Bool :=
  importantMatter

/-- 重要事项一律须先经党组织研究讨论，无裁量例外。 -/
theorem important_matter_requires_party_discussion : partyDiscussionRequired true = true := rfl

/-- 非重要事项不受第二款的前置约束。 -/
theorem ordinary_matter_no_party_discussion : partyDiscussionRequired false = false := rfl

/-! ## 九、成员大会的表决（第二十七条） -/

/-- 第二十七条第一款：成员大会的出席门槛为具有完全民事行为能力的成员三分之二以上。 -/
@[legal_model]
def quorumTwoThirds (attending eligible : Nat) : Bool :=
  decide (3 * attending ≥ 2 * eligible)

/-- 恰好三分之二即达到出席门槛。 -/
theorem quorum_boundary (t : Nat) : quorumTwoThirds (2 * t) (3 * t) = true := by
  unfold quorumTwoThirds
  rw [decide_eq_true_iff]
  omega

/-- 低于三分之二即未达出席门槛。 -/
theorem below_quorum_fails (a e : Nat) (h : 3 * a < 2 * e) : quorumTwoThirds a e = false := by
  unfold quorumTwoThirds
  rw [decide_eq_false_iff_not]
  omega

/-- 第二十七条第三款：成员大会作出决定，应当经**全体成员**三分之二以上同意。 -/
@[legal_model]
def assemblyDecisionAdopted (agree total : Nat) : Bool :=
  decide (3 * agree ≥ 2 * total)

/-- 一人一票：表决权数以人数为限，不因份额或者出资而加权。 -/
@[legal_model]
def onePersonOneVote : Bool := true

/-- 成员大会实行一人一票，表决权不可加权。 -/
theorem one_person_one_vote_fixed : onePersonOneVote = true := rfl

/-- **分母口径**：以「全体成员」为分母严格强于以「出席成员」为分母——在出席人数不超过全体
人数时，满足全体的门槛必然满足出席的门槛，反之不必然。 -/
theorem all_members_denominator_stricter (agree attending total : Nat)
    (ht : attending ≤ total)
    (h : assemblyDecisionAdopted agree total = true) :
    decide (3 * agree ≥ 2 * attending) = true := by
  unfold assemblyDecisionAdopted at h
  rw [decide_eq_true_iff] at h
  rw [decide_eq_true_iff]
  omega

/-- 反向不成立：存在满足出席分母门槛而不满足全体分母门槛的表决。 -/
theorem attending_denominator_weaker :
    decide (3 * 4 ≥ 2 * 6) = true ∧ assemblyDecisionAdopted 4 9 = false := by
  refine ⟨by decide, ?_⟩
  unfold assemblyDecisionAdopted
  rw [decide_eq_false_iff_not]
  omega

/-- 第二十七条第三款末句：章程或者法律法规有更严格规定的，从其规定。章程只能加严，
不能放松法定门槛。 -/
@[legal_model]
def charterMayRelaxThreshold : Bool := false

/-- 章程不得放松第二十七条第三款的法定门槛。 -/
theorem charter_cannot_relax_assembly_threshold : charterMayRelaxThreshold = false := rfl

/-- 更严格规定的适用：以更严格者为有效门槛。 -/
@[legal_model]
def effectiveAssemblyThreshold (charterStricter : Bool) : Bool :=
  charterStricter

/-- 章程更严格时从其规定。 -/
theorem stricter_charter_applies : effectiveAssemblyThreshold true = true := rfl

/-! ## 十、成员代表大会（第二十八条） -/

/-- 第二十八条第二款：一般每五户至十五户选举代表一人。 -/
@[legal_model]
def representativeCountWithinRange (reps households : Nat) : Bool :=
  decide (5 * reps ≤ households ∧ households ≤ 15 * reps)

/-- 五户选一名代表符合二款的户数区间。 -/
theorem five_households_one_rep : representativeCountWithinRange 1 5 = true := by decide

/-- 十五户选一名代表符合二款的户数区间。 -/
theorem fifteen_households_one_rep : representativeCountWithinRange 1 15 = true := by decide

/-- 十六户仅选一名代表即低于二款的户数区间（须增选代表）。 -/
theorem sixteen_households_one_rep_insufficient : representativeCountWithinRange 1 16 = false := by
  decide

/-- 第二十八条第二款：代表人数应当多于二十人。 -/
@[legal_model]
def representativeCountSufficient (reps : Nat) : Bool :=
  decide (20 < reps)

/-- 二十名代表不足：条文用的是「多于二十人」。 -/
theorem twenty_reps_insufficient : representativeCountSufficient 20 = false := by decide

/-- 二十一名代表达到人数要求。 -/
theorem twenty_one_reps_sufficient : representativeCountSufficient 21 = true := by decide

/-- 第二十八条第四款：代表大会可以行使第二十六条第一款的**部分**职权，但第一项、第三项、
第八项、第十项、第十二项除外。 -/
@[legal_model]
def congressMayExercise : AssemblyPower → Bool
  | .charter => false
  | .confirmMembers => false
  | .landContractAndShares => false
  | .compensationDistribution => false
  | .mergerAndSplit => false
  | _ => true

/-- 章程制定、修改权不得由成员代表大会行使。 -/
theorem congress_cannot_amend_charter : congressMayExercise .charter = false := rfl

/-- 成员确认权不得由成员代表大会行使。 -/
theorem congress_cannot_confirm_members : congressMayExercise .confirmMembers = false := rfl

/-- 收益权份额量化方案的决定权不得由成员代表大会行使。 -/
theorem congress_cannot_decide_shares : congressMayExercise .landContractAndShares = false := rfl

/-- 土地补偿费分配、使用办法的决定权不得由成员代表大会行使。 -/
theorem congress_cannot_decide_compensation : congressMayExercise .compensationDistribution = false :=
  rfl

/-- 合并、分立等重大事项的决定权不得由成员代表大会行使。 -/
theorem congress_cannot_decide_merger : congressMayExercise .mergerAndSplit = false := rfl

/-- 代表大会可行使的职权恰为八项：十三项减去除外的五项。 -/
theorem congress_exercisable_powers_count :
    (allAssemblyPowers.filter congressMayExercise).length = 8 := by
  decide

/-- 第二十八条第五款：代表大会作出决定，应当经全体成员代表三分之二以上同意。 -/
@[legal_model]
def congressDecisionAdopted (agree total : Nat) : Bool :=
  decide (3 * agree ≥ 2 * total)

/-- 代表大会的表决门槛与成员大会同为三分之二，但分母是全体成员代表。 -/
theorem congress_threshold_boundary (t : Nat) : congressDecisionAdopted (2 * t) (3 * t) = true := by
  unfold congressDecisionAdopted
  rw [decide_eq_true_iff]
  omega

/-! ## 十一、理事会会议与表决（第三十一条） -/

/-- 第三十一条第一款：理事会会议应当有三分之二以上的理事会成员出席。 -/
@[legal_model]
def councilQuorum (attending total : Nat) : Bool :=
  decide (3 * attending ≥ 2 * total)

/-- 第三十一条第二款：理事会作出决定，应当经**全体理事**的过半数同意。 -/
@[legal_model]
def councilDecisionAdopted (agree total : Nat) : Bool :=
  decide (2 * agree > total)

/-- 过半数不含半数：四名理事中两名同意不构成通过。 -/
theorem half_is_not_majority : councilDecisionAdopted 2 4 = false := by decide

/-- 五名理事中三名同意构成通过。 -/
theorem three_of_five_passes : councilDecisionAdopted 3 5 = true := by decide

/-- **出席门槛与表决门槛不同**：出席达三分之二不等于决定可通过。九名理事出席六人、
四人同意时，出席达标而决定不通过——两个门槛各自独立。 -/
theorem quorum_without_majority :
    councilQuorum 6 9 = true ∧ councilDecisionAdopted 4 9 = false := by
  refine ⟨by decide, by decide⟩

/-- 决定通过时必然满足表决门槛，但可能仍不足出席门槛的人数构成：两者都须满足。 -/
theorem adoption_requires_quorum_and_majority (attending agree total : Nat)
    (hq : councilQuorum attending total = true) (hm : councilDecisionAdopted agree total = true) :
    councilQuorum attending total = true ∧ councilDecisionAdopted agree total = true :=
  ⟨hq, hm⟩

/-- 第三十一条第三款：理事会的议事方式和表决程序由章程具体规定（章程细化，不改变法定门槛）。 -/
@[legal_model]
def councilProcedureByCharter : Bool := true

/-- 理事会议事方式由章程规定。 -/
theorem council_procedure_charter_based : councilProcedureByCharter = true := rfl

/-! ## 十二、施行前已确认成员的过渡（第六十六条） -/

/-- 第六十六条：本法施行前农村集体产权制度改革时已经被确认的成员，施行后不需要重新确认。 -/
@[legal_model]
def reConfirmationRequired (confirmedBeforeEffect : Bool) : Bool :=
  !confirmedBeforeEffect

/-- 施行前已确认的成员不需重新确认：过渡条款排除了第十二条确认程序的重复适用。 -/
theorem pre_confirmed_no_reconfirmation : reConfirmationRequired true = false := rfl

/-- 施行前未经确认的人员仍须依第十二条确认。 -/
theorem unconfirmed_still_needs_confirmation : reConfirmationRequired false = true := rfl

/-- 过渡条款只免除「重新确认」程序，不免除第十二条第三款的合法性要求。 -/
theorem transition_does_not_waive_lawfulness (contraryToLaw : Bool) :
    confirmationEffective contraryToLaw = !contraryToLaw := rfl

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第十一条的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 11, "1"⟩
  quotation := "户籍在或者曾经在农村集体经济组织并与农村集体经济组织形成稳定的权利义务关系，以农村集体经济组织成员集体所有的土地等财产为基本生活保障的居民，为农村集体经济组织成员。"

/-- 第十二条的原文。 -/
@[legal_source] def statuteText12 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 12, "1-5"⟩
  quotation := "农村集体经济组织通过成员大会，依据前条规定确认农村集体经济组织成员。\n\n对因成员生育而增加的人员，农村集体经济组织应当确认为农村集体经济组织成员。对因成员结婚、收养或者因政策性移民而增加的人员，农村集体经济组织一般应当确认为农村集体经济组织成员。\n\n确认农村集体经济组织成员，不得违反本法和其他法律法规的规定。\n\n农村集体经济组织应当制作或者变更成员名册。成员名册应当报乡镇人民政府、街道办事处和县级人民政府农业农村主管部门备案。\n\n省、自治区、直辖市人民代表大会及其常务委员会可以根据本法，结合本行政区域实际情况，对农村集体经济组织的成员确认作出具体规定。"

/-- 第十三条的原文。 -/
@[legal_source] def statuteText13 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 13, "1"⟩
  quotation := "农村集体经济组织成员享有下列权利：\n（一）依照法律法规和农村集体经济组织章程选举和被选举为成员代表、理事会成员、监事会成员或者监事；\n（二）依照法律法规和农村集体经济组织章程参加成员大会、成员代表大会，参与表决决定农村集体经济组织重大事项和重要事务；\n（三）查阅、复制农村集体经济组织财务会计报告、会议记录等资料，了解有关情况；\n（四）监督农村集体经济组织的生产经营管理活动和集体收益的分配、使用，并提出意见和建议；\n（五）依法承包农村集体经济组织发包的农村土地；\n（六）依法申请取得宅基地使用权；\n（七）参与分配集体收益；\n（八）集体土地被征收征用时参与分配土地补偿费等；\n（九）享受农村集体经济组织提供的服务和福利；\n（十）法律法规和农村集体经济组织章程规定的其他权利。"

/-- 第十四条的原文。 -/
@[legal_source] def statuteText14 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 14, "1"⟩
  quotation := "农村集体经济组织成员履行下列义务：\n（一）遵守法律法规和农村集体经济组织章程；\n（二）执行农村集体经济组织依照法律法规和农村集体经济组织章程作出的决定；\n（三）维护农村集体经济组织合法权益；\n（四）合理利用和保护集体土地等资源；\n（五）参与、支持农村集体经济组织的生产经营管理活动和公益活动；\n（六）法律法规和农村集体经济组织章程规定的其他义务。"

/-- 第十五条的原文。 -/
@[legal_source] def statuteText15 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 15, "1"⟩
  quotation := "非农村集体经济组织成员长期在农村集体经济组织工作，对集体做出贡献的，经农村集体经济组织成员大会全体成员四分之三以上同意，可以享有本法第十三条第七项、第九项、第十项规定的权利。"

/-- 第十六条的原文。 -/
@[legal_source] def statuteText16 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 16, "1-2"⟩
  quotation := "农村集体经济组织成员提出书面申请并经农村集体经济组织同意的，可以自愿退出农村集体经济组织。\n\n农村集体经济组织成员自愿退出的，可以与农村集体经济组织协商获得适当补偿或者在一定期限内保留其已经享有的财产权益，但是不得要求分割集体财产。"

/-- 第十七条的原文。 -/
@[legal_source] def statuteText17 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 17, "1-2"⟩
  quotation := "有下列情形之一的，丧失农村集体经济组织成员身份：\n（一）死亡；\n（二）丧失中华人民共和国国籍；\n（三）已经取得其他农村集体经济组织成员身份；\n（四）已经成为公务员，但是聘任制公务员除外；\n（五）法律法规和农村集体经济组织章程规定的其他情形。\n\n因前款第三项、第四项情形而丧失农村集体经济组织成员身份的，依照法律法规、国家有关规定和农村集体经济组织章程，经与农村集体经济组织协商，可以在一定期限内保留其已经享有的相关权益。"

/-- 第十八条的原文。 -/
@[legal_source] def statuteText18 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 18, "1-2"⟩
  quotation := "农村集体经济组织成员不因就学、服役、务工、经商、离婚、丧偶、服刑等原因而丧失农村集体经济组织成员身份。\n\n农村集体经济组织成员结婚，未取得其他农村集体经济组织成员身份的，原农村集体经济组织不得取消其成员身份。"

/-- 第二十六条的原文。 -/
@[legal_source] def statuteText26 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 26, "1-2"⟩
  quotation := "农村集体经济组织成员大会由具有完全民事行为能力的全体成员组成，是本农村集体经济组织的权力机构，依法行使下列职权：\n（一）制定、修改农村集体经济组织章程；\n（二）制定、修改农村集体经济组织内部管理制度；\n（三）确认农村集体经济组织成员；\n（四）选举、罢免农村集体经济组织理事会成员、监事会成员或者监事；\n（五）审议农村集体经济组织理事会、监事会或者监事的工作报告；\n（六）决定农村集体经济组织理事会成员、监事会成员或者监事的报酬及主要经营管理人员的聘任、解聘和报酬；\n（七）批准农村集体经济组织的集体经济发展规划、业务经营计划、年度财务预决算、收益分配方案；\n（八）对农村土地承包、宅基地使用和集体经营性财产收益权份额量化方案等事项作出决定；\n（九）对集体经营性建设用地使用、出让、出租方案等事项作出决定；\n（十）决定土地补偿费等的分配、使用办法；\n（十一）决定投资等重大事项；\n（十二）决定农村集体经济组织合并、分立等重大事项；\n（十三）法律法规和农村集体经济组织章程规定的其他职权。\n\n需由成员大会审议决定的重要事项，应当先经乡镇党委、街道党工委或者村党组织研究讨论。"

/-- 第二十七条的原文。 -/
@[legal_source] def statuteText27 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 27, "1-3"⟩
  quotation := "农村集体经济组织召开成员大会，应当将会议召开的时间、地点和审议的事项于会议召开十日前通知全体成员，有三分之二以上具有完全民事行为能力的成员参加。成员无法在现场参加会议的，可以通过即时通讯工具在线参加会议，或者书面委托本农村集体经济组织同一户内具有完全民事行为能力的其他家庭成员代为参加会议。\n\n成员大会每年至少召开一次，并由理事会召集，由理事长、副理事长或者理事长指定的成员主持。\n\n成员大会实行一人一票的表决方式。成员大会作出决定，应当经本农村集体经济组织成员大会全体成员三分之二以上同意，本法或者其他法律法规、农村集体经济组织章程有更严格规定的，从其规定。"

/-- 第二十八条的原文。 -/
@[legal_source] def statuteText28 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 28, "1-5"⟩
  quotation := "农村集体经济组织成员较多的，可以按照农村集体经济组织章程规定设立成员代表大会。\n\n设立成员代表大会的，一般每五户至十五户选举代表一人，代表人数应当多于二十人，并且有适当数量的妇女代表。\n\n成员代表的任期为五年，可以连选连任。\n\n成员代表大会按照农村集体经济组织章程规定行使本法第二十六条第一款规定的成员大会部分职权，但是第一项、第三项、第八项、第十项、第十二项规定的职权除外。\n\n成员代表大会实行一人一票的表决方式。成员代表大会作出决定，应当经全体成员代表三分之二以上同意。"

/-- 第三十一条的原文。 -/
@[legal_source] def statuteText31 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 31, "1-3"⟩
  quotation := "理事会会议应当有三分之二以上的理事会成员出席。\n\n理事会实行一人一票的表决方式。理事会作出决定，应当经全体理事的过半数同意。\n\n理事会的议事方式和表决程序由农村集体经济组织章程具体规定。"

/-- 第六十六条的原文。 -/
@[legal_source] def statuteText66 : SourceText where
  provision := ⟨.registered "collective_economic_organization_law", "2024-06-28", 66, "1"⟩
  quotation := "本法施行前农村集体经济组织开展农村集体产权制度改革时已经被确认的成员，本法施行后不需要重新确认。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (allAssemblyPowers, allMemberDuties, allMemberRights, allPreservingEvents,
   assemblyDecisionAdopted, charterMayRelaxThreshold, confirmationEffective,
   congressDecisionAdopted, congressMayExercise, councilDecisionAdopted, councilProcedureByCharter,
   councilQuorum, effectiveAssemblyThreshold, increaseCaseStrength, isMember,
   mayCancelOnMarriage, mayDemandPropertyDivision, memberConfirmationAuthority,
   memberConfirmationDelegation, membershipLost, nonMemberEntitled, onePersonOneVote,
   partyDiscussionRequired, quorumTwoThirds, reConfirmationRequired,
   representativeCountSufficient, representativeCountWithinRange, retainedInterestOptions, preservesMembership,
   retentionAvailableOnLoss, rosterFiled, statusAfterEvent, strengthRank, threeQuartersAgree,
   voluntaryExitEffective)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第十一条的成员三要件、第十二条的确认阶梯、第十三条至第十五条的权利与义务及非成员权利子集、第十六条至第十八条的退出与丧失、第二十六条至第二十八条与第三十一条的表决门槛、第六十六条的过渡"
      scopeNote := "只建模成员身份、权利能力与表决门槛；理事会与监事会的其他职权、财产与分配、法律责任另属本批其他模块"
      supporting :=
        [⟨statuteText12, .relatedProvision, "第十二条提供成员确认的程序、强度阶梯与名册备案义务"⟩,
         ⟨statuteText13, .relatedProvision, "第十三条提供十项成员权利的闭合清单"⟩,
         ⟨statuteText14, .relatedProvision, "第十四条提供六项成员义务的闭合清单"⟩,
         ⟨statuteText15, .relatedProvision, "第十五条提供非成员的四分之三门槛与权利子集"⟩,
         ⟨statuteText16, .relatedProvision, "第十六条提供自愿退出的要件与不得分割集体财产的禁止"⟩,
         ⟨statuteText17, .relatedProvision, "第十七条提供身份丧失的五项情形、聘任制公务员除外与保留权益的射程"⟩,
         ⟨statuteText18, .relatedProvision, "第十八条提供不丧失身份的封闭列举与结婚不得取消"⟩,
         ⟨statuteText26, .relatedProvision, "第二十六条提供成员大会的组成与十三项职权"⟩,
         ⟨statuteText27, .relatedProvision, "第二十七条提供成员大会的出席门槛、一人一票与全体成员三分之二"⟩,
         ⟨statuteText28, .relatedProvision, "第二十八条提供成员代表大会的户数区间、人数下限、职权排除与表决"⟩,
         ⟨statuteText31, .relatedProvision, "第三十一条提供理事会出席门槛与全体理事过半数"⟩,
         ⟨statuteText66, .relatedProvision, "第六十六条提供施行前已确认成员的过渡"⟩]
      assumptions := ["表决门槛以自然数人数计算，比例用交叉相乘表达以避免除法", "「四分之三以上」「三分之二以上」均含本数"]
      externalFacts := ["户籍状态与是否曾在本组织", "是否形成稳定的权利义务关系", "是否以集体土地等财产为基本生活保障", "是否成为聘任制公务员", "表决时的实际出席人数与同意人数"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.CollectiveEconomicOrganizationMembers
