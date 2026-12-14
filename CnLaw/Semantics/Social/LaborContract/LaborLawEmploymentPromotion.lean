import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Social.LaborContract.LaborLawGeneralProvisions

/-!
# 劳动法促进就业（第 10 至 15 条）— 就业促进渠道、歧视禁止、性别平等、特别规定转致、最低就业年龄

依据：`corpus/labor_law.md` 第 67 至 86 行（《中华人民共和国劳动法》第二章 促进就业，第 10 至 15 条；
2018 年 12 月 29 日修正文本）。骨架：`CnLaw.Generated.Social.LaborLaw.sec_10` … `sec_15`。

## 建模边界

**已建模为可判定判定式**

- 第 10 条：第 2 款「鼓励企业、事业组织、社会团体兴办产业或者拓展经营」与第 3 款
  「支持劳动者自愿组织起来就业和从事个体经营」按实施主体分成两组互斥渠道，主体与渠道错位时
  不在该款的鼓励范围；「在法律、行政法规规定的范围内」为外部核定要件。
- 第 11 条：义务主体是「地方各级人民政府」，中央不在此列；「各级」含乡镇级，
  与第 9 条第 2 款「县级以上」的口径不同（同法内部两处层级口径的对照）。
- 第 12 条：四项歧视事由（民族、种族、性别、宗教信仰）的列举无重复、无缺项；
  未列举事由不落入本条，须另循法源核定。
- 第 13 条：妇女的平等就业权，两项禁止行为（以性别为由拒绝录用、提高录用标准）各自独立触发；
  「国家规定的不适合妇女的工种或者岗位」是文义例外，未核定时不推定违反。
- 第 14 条：三类人员（残疾人、少数民族人员、退出现役的军人）＋「法律、法规有特别规定」
  构成转致条款；转致本身不确立实体规则，实体内容由特别法源提供。

**不建模（外部核定，不是本模块能判定的对象）**

- 第 10 条第 2 款「在法律、行政法规规定的范围内」的具体范围：由相应法律、行政法规核定。
  本模块只把「是否在该范围内」当作输入。
- 第 11 条「多种类型」「提供就业服务」的具体形态与数量：无门槛值，不建模。
- 第 12 条未列举事由（年龄、户籍、婚育状况、地域、残疾等）是否构成歧视：属《就业促进法》
  第 3 条、第 30 条等另一法源，本模块不作跨法结论。
- 第 13 条「国家规定的不适合妇女的工种或者岗位」：由《女职工劳动保护特别规定》等部门规章核定。
- 第 14 条「特别规定」的实体内容：本模块只判定是否转致，不推定转致后的结论。

**不重复建模**

- 第 15 条（禁止招用未满十六周岁的未成年人；文艺、体育和特种工艺单位的审批与义务教育保障）
  已有 `CnLaw/Semantics/Social/LaborContract/ChildLaborHiring.lean`
  （namespace `CnLaw.Semantics.ChildLaborHiring`，依《禁止使用童工规定》第 2 条第 1 款、第 13 条第 1 款，
  并以 `specialCraftUnit` 字段承接《劳动法》第 15 条第 2 款的特种工艺单位情形）。
  差异说明：该模块按国务院规定的「用人单位招用」情境判定，年龄为 `Option Nat`（未知即待核），
  并把身心健康与义务教育保障作为两项独立核验义务；本模块不另立第 15 条的模型，也不复制其阈值。

## 术语相对性声明

「歧视」「平等」「特别规定」「国家规定」按《劳动法》本章文义取义，不与《就业促进法》
《妇女权益保障法》中的同名术语合并。第 12 条与第 13 条在本模块内可互相对照（同一法源、
相邻条文），但两者与外部法律的对照不在本模块结论范围内。
-/

namespace CnLaw.Semantics.LaborLawEmploymentPromotion

open CnLaw (Sec Status)
open CnLaw.Semantics.LaborLawGeneralProvisions

/-! ## 第 10 条 就业促进渠道 -/

/-- 第 10 条按实施主体分成两类：第 2 款的单位主体（企业、事业组织、社会团体），
第 3 款的劳动者主体。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive SubjectClass where
  | unitSubject   -- 企业、事业组织、社会团体（第 2 款）
  | workerSubject -- 劳动者（第 3 款）
  deriving DecidableEq, Repr, Inhabited

/-- 第 10 条列举的四种就业促进渠道，顺序照录原文：第 2 款两项，第 3 款两项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PromotionChannel where
  | establishIndustry      -- 兴办产业（第 2 款）
  | expandBusiness         -- 拓展经营（第 2 款）
  | voluntaryOrganization  -- 自愿组织起来就业（第 3 款）
  | selfEmployment         -- 从事个体经营（第 3 款）
  deriving DecidableEq, Repr, Inhabited

/-- 渠道与实施主体的固定归属。 -/
@[legal_model]
def channelSubject : PromotionChannel → SubjectClass
  | .establishIndustry => .unitSubject
  | .expandBusiness => .unitSubject
  | .voluntaryOrganization => .workerSubject
  | .selfEmployment => .workerSubject

@[legal_model]
def allChannels : List PromotionChannel :=
  [.establishIndustry, .expandBusiness, .voluntaryOrganization, .selfEmployment]

/-- 第 10 条第 2 款的判定结果。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive UnitPromotionRuling where
  | encouragedWithinRange      -- 在法律法规范围内，属第 2 款鼓励对象
  | outsideLawRange            -- 超出法律法规范围，本条不构成鼓励依据
  | outsideSubsection2         -- 渠道属第 3 款劳动者渠道，不落入第 2 款
  | pendingRangeDetermination  -- 是否在法律法规范围内未经核定
  deriving DecidableEq, Repr, Inhabited

/-- 第 10 条第 2 款的判定输入：渠道 ＋ 是否「在法律、行政法规规定的范围内」。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure UnitPromotion where
  channel : PromotionChannel
  withinLawAndAdminRegulation : Option Bool
  deriving DecidableEq, Repr

/-- 第 10 条第 2 款的判定：先核范围，再核渠道归属。范围未知则不推定受鼓励。 -/
@[legal_model]
def ruleUnitPromotion (p : UnitPromotion) : UnitPromotionRuling :=
  match p.withinLawAndAdminRegulation with
  | none => UnitPromotionRuling.pendingRangeDetermination
  | some false => UnitPromotionRuling.outsideLawRange
  | some true =>
    match channelSubject p.channel with
    | .unitSubject => UnitPromotionRuling.encouragedWithinRange
    | .workerSubject => UnitPromotionRuling.outsideSubsection2

/-- 第 10 条第 2 款鼓励对象的等价条件：受鼓励 ⟺ 在法律法规范围内 **且** 渠道属单位主体。
边界：两项要件缺一即不成立，范围要件与主体要件不可互相替代。 -/
theorem encouraged_iff (p : UnitPromotion) :
    ruleUnitPromotion p = UnitPromotionRuling.encouragedWithinRange ↔
      p.withinLawAndAdminRegulation = some true ∧
      channelSubject p.channel = SubjectClass.unitSubject := by
  obtain ⟨c, r⟩ := p
  cases r with
  | none => simp [ruleUnitPromotion]
  | some v =>
    cases v
    · simp [ruleUnitPromotion]
    · cases c <;> decide

/-- 受第 10 条第 2 款鼓励的必要条件：范围已核定为「在法律法规范围内」。
边界：范围未核定或已超出的，即使渠道属单位主体也不成立。 -/
theorem encouraged_requires_law_range (p : UnitPromotion)
    (h : ruleUnitPromotion p = UnitPromotionRuling.encouragedWithinRange) :
    p.withinLawAndAdminRegulation = some true := by
  obtain ⟨c, r⟩ := p
  cases r with
  | none => simp [ruleUnitPromotion] at h
  | some v => cases v <;> (cases c <;> simp_all [ruleUnitPromotion])

/-- 反例：个体经营是第 10 条第 3 款的劳动者渠道，即使不违反法律法规范围，
也不落入第 2 款对单位主体的鼓励范围。 -/
theorem self_employment_outside_subsection2 :
    ruleUnitPromotion ⟨PromotionChannel.selfEmployment, some true⟩ =
      UnitPromotionRuling.outsideSubsection2 := by
  decide

/-- 反例：单位主体兴办产业但超出法律、行政法规规定范围的，不在第 10 条第 2 款
「在法律、行政法规规定的范围内」的射程内（实体违法性另行核定，本条只不构成鼓励依据）。 -/
theorem unit_promotion_outside_range :
    ruleUnitPromotion ⟨PromotionChannel.establishIndustry, some false⟩ =
      UnitPromotionRuling.outsideLawRange := by
  decide

/-- 第 2 款与第 3 款的渠道归属穷尽：属单位主体的渠道恰为「兴办产业」「拓展经营」两项，
不存在第三项，也不存在跨两款的渠道。 -/
theorem unit_channels_exhaustive (c : PromotionChannel) :
    channelSubject c = SubjectClass.unitSubject ↔
      c = PromotionChannel.establishIndustry ∨ c = PromotionChannel.expandBusiness := by
  cases c <;> decide

/-- 渠道与主体的划分计数：四条渠道按两款均分为两组，各二条，合计四条。 -/
theorem channel_partition_counts :
    allChannels.length = 4 ∧
    (allChannels.filter (fun c => channelSubject c == SubjectClass.unitSubject)).length = 2 ∧
    (allChannels.filter (fun c => channelSubject c == SubjectClass.workerSubject)).length = 2 := by
  decide

/-! ## 第 11 条 地方各级人民政府的就业服务义务 -/

/-- 地方人民政府的层级。第 11 条用「地方各级」，故乡镇级也在内。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive LocalGovernmentTier where
  | provinceGov -- 省级
  | cityGov     -- 设区的市级
  | countyGov   -- 县级
  | townshipGov -- 乡镇级
  deriving DecidableEq, Repr, Inhabited

/-- 政府层级的整体：中央与地方。第 11 条的主体限于地方各级。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive GovernmentTier where
  | national
  | localGov (t : LocalGovernmentTier)
  deriving DecidableEq, Repr, Inhabited

/-- 第 11 条义务主体判定：地方各级人民政府有义务，中央人民政府不在本条主体范围内。 -/
@[legal_model]
def dutyBoundUnderArt11 : GovernmentTier → Bool
  | .national => false
  | .localGov _ => true

@[legal_model]
def allGovernmentTiers : List GovernmentTier :=
  [.national, .localGov .provinceGov, .localGov .cityGov, .localGov .countyGov, .localGov .townshipGov]

/-- 第 11 条的等价条件：义务主体 ⟺ 属地方各级人民政府之一。
边界：中央不在此列；「地方各级」不设层级下限，乡镇级同样在列。 -/
theorem duty_bound_iff (g : GovernmentTier) :
    dutyBoundUnderArt11 g = true ↔ ∃ t, g = GovernmentTier.localGov t := by
  cases g with
  | national =>
    constructor
    · intro h; simp [dutyBoundUnderArt11] at h
    · rintro ⟨t, ht⟩; cases ht
  | localGov t =>
    constructor
    · intro _; exact ⟨t, rfl⟩
    · intro _; rfl

/-- 计数：五个层级中四个地方层级都是义务主体，中央一个不是。
边界：乡镇级虽是最低层级，仍属「地方各级」，故计入。 -/
theorem local_tiers_duty_bound_count :
    allGovernmentTiers.length = 5 ∧
    (allGovernmentTiers.filter dutyBoundUnderArt11).length = 4 := by
  decide

/-! ## 第 9 条第 2 款与第 11 条的关系（不设定理）

第 9 条第 2 款的主语是**劳动行政部门**（「县级以上地方人民政府劳动行政部门主管本行政区域内
的劳动工作」），第 11 条的主语是**地方各级人民政府**（「地方各级人民政府应当采取措施，发展
多种类型的职业介绍机构，提供就业服务」）。两条的规范对象不同：前者划定劳动行政部门的主管
层级下限，后者给各级人民政府设定就业服务义务。

由「乡镇级人民政府负担第 11 条的就业服务义务」推不出「乡镇级设有第 9 条意义上的主管劳动
行政部门」——第 9 条对乡镇一级是否设立劳动行政部门未作规定，本模块不推定其存在；反过来，
第 9 条也没有给任何人民政府设定就业服务义务。

因为两条的量化域分别是 `AdminOrgan` 与 `GovernmentTier`，二者不是同一个命题的两个读法，
无法在 Lean 中构造「A 推不出 B」的形式陈述而不先造出一个原文没有的映射（早先版本的
`adminOrganOf` 就是把乡镇人民政府强行对应到一个原文未提及的乡镇劳动行政部门，属自造实体，
已删除）。故本段只作文字界定，不设定理；第 11 条的义务范围由 `duty_bound_iff` 与
`local_tiers_duty_bound_count` 刻画，第 9 条的主管门槛由 `competent_iff_not_township` 刻画，
二者各自完备。 -/

/-! ## 第 12 条 就业歧视禁止的四项事由 -/

/-- 第 12 条列举的四项歧视事由，顺序照录原文。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DiscriminationGround where
  | ethnicity      -- 民族
  | race           -- 种族
  | sex            -- 性别
  | religiousBelief -- 宗教信仰
  deriving DecidableEq, Repr, Inhabited

/-- 四项事由的列举序号，用于核对无重复、无缺项。 -/
@[legal_model]
def groundIndex : DiscriminationGround → Nat
  | .ethnicity => 0
  | .race => 1
  | .sex => 2
  | .religiousBelief => 3

@[legal_model]
def allGrounds : List DiscriminationGround :=
  [.ethnicity, .race, .sex, .religiousBelief]

/-- 用工方陈述的拒绝理由：或落入第 12 条列举，或属于未列举事由。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive StatedGround where
  | enumerated (g : DiscriminationGround)
  | otherReason (label : String)
  deriving DecidableEq, Repr, Inhabited

@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art12Ruling where
  | prohibitedByArt12 (g : DiscriminationGround) -- 属第 12 条禁止的歧视
  | requireOtherSource (label : String)         -- 未列举事由，须另循法源核定
  deriving DecidableEq, Repr, Inhabited

/-- 第 12 条的判定：只有四项列举事由落入本条，其余一律转外部法源。 -/
@[legal_model]
def ruleArt12 : StatedGround → Art12Ruling
  | .enumerated g => Art12Ruling.prohibitedByArt12 g
  | .otherReason l => Art12Ruling.requireOtherSource l

/-- 第 12 条的等价条件：构成第 12 条意义上的歧视 ⟺ 陈述理由就是某一项列举事由。
边界：未列举事由不落入本条，也不因此变成「不构成歧视」——它只是转由外部法源核定。 -/
theorem prohibited_iff (s : StatedGround) (g : DiscriminationGround) :
    ruleArt12 s = Art12Ruling.prohibitedByArt12 g ↔ s = StatedGround.enumerated g := by
  cases s with
  | enumerated g' => cases g' <;> cases g <;> decide
  | otherReason l =>
    constructor
    · intro h; cases h
    · intro h; cases h

/-- 列举无重复：四项事由的序号两两不同。 -/
theorem groundIndex_injective {a b : DiscriminationGround} (h : groundIndex a = groundIndex b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- 无缺项：序号 0 至 3 每一个都在列举中出现，故四项事由连续列举、没有空位。 -/
theorem grounds_cover_all_indices :
    (List.range 4).all (fun i => allGrounds.any (fun g => groundIndex g == i)) = true := by
  decide

/-- 基数：第 12 条恰列四项，且列举本身无重复项。 -/
theorem grounds_cardinality : allGrounds.length = 4 ∧ allGrounds.Nodup := by
  decide

/-- 反例：未列举事由不是任何一项列举事由。故「年龄」「户籍」「婚育状况」等理由
在文义上不落入第 12 条，其是否构成歧视须另循法源（《就业促进法》等）核定。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem non_listed_reason_not_enumerated (label : String) :
    ¬ ∃ g : DiscriminationGround, StatedGround.otherReason label = StatedGround.enumerated g := by
  rintro ⟨g, h⟩
  cases h

/-! ## 第 13 条 妇女的平等就业权 -/

/-- 申请人的性别。第 13 条的保护对象是妇女，故须区分。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ApplicantSex where
  | female
  | male
  deriving DecidableEq, Repr, Inhabited

/-- 一次录用决定的判定输入。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure HiringDecision where
  applicant : ApplicantSex
  /-- 是否属国家规定的不适合妇女的工种或者岗位；`none` 表示未经核定。 -/
  jobNationallyUnsuitableForWomen : Option Bool
  refusedOnSexGround : Bool        -- 以性别为由拒绝录用
  raisedStandardOnSexGround : Bool -- 以性别为由提高录用标准
  deriving DecidableEq, Repr

@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art13Ruling where
  | violation              -- 违反第 13 条
  | exemptJobCategory      -- 属国家规定的例外工种或岗位，本条禁止不适用
  | noSexBasedAct          -- 未以性别为由，本条不构成违反
  | pendingNationalRule    -- 例外范围未经核定，不推定违反
  | outsideApplicantScope  -- 申请人非妇女，不在本条保护对象内
  deriving DecidableEq, Repr, Inhabited

/-- 第 13 条的判定顺序：先看保护对象，再看是否存在性别为理由的行为，
最后才看是否落入「国家规定的不适合妇女的工种或者岗位」的例外。 -/
@[legal_model]
def ruleArt13 (d : HiringDecision) : Art13Ruling :=
  if d.applicant = ApplicantSex.male then
    Art13Ruling.outsideApplicantScope
  else if (d.refusedOnSexGround = false) && (d.raisedStandardOnSexGround = false) then
    Art13Ruling.noSexBasedAct
  else
    match d.jobNationallyUnsuitableForWomen with
    | none => Art13Ruling.pendingNationalRule
    | some true => Art13Ruling.exemptJobCategory
    | some false => Art13Ruling.violation

/-- 第 13 条的等价条件：违反 ⟺ 申请人为妇女 ∧ 存在以性别为由的拒绝录用或提高标准行为
∧ 该工种或岗位不属国家规定的例外。
边界：三个要件必须同时成立；例外范围未核定时不能直接判定违反。 -/
theorem violation_iff (d : HiringDecision) :
    ruleArt13 d = Art13Ruling.violation ↔
      d.applicant = ApplicantSex.female ∧
      (d.refusedOnSexGround = true ∨ d.raisedStandardOnSexGround = true) ∧
      d.jobNationallyUnsuitableForWomen = some false := by
  obtain ⟨a, j, r, u⟩ := d
  cases j with
  | none => cases a <;> cases r <;> cases u <;> simp [ruleArt13]
  | some v => cases v <;> (cases a <;> cases r <;> cases u <;> simp [ruleArt13])

/-- 反例：属国家规定的不适合妇女的工种或者岗位的，即使以性别为由拒绝录用妇女，
也不落入第 13 条的禁止（文义例外）。 -/
theorem exempt_category_not_violation :
    ruleArt13 ⟨ApplicantSex.female, some true, true, true⟩ =
      Art13Ruling.exemptJobCategory := by
  decide

/-- 反例：例外范围未经核定时，既不判定违反、也不判定合法，而是待核。
「国家规定」是外部要件，不能由本模块推定。 -/
theorem pending_national_rule_not_violation :
    ruleArt13 ⟨ApplicantSex.female, none, true, false⟩ = Art13Ruling.pendingNationalRule ∧
    ruleArt13 ⟨ApplicantSex.female, none, true, false⟩ ≠ Art13Ruling.violation := by
  refine ⟨by decide, by decide⟩

/-- 第 13 条禁止的是两项独立行为：「拒绝录用妇女」与「提高对妇女的录用标准」，
任一单独出现即构成违反，不需要两者并存。 -/
theorem each_prohibited_act_stands_alone :
    ruleArt13 ⟨ApplicantSex.female, some false, true, false⟩ = Art13Ruling.violation ∧
    ruleArt13 ⟨ApplicantSex.female, some false, false, true⟩ = Art13Ruling.violation ∧
    ruleArt13 ⟨ApplicantSex.female, some false, true, true⟩ = Art13Ruling.violation := by
  refine ⟨by decide, by decide, by decide⟩

/-- 反例：未以性别为由的拒绝（例如以不符合岗位技能要求为由）不落入第 13 条，
即使申请人是妇女且该岗位并非国家规定的例外。 -/
theorem refusal_on_other_ground_not_art13 :
    ruleArt13 ⟨ApplicantSex.female, some false, false, false⟩ = Art13Ruling.noSexBasedAct := by
  decide

/-- 体系一致性：对男子的性别歧视不落入第 13 条（本条保护对象为妇女），
但「性别」是第 12 条列举的事由，故仍构成第 12 条意义上的就业歧视。
两条在同法内部互补，不需要扩张第 13 条的保护对象。 -/
theorem male_refusal_art12_not_art13 :
    ruleArt13 ⟨ApplicantSex.male, some false, true, true⟩ = Art13Ruling.outsideApplicantScope ∧
    ruleArt12 (StatedGround.enumerated DiscriminationGround.sex) =
      Art12Ruling.prohibitedByArt12 DiscriminationGround.sex := by
  refine ⟨by decide, by decide⟩

/-! ## 第 14 条 三类人员的特别规定转致 -/

/-- 第 14 条列举的三类人员，顺序照录原文。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ProtectedGroup where
  | disabled             -- 残疾人
  | ethnicMinority       -- 少数民族人员
  | retiredServiceMember -- 退出现役的军人
  deriving DecidableEq, Repr, Inhabited

@[legal_model]
def groupIndex : ProtectedGroup → Nat
  | .disabled => 0
  | .ethnicMinority => 1
  | .retiredServiceMember => 2

@[legal_model]
def allGroups : List ProtectedGroup := [.disabled, .ethnicMinority, .retiredServiceMember]

/-- 求职者所属群体的陈述：或为第 14 条列举的三类，或为其他群体。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive StatedGroup where
  | listed (g : ProtectedGroup)
  | notListed (label : String)
  deriving DecidableEq, Repr, Inhabited

@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure GroupEmployment where
  group : ProtectedGroup
  /-- 法律、法规对该群体是否有特别规定；`none` 表示未经核定。 -/
  specialRuleInLawOrRegulation : Option Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art14Ruling where
  | referToSpecialRule   -- 转致：从其规定（实体内容由特别法源提供）
  | generalRulesApply    -- 无特别规定，适用本法普通规则
  | pendingSpecialRule   -- 是否有特别规定未经核定
  deriving DecidableEq, Repr, Inhabited

/-- 第 14 条的判定：仅当法律法规确有特别规定时才转致。 -/
@[legal_model]
def ruleArt14 (e : GroupEmployment) : Art14Ruling :=
  match e.specialRuleInLawOrRegulation with
  | none => Art14Ruling.pendingSpecialRule
  | some true => Art14Ruling.referToSpecialRule
  | some false => Art14Ruling.generalRulesApply

/-- 第 14 条的等价条件：转致 ⟺ 该群体属三类列举 ∧ 法律法规确有特别规定。
边界：三类人员若法律法规没有特别规定，仍适用本法的普通规则，不产生优待。 -/
theorem refer_iff (e : GroupEmployment) :
    ruleArt14 e = Art14Ruling.referToSpecialRule ↔
      e.specialRuleInLawOrRegulation = some true := by
  obtain ⟨g, r⟩ := e
  cases r with
  | none => cases g <;> simp [ruleArt14]
  | some v => cases v <;> (cases g <;> simp [ruleArt14])

/-- 列举无重复：三类人员的序号两两不同。 -/
theorem groupIndex_injective {a b : ProtectedGroup} (h : groupIndex a = groupIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- 无缺项：序号 0 至 2 每一个都在列举中出现。 -/
theorem groups_cover_all_indices :
    (List.range 3).all (fun i => allGroups.any (fun g => groupIndex g == i)) = true := by
  decide

/-- 反例：未列举群体不是三类人员中的任何一类。故妇女、长期失业人员等不适用第 14 条的转致，
妇女的平等就业另由第 13 条处理（同法内部不重复设权）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem non_listed_group_outside_art14 (label : String) :
    ¬ ∃ g : ProtectedGroup, StatedGroup.notListed label = StatedGroup.listed g := by
  rintro ⟨g, h⟩
  cases h

/-- 转致条款不自行确立实体规则：「从其规定」的结论来自特别法源，
本模块只判定是否转致，不推定转致后的实体内容。 -/
@[legal_model]
def settlesSubstance : Art14Ruling → Bool
  | .referToSpecialRule => false
  | .generalRulesApply => true
  | .pendingSpecialRule => false

/-- 第 14 条的结论性质：有特别规定时转致且不确立实体内容；无特别规定时才落入本法普通规则。
边界：两种情况互斥，故「从其规定」不能被当作「本法另有优待」。 -/
theorem refer_does_not_settle_substance (g : ProtectedGroup) :
    settlesSubstance (ruleArt14 ⟨g, some true⟩) = false ∧
    settlesSubstance (ruleArt14 ⟨g, some false⟩) = true ∧
    ruleArt14 ⟨g, some true⟩ ≠ ruleArt14 ⟨g, some false⟩ := by
  cases g <;> decide

/-! ## 第 15 条 最低就业年龄（不重复建模）

第 15 条第 1 款「禁止用人单位招用未满十六周岁的未成年人」与第 2 款「文艺、体育和特种工艺单位
招用未满十六周岁的未成年人，必须遵守国家有关规定，并保障其接受义务教育的权利」的模型已存在于
`CnLaw/Semantics/Social/LaborContract/ChildLaborHiring.lean`（namespace `CnLaw.Semantics.ChildLaborHiring`）。

差异说明，避免重复与口径分裂：

1. 该模块以《禁止使用童工规定》（国务院令第 364 号）第 2 条第 1 款、第 13 条第 1 款为主要依据，
   并用 `specialCraftUnit` 字段承接《劳动法》第 15 条第 2 款的特种工艺单位情形；
   其判定入口是「已确认属于用人单位招用的情形」，与本条「用人单位招用」的文义一致。
2. 该模块把「身心健康保护」与「接受义务教育的权利」作为两项独立核验义务
   （`healthProtected`、`educationProtected`），对应第 15 条第 2 款「保障其接受义务教育的权利」
   与《禁止使用童工规定》第 13 条的健康保障要求；本模块不重设这两项要件。
3. 该模块以 `Option Nat` 表示年龄，未知即待核；本模块不重复 16 周岁的阈值判定，
   也不重设「文艺、体育、特种工艺」三类的归属判断。
4. 本模块仅记录一处文义观察而不建定理：第 15 条第 2 款要求「遵守国家有关规定」，
   审批手续的具体要求须由该模块之外的国务院规定核定，属外部要件。

因此本模块第 15 条定理数为 0，判定一律委由上述既有模型。
-/

/-! ## 骨架锚点 -/

/-- 建模对象与语料骨架的一致性锚点：第 10 至 15 条的条号与款数。
边界：第 10 条三款、第 11 至 14 条各一款、第 15 条两款；
若骨架重建后款数变化，本定理即失败，提示需重新核对语料。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem skeleton_anchor :
    (CnLaw.Generated.LaborLaw.sec_10 : Sec).articleNo = 10 ∧
    CnLaw.Generated.LaborLaw.sec_10.subs.length = 3 ∧
    CnLaw.Generated.LaborLaw.sec_11.subs.length = 1 ∧
    CnLaw.Generated.LaborLaw.sec_12.subs.length = 1 ∧
    CnLaw.Generated.LaborLaw.sec_13.subs.length = 1 ∧
    CnLaw.Generated.LaborLaw.sec_14.subs.length = 1 ∧
    CnLaw.Generated.LaborLaw.sec_15.subs.length = 2 ∧
    CnLaw.Generated.LaborLaw.sec_15.status = Status.inForce := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨12, 0⟩, "1"⟩
  quotation := "劳动者就业，不因民族、种族、性别、宗教信仰不同而受歧视。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (allChannels, allGovernmentTiers, allGrounds, allGroups, channelSubject, dutyBoundUnderArt11, groundIndex, groupIndex, ruleArt12, ruleArt13, ruleArt14, ruleUnitPromotion, settlesSubstance)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 10 至 14 条核对就业促进的平等原则与反歧视事由"
      scopeNote := "第 12 条列举的四项反歧视事由为封闭列举，不扩及未列事由"
      assumptions := ["歧视事由限于该条列举的四项"]
      externalFacts := ["具体就业机会的取得事实与差别对待事由"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawEmploymentPromotion
