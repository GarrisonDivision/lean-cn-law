import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Semantics.Social.TradeUnions.UnionSupervisionFinance

/-!
# CnLaw.Semantics.LaborLawSafety — 《中华人民共和国劳动法》第六章「劳动安全卫生」（第 52 至 57 条）

依据语料 `corpus/labor_law.md`：第六章标题在第 265 行，正文第 267 至 281 行。条文要点
（逐字对照语料）：

- 第五十二条：「用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，
  对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。」
- 第五十三条第一款：「劳动安全卫生设施必须符合国家规定的标准。」第二款：「新建、改建、扩建
  工程的劳动安全卫生设施必须与主体工程同时设计、同时施工、同时投入生产和使用。」
- 第五十四条：「用人单位必须为劳动者提供符合国家规定的劳动安全卫生条件和必要的劳动防护用品，
  对从事有职业危害作业的劳动者应当定期进行健康检查。」
- 第五十五条：「从事特种作业的劳动者必须经过专门培训并取得特种作业资格。」
- 第五十六条第一款：「劳动者在劳动过程中必须严格遵守安全操作规程。」第二款：「劳动者对用人
  单位管理人员违章指挥、强令冒险作业，有权拒绝执行；对危害生命安全和身体健康的行为，有权
  提出批评、检举和控告。」
- 第五十七条：「国家建立伤亡事故和职业病统计报告和处理制度。县级以上各级人民政府劳动行政部门、
  有关部门和用人单位应当依法对劳动者在劳动过程中发生的伤亡事故和劳动者的职业病状况，进行
  统计、报告和处理。」

## 建模边界

1. **标准与分级属技术标准**：国家劳动安全卫生规程与标准的具体指标、职业危害的程度分级、
   健康检查的周期上限、特种作业的目录与考核办法，均属技术标准或行政规范，本模块一律以外部
   参数（`Bool` 或 `Nat` 上限）承载，不建模其数值。
2. **「三同时」结构复用工会法侧定义**：`ThreeSimultaneous` 与 `threeSimultaneousMet`、
   `missing_link_fails` 直接 import 自
   `CnLaw/Semantics/Social/TradeUnions/UnionSupervisionFinance.lean`（工会法第 24 条），本模块
   **不重复定义**该结构。两法的规范角色不同：本条第 2 款对**用人单位**课以「同时设计、同时
   施工、同时投入生产和使用」的作为义务（模态见 `art53Modality`），工会法第 24 条对**工会**
   配置监督权并以单位「认真处理、书面通知工会」为回应义务（`unionArt24Modality`）。结构相同
   只说明两法读取同一组事实，**不构成跨法规范合并**：本模块不声称任何一条结论可由另一法推出，
   跨法效果须由各自条文分别适用。
3. **第 56 条的主体**：拒绝执行权、批评检举控告权的主体是**劳动者本人**（`art56Holder`），
   与工会法第 25 条工会建议权的主体（`unionArt25Holder`）不同，本模块不合并两者。
   `refusal_right_survives_own_breach` 反映本模块的建模选择（第 56 条两款并列、义务违反不消灭
   第二款权利），属解释性判断，不属跨法结论。
4. **行为义务与结果分离**：第 52 条课的是建立、执行、教育三项行为义务，「防止事故、减少职业
   危害」是立法目的，不是结果保证；`measures_do_not_determine_result` 显性刻画这一点，避免以
   事故结果反推第 52 条被违反，也避免以三要件齐备免除第 57 条的统计报告处理义务。
5. **事故与职业病的实体认定**（是否构成伤亡事故、是否属职业病、等级与待遇）不在本条射程，
   由《生产安全事故报告和调查处理条例》《职业病防治法》与工伤保险制度处理；本模块只判
   「统计、报告、处理」三动作是否齐备。
-/

open CnLaw.Semantics.TradeUnionSupervisionFinance
  (ThreeSimultaneous threeSimultaneousMet missing_link_fails)

namespace CnLaw.Semantics.LaborLawSafety

/-! ## 零、条文锚点 -/

/-- 第五十二条骨架条目（语料第 267 行）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article52 : Sec := Generated.LaborLaw.sec_52

/-- 第五十三条骨架条目（语料第 269 行，两款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article53 : Sec := Generated.LaborLaw.sec_53

/-- 第五十四条骨架条目（语料第 273 行）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article54 : Sec := Generated.LaborLaw.sec_54

/-- 第五十五条骨架条目（语料第 275 行）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article55 : Sec := Generated.LaborLaw.sec_55

/-- 第五十六条骨架条目（语料第 277 行，两款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article56 : Sec := Generated.LaborLaw.sec_56

/-- 第五十七条骨架条目（语料第 281 行）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article57 : Sec := Generated.LaborLaw.sec_57

/-! ## 一、第五十二条：三项行为义务与结果的关系 -/

/-- 第 52 条的三项行为义务：建立、健全制度；严格执行国家规程与标准；对劳动者进行安全卫生
教育。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure SafetySystem where
  hasRules : Bool
  enforcesStandards : Bool
  workerEducation : Bool
  deriving DecidableEq, Repr

/-- 第 52 条的履行状态：三项行为义务全部到位才算履行。 -/
@[legal_model]
def Art52DutiesMet (s : SafetySystem) : Prop :=
  s.hasRules = true ∧ s.enforcesStandards = true ∧ s.workerEducation = true

/-- 任一项行为义务缺失即未履行第 52 条：建立制度、执行标准、安全教育三者并列，缺一不可由
其余两项补齐。 -/
theorem any_duty_missing_fails (s : SafetySystem)
    (h : s.hasRules = false ∨ s.enforcesStandards = false ∨ s.workerEducation = false) :
    ¬ Art52DutiesMet s := by
  intro hc
  unfold Art52DutiesMet at hc
  rcases h with h | h | h
  · rw [h] at hc
    exact absurd hc.1 (by decide)
  · rw [h] at hc
    exact absurd hc.2.1 (by decide)
  · rw [h] at hc
    exact absurd hc.2.2 (by decide)

/-- 制度履行与事故结果的事实组合：制度侧三项义务与劳动过程是否发生事故是相互独立的事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure SafetyOutcome where
  system : SafetySystem
  accidentOccurred : Bool
  deriving DecidableEq, Repr

/-- 第 52 条是行为义务，不保证结果：存在三项行为义务全部履行而劳动过程仍发生事故的事实组合。
故不能以事故结果反推本条被违反，也不能以三要件齐备免除第 57 条的统计、报告、处理义务。 -/
theorem measures_do_not_determine_result :
    ∃ o : SafetyOutcome, Art52DutiesMet o.system ∧ o.accidentOccurred = true :=
  ⟨⟨⟨true, true, true⟩, true⟩, ⟨rfl, rfl, rfl⟩, rfl⟩

/-! ## 二、第五十三条：设施标准与「三同时」（复用工会法侧结构） -/

/-- 第 53 条的事实：设施是否符合国家规定的标准（技术标准由外部核定），以及新建、改建、扩建
工程的三同时环节。三同时结构取自
`CnLaw/Semantics/Social/TradeUnions/UnionSupervisionFinance.lean`（工会法第 24 条）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art53Facts where
  facilityMeetsStandard : Bool
  links : ThreeSimultaneous
  deriving DecidableEq, Repr

/-- 第 53 条合规：设施符合国家标准，且三同时三环节全部到位。两款并行，不可互相替代。 -/
@[legal_model]
def Art53Compliant (f : Art53Facts) : Prop :=
  f.facilityMeetsStandard = true ∧ threeSimultaneousMet f.links

/-- 设施不达标准即违反第 53 条第一款，即使三同时三环节全部到位：第一款（设施标准）与第二款
（三同时）是两项独立要求。 -/
theorem facility_standard_breach_fails (links : ThreeSimultaneous) :
    ¬ Art53Compliant ⟨false, links⟩ := by
  intro hc
  unfold Art53Compliant at hc
  exact absurd hc.1 (by simp)

/-- 「三同时」是合取而非析取：三个环节中任意两个到位、缺第三个仍不满足第 53 条第二款，
不存在「三选二」的合规组合。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem two_of_three_insufficient :
    ¬ threeSimultaneousMet ⟨true, true, false⟩ ∧
      ¬ threeSimultaneousMet ⟨true, false, true⟩ ∧
      ¬ threeSimultaneousMet ⟨false, true, true⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (intro h; unfold threeSimultaneousMet at h; simp_all)

/-- 设施达标而缺任一环节即违反第 53 条：本定理直接复用工会法侧 `missing_link_fails` 的结构
结论，说明两侧读取同一组三同时事实；规范后果仍分别适用，本定理不主张跨法推论。 -/
theorem link_missing_fails (f : Art53Facts)
    (h : f.links.design = false ∨ f.links.construction = false ∨
      f.links.commissioning = false) :
    ¬ Art53Compliant f := by
  intro hc
  unfold Art53Compliant at hc
  exact missing_link_fails f.links h hc.2

/-- 同一「三同时」结构在两部法律下的规范模态。本类型只标注角色，不承载跨法推论。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Modality where
  /-- 对用人单位课以作为义务（劳动法第 53 条第 2 款：「必须」）。 -/
  | employerMustDo
  /-- 对工会配置监督权（工会法第 24 条：「监督」「提出意见」，单位应认真处理并书面通知）。 -/
  | unionSupervises
  deriving DecidableEq, Repr

/-- 劳动法第 53 条第 2 款在三同时结构上的模态：单位的作为义务。 -/
@[legal_model]
def art53Modality : Modality := .employerMustDo

/-- 工会法第 24 条在同一结构上的模态：工会的监督权。 -/
@[legal_model]
def unionArt24Modality : Modality := .unionSupervises

/-- 两项规范的模态取值不同：劳动法第 53 条第 2 款给单位设定作为义务，工会法第 24 条给工会
设定监督权。

本定理只固定**两个模态取值不同**这一事实。「两条引用同一结构」是本模块对两条原文事项的
描述（见上文第 53 条与工会法第 24 条的对照），不是本定理的命题内容——早先的定理名
`same_structure_different_subject` 声称了命题里没有的东西，已改。 -/
theorem modalities_differ_across_statutes : art53Modality ≠ unionArt24Modality := by
  decide

/-- 三同时结构的三项要素（第 53 条第 2 款）：同时设计、同时施工、同时投入生产和使用。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ThreeSimultaneousElements where
  /-- 安全卫生设施与主体工程同时设计。 -/
  design : Bool
  /-- 同时施工。 -/
  construction : Bool
  /-- 同时投入生产和使用。 -/
  commissioning : Bool
  deriving DecidableEq, Repr

/-- 结构是否落实：只看三项要素是否都做到。工会是否监督过**不进入**这一判定——这是第 53 条
    第 2 款给单位设义务、而非给工会设义务的直接后果。 -/
@[legal_model]
def structureFulfilled (t : ThreeSimultaneousElements) : Prop :=
  t.design = true ∧ t.construction = true ∧ t.commissioning = true

/-- **监督不替代履行**：三要素缺任一，结构即未落实，与工会是否已行使监督权无关。这是两条
    规范模态不同的实际后果，也是「不能把工会的监督权当作单位的履行」的形式表述——早先只用
    两个枚举值不等来承载这一点，命题里没有这个内容。 -/
theorem supervision_does_not_satisfy_the_duty (t : ThreeSimultaneousElements)
    (h : t.design = false ∨ t.construction = false ∨ t.commissioning = false) :
    ¬ structureFulfilled t := by
  obtain ⟨d, c, m⟩ := t
  simp only [structureFulfilled] at h ⊢
  rcases h with h | h | h <;> simp [h]

/-- 三要素全部到位才算落实，且此时与工会是否监督无关。 -/
theorem all_elements_fulfil_without_supervision :
    structureFulfilled ⟨true, true, true⟩ := by
  simp [structureFulfilled]

/-! ## 三、第五十四条：安全卫生条件、防护用品与定期健康检查 -/

/-- 第 54 条的事实：是否提供符合国家规定的劳动安全卫生条件、是否提供必要的劳动防护用品、
岗位是否存在职业危害、以及定期健康检查距上次检查的间隔日数。间隔上限由技术标准规定，
故以 `Option Nat` 承载，`none` 表示未核定或未检查。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art54Facts where
  conditionsMet : Bool
  ppeProvided : Bool
  occupationalHazard : Bool
  lastExamGapDays : Option Nat
  deriving DecidableEq, Repr

/-- 定期健康检查的合规判据：必须存在已核定的检查间隔且不超过外部给定的上限。证据不足
（`none`）不得推定为合规。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def PeriodicExamOk (maxGapDays : Nat) (f : Art54Facts) : Prop :=
  ∃ g, f.lastExamGapDays = some g ∧ g ≤ maxGapDays

/-- 第 54 条合规：条件达标、防护用品到位，且存在职业危害时必须满足定期健康检查。 -/
@[legal_model]
def Art54Compliant (maxGapDays : Nat) (f : Art54Facts) : Prop :=
  f.conditionsMet = true ∧ f.ppeProvided = true ∧
    (f.occupationalHazard = true → PeriodicExamOk maxGapDays f)

/-- 有职业危害而检查记录缺失即违反第 54 条：`none`（未检查或未核定）不能作为合规证据，
本条对从事有职业危害作业的劳动者课的是定期检查义务。 -/
theorem hazard_without_exam_fails (m : Nat) (c p : Bool) :
    ¬ Art54Compliant m ⟨c, p, true, none⟩ := by
  intro hc
  unfold Art54Compliant at hc
  have h3 : PeriodicExamOk m ⟨c, p, true, none⟩ := hc.2.2 rfl
  unfold PeriodicExamOk at h3
  obtain ⟨g, hg, _⟩ := h3
  simp at hg

/-- 无职业危害岗位不承担定期健康检查义务：第 54 条第三项义务以「从事有职业危害作业」为前提，
对普通岗位课以同样检查义务即超出本条射程。 -/
theorem no_hazard_no_exam_duty (m : Nat) :
    Art54Compliant m ⟨true, true, false, none⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  exact absurd h (by decide)

/-- 检查间隔恰等于技术标准上限即合规：第 54 条的「定期」以上限为界，等号在合法侧。 -/
theorem exam_gap_at_limit_ok (m : Nat) :
    Art54Compliant m ⟨true, true, true, some m⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  intro _
  exact ⟨m, rfl, Nat.le_refl m⟩

/-- 检查间隔超上限 1 日即不合第 54 条：定期健康检查的「定期」是可失败的日数边界，不是
「检查过即可」的一次性要求。 -/
theorem exam_gap_one_over_fails (m : Nat) :
    ¬ Art54Compliant m ⟨true, true, true, some (m + 1)⟩ := by
  intro hc
  unfold Art54Compliant at hc
  have h3 : PeriodicExamOk m ⟨true, true, true, some (m + 1)⟩ := hc.2.2 rfl
  unfold PeriodicExamOk at h3
  obtain ⟨g, hg, hle⟩ := h3
  simp only [Option.some.injEq] at hg
  omega

/-- 条件达标而未提供必要的劳动防护用品即违反第 54 条：防护用品义务独立于安全卫生条件义务，
两项不得互相替代。 -/
theorem ppe_missing_fails (m : Nat) (hazard : Bool) (gap : Option Nat) :
    ¬ Art54Compliant m ⟨true, false, hazard, gap⟩ := by
  intro hc
  unfold Art54Compliant at hc
  exact absurd hc.2.1 (by simp)

/-! ## 四、第五十五条：特种作业的资格前置 -/

/-- 第 55 条的两项要件：经过专门培训、取得特种作业资格。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure SpecialOperationWorker where
  trained : Bool
  qualified : Bool
  deriving DecidableEq, Repr

/-- 第 55 条的允许上岗条件：两项要件同时具备。 -/
@[legal_model]
def MayWorkAtSpecialOperation (w : SpecialOperationWorker) : Prop :=
  w.trained = true ∧ w.qualified = true

/-- 资格前置：未取得特种作业资格的劳动者不得上岗，且该禁止不因已受培训而解除——培训到位但
无资格（`⟨true, false⟩`）与两项皆无（`⟨false, false⟩`）均不得上岗。 -/
theorem qualification_is_precondition :
    ¬ MayWorkAtSpecialOperation ⟨true, false⟩ ∧
      ¬ MayWorkAtSpecialOperation ⟨false, false⟩ := by
  refine ⟨?_, ?_⟩ <;> (intro h; unfold MayWorkAtSpecialOperation at h; simp_all)

/-- 持证而无培训记录亦不得上岗：第 55 条字面并列「经过专门培训」与「取得特种作业资格」两项，
本模型不把持证推定为已完成培训。交叉核验培训记录属外部核查事项。 -/
theorem certificate_alone_insufficient : ¬ MayWorkAtSpecialOperation ⟨false, true⟩ := by
  intro h
  unfold MayWorkAtSpecialOperation at h
  exact absurd h.1 (by decide)

/-! ## 五、第五十六条：遵守规程、拒绝权与批评检举控告权 -/

/-- 第 56 条的事实：劳动者是否遵守安全操作规程、被拒绝执行的指令是否属违章指挥或强令冒险
作业（外部认定）、是否拒绝执行、是否提出批评检举控告。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art56Facts where
  followedRules : Bool
  orderIsUnlawfulOrRisky : Bool
  refused : Bool
  raisedComplaint : Bool
  deriving DecidableEq, Repr

/-- 第 56 条第一款的劳动者义务。 -/
@[legal_model]
def RuleDutyMet (f : Art56Facts) : Prop := f.followedRules = true

/-- 第 56 条第二款的拒绝权：对违章指挥、强令冒险作业有权拒绝执行。拒绝的合法性取决于指令
性质，不取决于拒绝造成的后果。 -/
@[legal_model]
def RefusalLawful (f : Art56Facts) : Prop :=
  f.refused = true ∧ f.orderIsUnlawfulOrRisky = true

/-- 违纪认定：只有在指令合法时拒绝执行才可能构成违纪—第 56 条第二款把对违章指挥、强令冒险
作业的拒绝排除在违纪之外。 -/
@[legal_model]
def RefusalIsMisconduct (f : Art56Facts) : Prop :=
  f.refused = true ∧ f.orderIsUnlawfulOrRisky = false

/-- 依第 56 条第二款拒绝执行不构成违纪：两项认定（拒绝权成立、构成违纪）在同一事实组合上
互斥，用人单位不能以「不服从管理」处理该拒绝。 -/
theorem lawful_refusal_not_misconduct (f : Art56Facts) (h : RefusalLawful f) :
    ¬ RefusalIsMisconduct f := by
  intro hm
  unfold RefusalLawful at h
  unfold RefusalIsMisconduct at hm
  rw [h.2] at hm
  exact absurd hm.2 (by decide)

/-- 两款相互独立：劳动者自身违反安全操作规程（第一款义务未履行）不减损其第二款拒绝权。
此为本模块对第 56 条两款并列结构的建模选择（解释性判断），不属跨法结论。 -/
theorem refusal_right_survives_own_breach :
    RefusalLawful ⟨false, true, true, false⟩ ∧
      ¬ RuleDutyMet ⟨false, true, true, false⟩ := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro h
  unfold RuleDutyMet at h
  exact absurd h (by decide)

/-- 拒绝权与批评检举控告权相互独立：存在只拒绝未检举的事实组合（第一支）与只检举未拒绝的
事实组合（第二、三支）。两者不是同一权利的两种表述，任一不能吸收另一。 -/
theorem complaint_and_refusal_independent :
    RefusalLawful ⟨true, true, true, false⟩ ∧
      ¬ RefusalLawful ⟨true, true, false, true⟩ ∧
      (⟨true, true, false, true⟩ : Art56Facts).raisedComplaint = true := by
  refine ⟨⟨rfl, rfl⟩, ?_, rfl⟩
  intro h
  unfold RefusalLawful at h
  exact absurd h.1 (by decide)

/-- 权利主体：第 56 条第二款的拒绝权与批评检举控告权属于**劳动者本人**；工会法第 25 条的
建议权（含建议组织撤离）属于**工会**。两者主体不同，不能互相替代或合并认定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive RightHolder where
  | worker
  | union
  deriving DecidableEq, Repr

/-- 第 56 条的权利主体。 -/
@[legal_model]
def art56Holder : RightHolder := .worker

/-- 工会法第 25 条的权利主体（对照用，不表示本模块证成工会法条文）。 -/
@[legal_model]
def unionArt25Holder : RightHolder := .union

/-- 两个权利主体不同：第 56 条第 2 款的拒绝权属于劳动者本人，工会法第 25 条的建议权属于工会。

本定理只固定**两个主体取值不同**这一事实；「不能互相替代」的实质内容是下一条定理。 -/
theorem right_holders_differ : art56Holder ≠ unionArt25Holder := by
  decide

/-- 两项权利的发生状态：劳动者是否拒绝执行 × 工会是否提出建议。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure RightsOccurrence where
  /-- 劳动者是否拒绝执行（第 56 条第 2 款）。 -/
  workerRefused : Bool
  /-- 工会是否提出建议（工会法第 25 条，作对照）。 -/
  unionAdvised : Bool
  deriving DecidableEq, Repr

/-- 劳动者拒绝权是否以工会先行建议为前提。第 56 条第 2 款原文为「有权拒绝执行」，无任何
    「经工会建议」的限定。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def workerRefusalRequiresUnionAdvice : Bool := false

/-- 工会建议是否以劳动者已拒绝为前提。工会法第 25 条原文为「有权提出解决的建议」，以工会
    发现情形为触发，不以劳动者先行拒绝为条件。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def unionAdviceRequiresWorkerRefusal : Bool := false

/-- 一个发生状态是否可行：只有当某权利以另一权利为前提、而该前提未满足时才不可行。 -/
@[legal_model]
def occurrenceFeasible (o : RightsOccurrence) : Prop :=
  (workerRefusalRequiresUnionAdvice = true → o.unionAdvised = true) ∧
    (unionAdviceRequiresWorkerRefusal = true → o.workerRefused = true)

/-- **互不为前提**：四种发生组合全部可行——劳动者未待工会建议即拒绝、工会未待劳动者拒绝
    即建议、两者都发生、两者都不发生，都不被排除。这就是「不能互相替代」的形式表述：任何
    一方的发生都不以另一方为条件，因此也不构成对方的替代。 -/
theorem rights_are_mutually_independent (o : RightsOccurrence) : occurrenceFeasible o := by
  obtain ⟨w, u⟩ := o
  unfold occurrenceFeasible workerRefusalRequiresUnionAdvice unionAdviceRequiresWorkerRefusal
  simp

/-- 前提缺失的直接后果：工会建议为假时，劳动者仍可拒绝（不因缺工会建议而受阻）。 -/
theorem refusal_without_union_advice_is_feasible :
    occurrenceFeasible ⟨true, false⟩ :=
  rights_are_mutually_independent ⟨true, false⟩

/-- 对称方向：劳动者未拒绝时，工会仍可提出建议。 -/
theorem advice_without_refusal_is_feasible :
    occurrenceFeasible ⟨false, true⟩ :=
  rights_are_mutually_independent ⟨false, true⟩

/-! ## 六、第五十七条：伤亡事故与职业病的统计、报告、处理 -/

/-- 第 57 条的义务主体：县级以上人民政府劳动行政部门、有关部门、用人单位。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art57Subject where
  /-- 县级以上各级人民政府劳动行政部门。 -/
  | laborAdministration
  /-- 有关部门。 -/
  | relatedDepartment
  /-- 用人单位。 -/
  | employer
  deriving DecidableEq, Repr

/-- 第 57 条的三类义务主体清单。 -/
@[legal_model]
def allArt57Subjects : List Art57Subject :=
  [.laborAdministration, .relatedDepartment, .employer]

/-- 一个主体的履行记录：统计、报告、处理三个动作是否完成。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art57Record where
  subject : Art57Subject
  statistics : Bool
  report : Bool
  handling : Bool
  deriving DecidableEq, Repr

/-- 第 57 条合规：统计、报告、处理三动作齐备。 -/
@[legal_model]
def Art57Compliant (r : Art57Record) : Prop :=
  r.statistics = true ∧ r.report = true ∧ r.handling = true

/-- 主体穷尽性：第 57 条的三类义务主体构成封闭清单，任何义务主体都在其中。 -/
theorem subjects_exhaustive (s : Art57Subject) : s ∈ allArt57Subjects := by
  cases s <;> decide

/-- 三动作缺一即不合第 57 条：统计、报告、处理是并列动作，缺任一项都使该主体未履行本条，
不能以其余两项完成主张合规。 -/
theorem missing_action_fails (r : Art57Record)
    (h : r.statistics = false ∨ r.report = false ∨ r.handling = false) :
    ¬ Art57Compliant r := by
  intro hc
  unfold Art57Compliant at hc
  rcases h with h | h | h
  · rw [h] at hc
    exact absurd hc.1 (by decide)
  · rw [h] at hc
    exact absurd hc.2.1 (by decide)
  · rw [h] at hc
    exact absurd hc.2.2 (by decide)

/-- 只统计不足以合规：第 57 条要求「统计、报告、处理」三项，仅完成统计而未报告、未处理仍
违反本条（制度的三环节不可压缩为数据收集）。 -/
theorem statistics_alone_insufficient :
    ¬ Art57Compliant ⟨.employer, true, false, false⟩ :=
  missing_action_fails _ (Or.inr (Or.inl rfl))

/-- 义务主体之间不互相替代：劳动行政部门已完整履行统计、报告、处理，不使未统计的用人单位
合规。第 57 条对三类主体分别课义务，任一主体的履行不能免除其他主体的义务。 -/
theorem employer_duty_independent :
    Art57Compliant ⟨.laborAdministration, true, true, true⟩ ∧
      ¬ Art57Compliant ⟨.employer, false, true, true⟩ := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  intro h
  unfold Art57Compliant at h
  exact absurd h.1 (by decide)

/-! ## 七、章级合取：第六章四项单位义务不可互相替代 -/

/-- 第六章的章级状态：制度（第 52 条）、设施与三同时（第 53 条）、条件与防护与检查
（第 54 条）、特种作业资格覆盖（第 55 条）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ChapterSixState where
  system : SafetySystem
  facility : Art53Facts
  conditions : Art54Facts
  /-- 使用特种作业人员的岗位是否均已合格（`true` 表示不存在未持证上岗）。 -/
  specialOpsCovered : Bool
  deriving DecidableEq, Repr

/-- 第六章对用人单位要求的合取：四项义务全部到位。 -/
@[legal_model]
def ChapterSixMet (maxGapDays : Nat) (s : ChapterSixState) : Prop :=
  Art52DutiesMet s.system ∧ Art53Compliant s.facility ∧
    Art54Compliant maxGapDays s.conditions ∧ s.specialOpsCovered = true

/-- 章级义务是合取：其余三项全部履行、仅特种作业资格未覆盖时仍不满足第六章要求。故第六章
不存在「主要义务已履行」的合规抗辩，任一项缺陷都使整章要求落空。 -/
theorem chapter_six_conjunctive (m : Nat) :
    ¬ ChapterSixMet m
      ⟨⟨true, true, true⟩, ⟨true, ⟨true, true, true⟩⟩, ⟨true, true, false, none⟩, false⟩ := by
  intro h
  unfold ChapterSixMet at h
  exact absurd h.2.2.2 (by decide)

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨52, 0⟩, "1"⟩
  quotation := "用人单位必须建立、健全劳动安全卫生制度，严格执行国家劳动安全卫生规程和标准，对劳动者进行劳动安全卫生教育，防止劳动过程中的事故，减少职业危害。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (Art52DutiesMet, Art53Compliant, Art54Compliant, Art57Compliant, ChapterSixMet, MayWorkAtSpecialOperation, RefusalIsMisconduct, RefusalLawful, RuleDutyMet, allArt57Subjects, art53Modality, art56Holder, occurrenceFeasible, structureFulfilled, unionArt24Modality, unionArt25Holder)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 52 至 57 条核对劳动安全卫生的制度义务与劳动者权利"
      scopeNote := "第 52 条为制度性义务，事故认定与危害等级须由有权机关核定"
      assumptions := ["制度建立、教育记录与现场条件分别核对"]
      externalFacts := ["安全卫生制度建立情况、教育记录、事故与职业危害事实"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawSafety
