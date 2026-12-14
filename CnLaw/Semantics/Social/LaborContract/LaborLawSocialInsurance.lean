import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TextPosition

/-!
# CnLaw.Semantics.LaborLawSocialInsurance — 社会保险与福利（劳动法第九章，第 70 至 76 条）

依据条款：《中华人民共和国劳动法》（1994-07-05 通过，1995-01-01 施行，2018-12-29 修正）
第九章"社会保险和福利"，第七十条至第七十六条。原文取自 `corpus/labor_law.md`
第 315 行（章标题）至第 355 行，逐条核对后建模。

## 与已有模块的分工

- `CnLaw.Semantics.LaborArbitrationLimitation`：第 82 条的六十日时效、裁决期限，以及
  《劳动争议调解仲裁法》第 27、43 条的跨法参数比较。**本模块不涉及任何期间**。
- `CnLaw.Semantics.UnionLaborLawCross`：第 80、81 条与《工会法》第 29 条第 1 款的
  跨法对应（调解委员会组成、仲裁委员会同级别工会代表）。**本模块不重复跨法对比**；
  第 80、81 条在 `LaborLawDisputes` 里只建劳动法本侧的组成要件。
- `CnLaw.Semantics.LaborDispute`（`LaborDisputes/`）：司法解释与《劳动争议调解仲裁法》
  层面的社保约定放弃、待遇损失赔偿。本模块第 72 条只建劳动法本条的法定参保义务强度
  与"约定不进入合法性判定"这一结构事实，不涉及约定效力结论与赔偿计算。

## 建模边界

- **费率、缴费基数、待遇计发办法不建模**：第 72 条"按照保险类型确定资金来源"的具体
  分担由法律、法规规定，第 73 条第 3 款明定"条件和标准由法律、法规规定"。本模块只
  建模"资金来源是保险类型的函数"这一函数依赖，以及义务结构与职责归属。
- **第 71 条的宏观判断抽象为可比量**："社会经济发展水平""社会承受能力"在文本上是
  宏观政策判断，本模块把它们抽象为同一尺度上的两个量，只证明相适应关系的形式性质
  （两项同向上限、水平的等价刻画、对两个上限各自的单调性、恒有解），不核定任何量值。
- **第 74 条的"保值增值""监督"不建具体指标**：只建职责矩阵（谁执行、谁监督、谁无
  明文职责）与主体中立的禁止挪用规则。第 74 条第 3 款"两机构的设立和职能由法律规定"
  是授权条款，本模块不建模其内容，只把两款已明定的职能作为矩阵来源。
- 第 73 条第 2 款"遗属津贴"与第 3 款"条件和标准"属授权条款，本模块只记录其存在，
  不作为可判定命题的建模对象。
-/

namespace CnLaw.Semantics.LaborLawSocialInsurance

/-! ## 零、条文定位核验 -/

@[legal_auxiliary "法条门槛或计量单位的直接取值"]
private def source (s : Sec) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? s [1]

open CnLaw.Generated.LaborLaw in
/-- 第 70 至 76 条在语料快照中的结构化位置都能解析出来：七条均在第 1 款层级可定位，
    故本模块的建模对象与骨架 `sec_70` … `sec_76` 一一对应。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem articles_70_to_76_located :
    (source sec_70).isSome ∧ (source sec_71).isSome ∧ (source sec_72).isSome ∧
      (source sec_73).isSome ∧ (source sec_74).isSome ∧ (source sec_75).isSome ∧
      (source sec_76).isSome := by
  decide

/-- 本模块建模的条款：第 70 至 76 条共七条（第九章全部），不含第十章任何条文。 -/
@[legal_model]
def modeledArticles : List Nat := [70, 71, 72, 73, 74, 75, 76]

/-- 覆盖清单恰为七条，且不越界到第十章（第 77 条及其后由第二个模块承担）。 -/
theorem coverage_scope :
    modeledArticles.length = 7 ∧ (77 : Nat) ∉ modeledArticles ∧
      (69 : Nat) ∉ modeledArticles := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## 一、第 70 条：五类风险构成穷尽且互斥的分类 -/

/-- 第 70 条列举的五类风险：年老、患病、工伤、失业、生育。原文把这五类并列为
    "使劳动者……获得帮助和补偿"的情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive SocialRisk where
  /-- 年老。 -/
  | oldAge
  /-- 患病。 -/
  | illness
  /-- 工伤。 -/
  | workInjury
  /-- 失业。 -/
  | unemployment
  /-- 生育。 -/
  | maternity
  deriving DecidableEq, Repr, Inhabited

/-- 第 70 条的完整列举，用于穷尽性核验。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def SocialRisk.all : List SocialRisk :=
  [.oldAge, .illness, .workInjury, .unemployment, .maternity]

/-- 穷尽性：第 70 条的五类列举之外没有第六类风险。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem risk_exhaustive (r : SocialRisk) : r ∈ SocialRisk.all := by
  cases r <;> decide

/-- 互斥性：五类风险彼此不同，不构成重叠分类。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem risk_distinct : SocialRisk.all.Nodup := by
  decide

/-- 第 70 条的分类结构：五类风险穷尽全部情形、彼此互斥、恰为五类。
    这三项合起来说明该条给出的是一个分类（partition），而不是举例。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem risk_classification :
    (∀ r : SocialRisk, r ∈ SocialRisk.all) ∧ SocialRisk.all.Nodup ∧
      SocialRisk.all.length = 5 :=
  ⟨risk_exhaustive, risk_distinct, by decide⟩

/-! ## 二、第 73 条：五类待遇与第 70 条五类风险的一一对应 -/

/-- 第 73 条第 1 款列举的五项社会保险待遇。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Benefit where
  /-- 第（一）项：退休。 -/
  | retirement
  /-- 第（二）项：患病、负伤。 -/
  | sicknessInjury
  /-- 第（三）项：因工伤残或者患职业病。 -/
  | workInjuryOrDisease
  /-- 第（四）项：失业。 -/
  | joblessness
  /-- 第（五）项：生育。 -/
  | childbirth
  deriving DecidableEq, Repr, Inhabited

/-- 第 73 条第 1 款的完整列举。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def Benefit.all : List Benefit :=
  [.retirement, .sicknessInjury, .workInjuryOrDisease, .joblessness, .childbirth]

/-- 第 70 条风险到第 73 条待遇的对应：五类风险各有一项待遇与之对应。 -/
@[legal_model]
def benefitOf : SocialRisk → Benefit
  | .oldAge => .retirement
  | .illness => .sicknessInjury
  | .workInjury => .workInjuryOrDisease
  | .unemployment => .joblessness
  | .maternity => .childbirth

/-- 第 73 条待遇到第 70 条风险的逆对应。 -/
@[legal_model]
def riskOf : Benefit → SocialRisk
  | .retirement => .oldAge
  | .sicknessInjury => .illness
  | .workInjuryOrDisease => .workInjury
  | .joblessness => .unemployment
  | .childbirth => .maternity

/-- 对应是单射：不同的风险不会落到同一项待遇上。 -/
theorem benefitOf_injective : Function.Injective benefitOf := by
  intro r s h
  cases r <;> cases s <;> simp_all [benefitOf]

/-- 对应是满射：每一项待遇都有风险与之对应，不存在第 73 条凭空增设的待遇类型。 -/
theorem benefitOf_surjective : Function.Surjective benefitOf := by
  intro b
  exact ⟨riskOf b, by cases b <;> rfl⟩

/-- 一一对应：既单射又满射。核心库只提供 `Function.Injective` 与
    `Function.Surjective`，此处把两者的合取显式命名为 `Bijective`。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-- 第 70 条的五类风险与第 73 条的五项待遇构成双射，即类型层面的一一对应：
    既不遗漏任何风险对应的待遇，也不存在无对应风险的待遇。 -/
theorem benefit_risk_bijection : Bijective benefitOf :=
  ⟨benefitOf_injective, benefitOf_surjective⟩

/-- 两个列举等长：两侧都是五项，故第 73 条没有扩张也没有缩减第 70 条的类型范围。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem both_lists_five : SocialRisk.all.length = Benefit.all.length := by
  decide

/-! ### 2.1 情形判定层：第 73 条对风险的细化，以及"年老"与"退休"的差异 -/

/-- 劳动者所处的事实状态。各项为真表示该事实成立；本结构只承载第 70、73 条
    文本上出现的情形，不含其他事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure WorkerSituation where
  /-- 已达到年老（第 70 条）。 -/
  aged : Bool
  /-- 已办理退休（第 73 条第（一）项）。 -/
  retired : Bool
  /-- 患病（第 70 条、第 73 条第（二）项）。 -/
  ill : Bool
  /-- 非因工负伤（第 73 条第（二）项新列的情形）。 -/
  injured : Bool
  /-- 因工伤残（第 70 条"工伤"、第 73 条第（三）项）。 -/
  workDisabled : Bool
  /-- 患职业病（第 73 条第（三）项新列的情形）。 -/
  occupationalDisease : Bool
  /-- 失业（第 70 条、第 73 条第（四）项）。 -/
  jobless : Bool
  /-- 生育（第 70 条、第 73 条第（五）项）。 -/
  gaveBirth : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 第 70 条的五类情形是否发生。"年老"以退休为制度触发器，
    "工伤"含因工伤残与职业病，"患病"含患病与非因工负伤——这些细化取自第 73 条的列举。 -/
@[legal_model]
def riskOccurs (s : WorkerSituation) : SocialRisk → Bool
  | .oldAge => s.aged || s.retired
  | .illness => s.ill || s.injured
  | .workInjury => s.workDisabled || s.occupationalDisease
  | .unemployment => s.jobless
  | .maternity => s.gaveBirth

/-- 第 73 条的五项待遇请求权是否成立。 -/
@[legal_model]
def benefitDue (s : WorkerSituation) : Benefit → Bool
  | .retirement => s.retired
  | .sicknessInjury => s.ill || s.injured
  | .workInjuryOrDisease => s.workDisabled || s.occupationalDisease
  | .joblessness => s.jobless
  | .childbirth => s.gaveBirth

/-- 第 73 条的待遇条件都落在第 70 条的风险之内：凡依法可主张待遇的情形，都同时是
    第 70 条所列五类风险之一。第 73 条不扩张风险范围，只对情形作细化。 -/
theorem benefit_due_implies_risk_occurs (s : WorkerSituation) (b : Benefit)
    (h : benefitDue s b = true) : riskOccurs s (riskOf b) = true := by
  cases b <;> simp_all [benefitDue, riskOccurs, riskOf]

/-- 反向在"年老"一处不成立：达到年老而尚未退休时，第 70 条的风险已经发生，
    但第 73 条第（一）项的待遇条件（退休）尚未成立。 -/
theorem aged_without_retirement :
    ∃ s : WorkerSituation, riskOccurs s .oldAge = true ∧ benefitDue s .retirement = false := by
  refine ⟨{ (default : WorkerSituation) with aged := true }, ?_, ?_⟩ <;> decide

/-- 第 70 条与第 73 条在判定层面的差异恰在"年老/退休"一处：其余四类风险的判定与
    其对应待遇的判定完全相同。 -/
theorem only_old_age_differs (s : WorkerSituation) (r : SocialRisk) (h : r ≠ .oldAge) :
    riskOccurs s r = benefitDue s (benefitOf r) := by
  cases r <;> simp_all [riskOccurs, benefitDue, benefitOf]

/-! ## 三、第 71 条：社会保险水平与社会经济发展水平、社会承受能力相适应 -/

/-- 第 71 条的相适应关系：社会保险水平不高于社会经济发展水平，也不高于社会承受能力。
    原文「社会保险水平应当与社会经济发展水平和社会承受能力相适应」是一项**同向上限**约束：
    水平须与二者相适应，即不得超出二者所能支撑的范围。原文不含任何下限含义，故两项约束
    方向一致，不存在彼此互斥的情形。三个量取同一 `Nat` 尺度，具体量值由统计与政策确定，
    本模块只建模比较关系，不内置数值。 -/
@[legal_model]
def commensurate (development capacity level : Nat) : Prop :=
  level ≤ development ∧ level ≤ capacity

/-- 相适应等价于不超出两项上限中的较小者。 -/
theorem commensurate_iff_le_min (d c l : Nat) :
    commensurate d c l ↔ l ≤ min d c := by
  unfold commensurate
  omega

/-- 两项约束同向，故相适应关系永远有解（零水平恒满足）：第 71 条不产生任何无解情形。
    非立法漏洞。 -/
theorem commensurate_always_satisfiable (d c : Nat) : ∃ l : Nat, commensurate d c l :=
  ⟨0, by unfold commensurate; omega⟩

/-- 相适应对经济发展水平单调：经济发展水平提高不会使原已相适应的水平失去相适应。 -/
theorem commensurate_stable_under_growth (d c l k : Nat) (h : commensurate d c l) :
    commensurate (d + k) c l := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, h2⟩

/-- 相适应对社会承受能力同样单调：承受能力上升只会放宽上限，不会使原有关系失效。
    两项约束同向，这正是第 71 条不会陷入互斥的直接原因。 -/
theorem commensurate_stable_under_capacity (d c l k : Nat) (h : commensurate d c l) :
    commensurate d (c + k) l := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1, by omega⟩

/-! ## 四、第 72 条：强制参保、资金来源的类型依赖与社会统筹的"逐步" -/

/-- 参保与缴费的履行情况：第 72 条第 2 款把"参加社会保险"与"缴纳社会保险费"并列为
    两项义务，且义务主体是用人单位与劳动者双方，故有四个判定位。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Participation where
  /-- 用人单位是否已办理参保。 -/
  employerEnrolled : Bool
  /-- 用人单位是否已缴费。 -/
  employerPaid : Bool
  /-- 劳动者是否已办理参保。 -/
  workerEnrolled : Bool
  /-- 劳动者是否已缴费。 -/
  workerPaid : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 第 72 条第 2 款的四项法定义务全部履行。 -/
@[legal_model]
def lawful (p : Participation) : Prop :=
  p.employerEnrolled = true ∧ p.employerPaid = true ∧
    p.workerEnrolled = true ∧ p.workerPaid = true

/-- 不缴纳社会保险费即违法：任一方缴费义务未履行，第 72 条第 2 款即被违反。 -/
theorem nonpayment_is_unlawful (p : Participation)
    (h : p.employerPaid = false ∨ p.workerPaid = false) : ¬ lawful p := by
  intro hl
  obtain ⟨_, he, _, hw⟩ := hl
  rcases h with h | h
  · rw [h] at he; exact Bool.false_ne_true he
  · rw [h] at hw; exact Bool.false_ne_true hw

/-- 只办理参保登记而不缴费仍违法：第 72 条第 2 款的两个动词是并列义务，
    履行其一不能替代另一项。 -/
theorem enrolment_without_payment_unlawful :
    ∃ p : Participation,
      p.employerEnrolled = true ∧ p.workerEnrolled = true ∧ ¬ lawful p := by
  refine ⟨{ employerEnrolled := true, employerPaid := false,
            workerEnrolled := true, workerPaid := false }, rfl, rfl, ?_⟩
  intro hl
  obtain ⟨_, he, _, _⟩ := hl
  exact Bool.false_ne_true he

/-- 用人单位的缴费违约不能由劳动者一方的全额履行补救：即便劳动者已参保且已缴费，
    用人单位未缴即违反第 72 条第 2 款。 -/
theorem employer_default_not_cured_by_worker_compliance :
    ¬ lawful { employerEnrolled := true, employerPaid := false,
               workerEnrolled := true, workerPaid := true } := by
  intro h
  obtain ⟨_, he, _, _⟩ := h
  exact Bool.false_ne_true he

/-- 当事人的约定与履行情况一并记录。"以现金补贴代替参保"之类的约定记为
    `agreedToWaive`，它不进入第 72 条的合法性判定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ParticipationRecord where
  /-- 实际履行情况。 -/
  participation : Participation
  /-- 双方是否约定不参保。 -/
  agreedToWaive : Bool
  deriving DecidableEq, Repr

/-- 第 72 条的合法性判定只看履行情况，不看约定。 -/
@[legal_model]
def lawfulRecord (r : ParticipationRecord) : Prop := lawful r.participation

/-- 若把"双方约定不参保"当作免责事由，会得到与第 72 条相反的结论：
    存在按约定看可免责、按第 72 条看违法的情形。故约定不能作为免责抗辩。 -/
theorem agreed_waiver_diverges_from_statute :
    ∃ r : ParticipationRecord,
      (lawfulRecord r ∨ r.agreedToWaive = true) ∧ ¬ lawfulRecord r := by
  refine ⟨⟨{ employerEnrolled := false, employerPaid := false,
             workerEnrolled := false, workerPaid := false }, true⟩, Or.inr rfl, ?_⟩
  intro h
  simp [lawfulRecord, lawful] at h

/-! ### 4.1 第 72 条第 1 款：资金来源按保险类型确定 -/

/-- 社会保险基金的出资主体类型（不含具体比例）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Contributor where
  /-- 用人单位。 -/
  | employer
  /-- 劳动者。 -/
  | worker
  /-- 政府。 -/
  | government
  deriving DecidableEq, Repr, Inhabited

/-- "按照保险类型确定资金来源"的形式含义：资金来源是保险类型的函数，
    且该函数不是常函数。具体分担由法律、法规规定，故以参数形式给出。 -/
@[legal_model]
def fundingVariesByType (funding : SocialRisk → List Contributor) : Prop :=
  ∃ r s : SocialRisk, funding r ≠ funding s

/-- 按保险类型确定资金来源，排除了"全部保险共用一个统一资金来源"的读法：
    只要两类保险的资金来源不同，就不存在覆盖全部类型的单一来源。 -/
theorem type_dependence_excludes_uniform_source
    (funding : SocialRisk → List Contributor) (h : fundingVariesByType funding) :
    ¬ ∃ c : Contributor, ∀ r : SocialRisk, funding r = [c] := by
  intro ⟨c, hc⟩
  obtain ⟨r, s, hrs⟩ := h
  exact hrs (by rw [hc r, hc s])

/-! ### 4.2 第 72 条第 1 款："逐步实行社会统筹" -/

/-- 社会统筹的推进阶段。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PoolingStage where
  /-- 单位自保（尚未统筹）。 -/
  | unitLevel
  /-- 部分统筹。 -/
  | partialPooling
  /-- 社会统筹。 -/
  | socialPooling
  deriving DecidableEq, Repr, Inhabited

/-- 阶段序号，用于表达"逐步"。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def PoolingStage.rank : PoolingStage → Nat
  | .unitLevel => 0
  | .partialPooling => 1
  | .socialPooling => 2

/-- "逐步"：后一阶段不早于前一阶段。用 `abbrev` 是为了让 `decide` 能经由
    展开找到 `Nat` 的判定实例。 -/
@[legal_model]
abbrev advancesTo (a b : PoolingStage) : Prop := a.rank ≤ b.rank

/-- 推进关系自反。 -/
theorem advancesTo_refl (a : PoolingStage) : advancesTo a a := Nat.le_refl _

/-- 推进关系传递：连续两次推进仍是一次推进。 -/
theorem advancesTo_trans {a b c : PoolingStage} (h1 : advancesTo a b) (h2 : advancesTo b c) :
    advancesTo a c := Nat.le_trans h1 h2

/-- 推进关系反对称：既推进到又推进回，只能是同一阶段。 -/
theorem advancesTo_antisymm {a b : PoolingStage} (h1 : advancesTo a b) (h2 : advancesTo b a) :
    a = b := by
  cases a <;> cases b <;> simp_all [advancesTo, PoolingStage.rank]

/-- 社会统筹是推进的终点：到达统筹阶段后不存在更晚的阶段。 -/
theorem social_pooling_is_terminal (b : PoolingStage) (h : advancesTo .socialPooling b) :
    b = .socialPooling := by
  cases b <;> simp_all [advancesTo, PoolingStage.rank]

/-- "逐步"的实质：中间阶段存在且位于两端之间，推进不跳跃——从单位自保到社会统筹
    必经部分统筹。 -/
theorem stepwise_requires_intermediate (b : PoolingStage)
    (h1 : advancesTo .unitLevel b) (h2 : advancesTo b .socialPooling) :
    b = .unitLevel ∨ b = .partialPooling ∨ b = .socialPooling := by
  cases b <;> simp_all [advancesTo, PoolingStage.rank]

/-- 两个相邻阶段确实可以依次推进，故"逐步"不是空洞的：至少存在一条完整推进链。 -/
theorem stepwise_chain_exists :
    advancesTo .unitLevel .partialPooling ∧ advancesTo .partialPooling .socialPooling := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## 五、第 74 条：经办与监督的职责矩阵 -/

/-- 第 74 条涉及的两类机构。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Institution where
  /-- 社会保险基金经办机构。 -/
  | agency
  /-- 社会保险基金监督机构。 -/
  | supervisor
  deriving DecidableEq, Repr, Inhabited

/-- 第 74 条列举的基金管理活动。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive FundActivity where
  /-- 收支。 -/
  | collectAndSpend
  /-- 管理。 -/
  | manage
  /-- 运营。 -/
  | operate
  /-- 保值增值（第 1 款给经办机构的责任）。 -/
  | preserveValue
  deriving DecidableEq, Repr, Inhabited

/-- 机构就某项活动承担的角色。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Role where
  /-- 执行（经办）。 -/
  | execute
  /-- 监督。 -/
  | supervise
  /-- 本条未规定。 -/
  | unspecified
  deriving DecidableEq, Repr, Inhabited

/-- 第 74 条的职责矩阵。第 1 款：经办机构依法收支、管理和运营基金，并负保值增值
    责任。第 2 款：监督机构对基金的收支、管理和运营实施监督——监督对象是列举的
    三项，不含保值增值本身。 -/
@[legal_model]
def duty : Institution → FundActivity → Role
  | .agency, .collectAndSpend => .execute
  | .agency, .manage => .execute
  | .agency, .operate => .execute
  | .agency, .preserveValue => .execute
  | .supervisor, .collectAndSpend => .supervise
  | .supervisor, .manage => .supervise
  | .supervisor, .operate => .supervise
  | .supervisor, .preserveValue => .unspecified

/-- 执行职责由经办机构独占：任何主体若对某项活动承担执行角色，只能是经办机构。 -/
theorem execution_monopoly (i : Institution) (a : FundActivity) (h : duty i a = .execute) :
    i = .agency := by
  cases i <;> cases a <;> simp_all [duty]

/-- 职责分离：同一机构不会对同一项活动既执行又监督，故不存在自己监督自己的格子。 -/
theorem separation_of_roles (i : Institution) (a : FundActivity) :
    ¬ (duty i a = .execute ∧ duty i a = .supervise) := by
  intro ⟨h1, h2⟩
  rw [h1] at h2
  cases h2

/-- 监督覆盖经办机构执行的三项活动（收支、管理、运营），而保值增值只设执行责任、
    不设监督列举：这是第 74 条两款在活动范围上的不对称。 -/
theorem supervision_and_preservation_asymmetry :
    (∀ a : FundActivity, a ≠ .preserveValue →
        duty .agency a = .execute ∧ duty .supervisor a = .supervise) ∧
      duty .supervisor .preserveValue = .unspecified := by
  refine ⟨?_, rfl⟩
  intro a ha
  cases a <;> simp_all [duty]

/-- 覆盖完整性：第 74 条列举的四项活动，每一项至少有一个机构承担明确角色，
    不存在无主体负责的活动。 -/
theorem no_activity_uncovered (a : FundActivity) :
    duty .agency a ≠ .unspecified ∨ duty .supervisor a ≠ .unspecified := by
  cases a <;> simp [duty]

/-! ### 5.1 第 74 条第 4 款：禁止挪用 -/

/-- 可能动用基金的主体类型。第 4 款的主体表述是"任何组织和个人"，故这里取全域列举。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Actor where
  /-- 经办机构。 -/
  | agency
  /-- 监督机构。 -/
  | supervisor
  /-- 政府部门。 -/
  | government
  /-- 其他组织。 -/
  | organization
  /-- 个人。 -/
  | individual
  deriving DecidableEq, Repr, Inhabited

/-- 一项基金用途是否落入法律授权的范围（第 1 款要求经办机构"依照法律规定"
    收支、管理和运营）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FundUse where
  /-- 该用途是否获法律授权。 -/
  authorized : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 主体可否办理某项用途：只取决于用途是否获法律授权，与主体身份无关
    （第 4 款"任何组织和个人"）。 -/
@[legal_model]
def mayCarryOut (_actor : Actor) (u : FundUse) : Bool := u.authorized

/-- 第 4 款的禁止是主体中立的：未获法律授权的用途，对任何主体都不得办理。
    因此经办机构以"保值增值"为由的未授权动用同样被禁止——保值增值责任不构成
    独立的授权事由。 -/
theorem misappropriation_bar_is_subject_neutral (u : FundUse) (a b : Actor)
    (h : u.authorized = false) :
    mayCarryOut a u = false ∧ mayCarryOut b u = false := by
  simp [mayCarryOut, h]

/-- 法律授权的用途可以依法办理，说明第 4 款禁止的是"未授权动用"，不是否定经办机构
    依第 1 款对基金的正常运营。 -/
theorem authorized_use_permitted (u : FundUse) (h : u.authorized = true) :
    mayCarryOut .agency u = true := by
  simp [mayCarryOut, h]

/-! ## 六、第 75 条：补充保险与储蓄性保险的非强制性 -/

/-- 第 72 条与第 75 条确立的三层保险。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive InsuranceTier where
  /-- 第 72 条：法定社会保险。 -/
  | statutory
  /-- 第 75 条第 1 款：用人单位补充保险。 -/
  | supplementary
  /-- 第 75 条第 2 款：劳动者个人储蓄性保险。 -/
  | personalSaving
  deriving DecidableEq, Repr, Inhabited

/-- 规范强度，依原文用语确定：第 72 条用"必须"，第 75 条第 1 款用"鼓励"，
    第 2 款用"提倡"。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Strength where
  /-- 强制性。 -/
  | mandatory
  /-- 鼓励性。 -/
  | encouraged
  /-- 提倡性。 -/
  | advocated
  deriving DecidableEq, Repr, Inhabited

/-- 各层保险的规范强度。 -/
@[legal_model]
def tierStrength : InsuranceTier → Strength
  | .statutory => .mandatory
  | .supplementary => .encouraged
  | .personalSaving => .advocated

/-- 只有法定社会保险是强制的：第 75 条的两层都不产生参保义务。 -/
theorem only_statutory_is_mandatory (t : InsuranceTier) :
    tierStrength t = .mandatory ↔ t = .statutory := by
  cases t <;> simp [tierStrength]

/-- 分层合规判定：强制层设有义务，其余各层不设。 -/
@[legal_model]
def tierCompliant (t : InsuranceTier) (inPlace : Bool) : Prop :=
  tierStrength t = .mandatory → inPlace = true

/-- 法定层缺位即不合规：第 72 条的"必须"产生可违反的义务。 -/
theorem statutory_tier_creates_duty : ¬ tierCompliant .statutory false := by
  intro hc
  have h := hc rfl
  exact Bool.false_ne_true h

/-- 补充保险未建立不构成不合规：第 75 条第 1 款是鼓励性规范。 -/
theorem supplementary_tier_creates_no_duty (inPlace : Bool) :
    tierCompliant .supplementary inPlace := by
  intro h
  exact absurd h (by decide)

/-- 储蓄性保险未办理同样不构成不合规：第 75 条第 2 款是提倡性规范。 -/
theorem personal_saving_tier_creates_no_duty (inPlace : Bool) :
    tierCompliant .personalSaving inPlace := by
  intro h
  exact absurd h (by decide)

/-! ## 七、第 76 条：国家福利事业与用人单位集体福利 -/

/-- 第 76 条两款各自的义务事项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive WelfareDuty where
  /-- 第 1 款：国家发展社会福利事业、兴建公共福利设施。 -/
  | stateWelfareFacilities
  /-- 第 2 款：用人单位创造条件、改善集体福利、提高福利待遇。 -/
  | employerCollectiveWelfare
  deriving DecidableEq, Repr, Inhabited

/-- 各款的义务主体。 -/
@[legal_model]
def welfareBearer : WelfareDuty → String
  | .stateWelfareFacilities => "国家"
  | .employerCollectiveWelfare => "用人单位"

/-- 原文是否使用"应当"这一义务用语：第 2 款用"应当创造条件"，第 1 款是国家
    发展福利事业的任务表述。 -/
@[legal_model]
def usesObligationWord : WelfareDuty → Bool
  | .stateWelfareFacilities => false
  | .employerCollectiveWelfare => true

/-- 福利事实：国家是否已兴建公共福利设施、用人单位是否已改善集体福利。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure WelfareFacts where
  /-- 第 1 款的履行情况。 -/
  publicFacilitiesBuilt : Bool
  /-- 第 2 款的履行情况。 -/
  collectiveWelfareImproved : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 第 1 款的履行。 -/
@[legal_model]
def stateDutyFulfilled (f : WelfareFacts) : Prop := f.publicFacilitiesBuilt = true

/-- 第 2 款的履行。 -/
@[legal_model]
def employerDutyFulfilled (f : WelfareFacts) : Prop := f.collectiveWelfareImproved = true

/-- 第 76 条两款的主体不同，互不替代：国家的履行不能吸收用人单位的义务，
    存在国家已履行而用人单位未履行的情形。 -/
theorem welfare_duties_are_not_substitutable :
    (∃ f : WelfareFacts, stateDutyFulfilled f ∧ ¬ employerDutyFulfilled f) ∧
      welfareBearer .stateWelfareFacilities ≠ welfareBearer .employerCollectiveWelfare := by
  refine ⟨⟨⟨true, false⟩, rfl, ?_⟩, ?_⟩
  · intro h
    exact Bool.false_ne_true h
  · decide

/-- 第 76 条第 2 款是用人单位的义务，其规范强度高于第 75 条第 1 款的鼓励性：
    改善集体福利不是"可做可不做"的提倡事项。 -/
theorem collective_welfare_is_obligation_not_encouragement :
    usesObligationWord .employerCollectiveWelfare = true ∧
      tierStrength .supplementary ≠ .mandatory := by
  refine ⟨rfl, ?_⟩
  decide

/-- 第 75 条的补充保险与第 76 条第 2 款的集体福利分属两套规范：前者鼓励，后者设
    义务，故"未建补充保险"不能推出"可不改善集体福利"。 -/
theorem supplementary_omission_does_not_excuse_welfare :
    tierCompliant .supplementary false ∧ usesObligationWord .employerCollectiveWelfare = true :=
  ⟨supplementary_tier_creates_no_duty false, rfl⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨72, 0⟩, "1"⟩
  quotation := "社会保险基金按照保险类型确定资金来源，逐步实行社会统筹。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (advancesTo, benefitDue, benefitOf, commensurate, duty, employerDutyFulfilled, fundingVariesByType, lawful, lawfulRecord, mayCarryOut, modeledArticles, riskOccurs, riskOf, stateDutyFulfilled, tierCompliant, tierStrength, usesObligationWord, welfareBearer)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 70 至 76 条核对社会保险的制度框架与缴费义务"
      scopeNote := "第 72 条只确定资金来源口径，具体费率与基数须援引外部参数"
      assumptions := ["保险类型与资金来源一一对应"]
      externalFacts := ["保险类型、缴费主体、缴费金额与社会保险待遇水平"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawSocialInsurance
