import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.TextPosition

/-!
# CnLaw.Semantics.LaborLawDisputes — 劳动争议处理程序（劳动法第十章，第 77 至 84 条）

依据条款：《中华人民共和国劳动法》（1994-07-05 通过，1995-01-01 施行，2018-12-29 修正）
第十章"劳动争议"，第七十七条至第八十四条。原文取自 `corpus/labor_law.md` 第 357 行
（章标题）至第 379 行，逐条核对后建模。

## 与已有模块的分工

- **第 82 条不由本模块建模。** 其六十日申请时效、六十日裁决期限已连同《劳动争议调解
  仲裁法》第 27、43 条由 `CnLaw.Semantics.LaborArbitrationLimitation` 完成。本模块只在
  第 83 条的强制执行模型里引用第 82 条末句"对仲裁裁决无异议的，当事人必须履行"作为
  履行义务的来源，不重述时效规则；第 83 条的十五日起诉期与六十日只做**边界常数对照**
  （`day_boundaries_dual`、`suit_period_is_stricter_than_arbitration_period`），不重复
  时效计算与起算点判断。
- **第 80、81 条的跨法对比**已由 `CnLaw.Semantics.UnionLaborLawCross` 完成（《工会法》
  第 29 条第 1 款只写"参加"，未规定三方组成与主任归属）。本模块**只建劳动法本侧的
  组成要件**：三方代表齐备、主任归属、主任须为委员会成员，以及第 80 条与第 81 条在
  主任归属上的同法内对照。两模块的调解委员会结构不共用：`UnionLaborLawCross` 用四个
  `Bool` 服务于跨法比对，本模块用代表来源列表与主任来源，服务于成员资格与最小性证明。
- `CnLaw.Semantics.LaborDispute`（`LaborDisputes/` 下各模块）建的是《劳动争议调解仲裁
  法》与司法解释层面的仲裁管辖、支付令、时效抗辩、撤销与执行等。本模块只建劳动法第
  十章的程序结构，不涉及仲裁机构管辖、支付令、举证责任、裁决撤销。

## 建模边界

- **"劳动争议发生"的时点属事实认定**（第 82 条起算点），本模块不推定，也不以时间戳
  建模程序阶段；阶段之间的先后由 `Move` 的构造子表达，不引入具体日期。
- 第 77 条"可以依法申请""也可以协商解决"、第 79 条"可以""也可以"中的选择自由由当事人
  行使。本模块只建模**可选路径的存在**与**必经关系**，不建模当事人的实际选择与偏好。
- 第 78 条的"合法""公正"是评价性判断，本模块把它们作为待评价的事实标记（`Bool`），
  只把"及时"与法定期限相连并给出超期的形式后果。
- 第 84 条第 1 款"当地人民政府劳动行政部门**可以**组织有关各方协调处理"中的"可以"是
  裁量，本模块只建模协调处理这一途径的存在与其非裁决性质，不建模裁量的行使条件。
- 第 79 条第 2 句"调解不成"是进入仲裁的条件；达成协议的按第 80 条第 2 款转入履行。
  本模块用 `advance` 把这一分岔显式化，不建模协议的实体内容。
-/

namespace CnLaw.Semantics.LaborLawDisputes

/-! ## 零、条文定位核验与建模范围 -/

@[legal_auxiliary "法条门槛或计量单位的直接取值"]
private def source (s : Sec) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? s [1]

open CnLaw.Generated.LaborLaw in
/-- 第 77 至 84 条在语料快照中的结构化位置都能解析出来：八条均在第 1 款层级可定位。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem articles_77_to_84_located :
    (source sec_77).isSome ∧ (source sec_78).isSome ∧ (source sec_79).isSome ∧
      (source sec_80).isSome ∧ (source sec_81).isSome ∧ (source sec_82).isSome ∧
      (source sec_83).isSome ∧ (source sec_84).isSome := by
  decide

/-- 本模块建模的条款：第 77 至 84 条中除第 82 条外的七条。第 82 条的时效与裁决期限
    由 `LaborArbitrationLimitation` 承担，本模块不重复。 -/
@[legal_model]
def modeledArticles : List Nat := [77, 78, 79, 80, 81, 83, 84]

/-- 分工的形式记录：第 82 条不在本模块的建模清单内，清单恰为七条。 -/
theorem art82_delegated_to_limitation_module :
    (82 : Nat) ∉ modeledArticles ∧ modeledArticles.length = 7 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## 一、第 77 条：四条途径的列举及其穷尽性 -/

/-- 第 77 条列举的四条争议解决途径：协商、调解、仲裁、诉讼。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Channel where
  /-- 协商解决。 -/
  | negotiation
  /-- 申请调解。 -/
  | mediation
  /-- 申请仲裁。 -/
  | arbitration
  /-- 提起诉讼。 -/
  | litigation
  deriving DecidableEq, Repr, Inhabited

/-- 第 77 条的完整列举。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def Channel.all : List Channel := [.negotiation, .mediation, .arbitration, .litigation]

/-- 穷尽性：第 77 条的四条途径之外没有第五种解决方式。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem channel_exhaustive (c : Channel) : c ∈ Channel.all := by
  cases c <;> decide

/-- 四条途径恰为四个，不重不漏。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem channel_count : Channel.all.length = 4 ∧ Channel.all.Nodup := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## 二、第 79 条：程序阶段与推进关系 -/

/-- 第 79 条的程序阶段。"协商"不是阶段：它是当事人在程序之外自行了结的方式
    （第 77 条与调解、仲裁、诉讼并列列举），不构成第 79 条程序链上的一环。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Stage where
  /-- 劳动争议发生（程序起点）。 -/
  | filed
  /-- 向本单位劳动争议调解委员会申请调解。 -/
  | mediation
  /-- 向劳动争议仲裁委员会申请仲裁。 -/
  | arbitration
  /-- 向人民法院提起诉讼。 -/
  | litigation
  deriving DecidableEq, Repr, Inhabited

/-- 第 79 条允许的阶段推进，逐句对应原文：
    - `mediate`：当事人可以向本单位劳动争议调解委员会申请调解；
    - `arbitrateDirectly`：当事人一方也可以直接向劳动争议仲裁委员会申请仲裁
      —— 这是"调解非前置"的条文依据；
    - `arbitrateAfterMediation`：调解不成，当事人一方要求仲裁的，可以申请仲裁。
      该构造子只表示"调解不成之后"的推进；调解达成协议的按第 80 条第 2 款终止，
      不再进入本条程序链（见 `advance` 与 `agreed_mediation_blocks_further_procedure`）；
    - `sue`：对仲裁裁决不服的，可以向人民法院提起诉讼
      —— 这是"仲裁是诉讼前置"的条文依据。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Move : Stage → Stage → Prop where
  /-- 第 79 条第 1 句：申请调解。 -/
  | mediate : Move .filed .mediation
  /-- 第 79 条第 3 句：直接申请仲裁。 -/
  | arbitrateDirectly : Move .filed .arbitration
  /-- 第 79 条第 2 句：调解不成后申请仲裁。 -/
  | arbitrateAfterMediation : Move .mediation .arbitration
  /-- 第 79 条第 4 句：对仲裁裁决不服提起诉讼。 -/
  | sue : Move .arbitration .litigation

/-- 从 `a` 出发、依次经过 `mid`、到达 `z` 的合法程序路径。`mid` 含终点、不含起点，
    故 `Walks .filed [.arbitration, .litigation] .litigation` 表示"直接申请仲裁后起诉"。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Walks : Stage → List Stage → Stage → Prop where
  /-- 空路径：停在原地。 -/
  | here (a : Stage) : Walks a [] a
  /-- 走一步：`Move a b` 之后继续走 `mid` 到达 `z`。 -/
  | step {a b z : Stage} {mid : List Stage} :
      Move a b → Walks b mid z → Walks a (b :: mid) z

/-! ### 2.1 推进关系的端点性质 -/

/-- 第 79 条没有规定从争议发生直接起诉：一步到达诉讼是不可能的。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem no_direct_suit : ¬ Move .filed .litigation := by
  intro h
  cases h

/-- 诉讼是第 79 条程序链的终点：判决之后不存在本条规定的继续推进阶段。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem litigation_is_terminal (s : Stage) : ¬ Move .litigation s := by
  intro h
  cases h

/-- 第 79 条的第一步只能是申请调解或直接申请仲裁：协商不在程序起点上
    （第 79 条未把协商设为任何程序的前置条件）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem first_step_is_mediation_or_arbitration (s : Stage) (h : Move .filed s) :
    s = .mediation ∨ s = .arbitration := by
  cases h with
  | mediate => exact Or.inl rfl
  | arbitrateDirectly => exact Or.inr rfl

/-- 仲裁之后只能起诉：第 79 条未规定对裁决的其他后续程序。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem after_arbitration_only_litigation (s : Stage) (h : Move .arbitration s) :
    s = .litigation := by
  cases h
  rfl

/-! ### 2.2 路径的唯一形状 -/

/-- 到达仲裁阶段后只剩起诉一步，故从仲裁到诉讼的路径唯一为 `[litigation]`。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem walks_from_arbitration (mid : List Stage)
    (h : Walks .arbitration mid .litigation) : mid = [.litigation] := by
  cases h with
  | step mv rest =>
    cases mv
    cases rest with
    | here => rfl
    | step mv2 _ => exact nomatch mv2

/-- 从调解阶段到诉讼必须先仲裁再起诉：路径唯一为 `[arbitration, litigation]`。
    这里用到第 79 条第 2 句——调解之后只能进入仲裁，不能直接起诉。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem walks_from_mediation (mid : List Stage)
    (h : Walks .mediation mid .litigation) : mid = [.arbitration, .litigation] := by
  cases h with
  | step mv rest =>
    cases mv
    cases rest with
    | step mv2 rest2 =>
      cases mv2
      cases rest2 with
      | here => rfl
      | step mv3 _ => exact nomatch mv3

/-- 第 79 条的程序路径图：从争议发生到诉讼只有两条路——直接申请仲裁后起诉，
    或先申请调解、调解不成后仲裁再起诉。**诉讼必经仲裁**是这张图的核心性质。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem litigation_path_shape (mid : List Stage) (h : Walks .filed mid .litigation) :
    mid = [.arbitration, .litigation] ∨ mid = [.mediation, .arbitration, .litigation] := by
  cases h with
  | step mv rest =>
    cases mv with
    | mediate => exact Or.inr (by rw [walks_from_mediation _ rest])
    | arbitrateDirectly => exact Or.inl (by rw [walks_from_arbitration _ rest])

/-- **仲裁前置**：任何从争议发生到诉讼的合法路径都经过仲裁阶段。这是第 79 条
    "对仲裁裁决不服的，可以向人民法院提起诉讼"的程序含义——未经仲裁不得起诉。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem litigation_requires_arbitration (mid : List Stage)
    (h : Walks .filed mid .litigation) : .arbitration ∈ mid := by
  rcases litigation_path_shape mid h with h1 | h1 <;> rw [h1] <;> decide

/-- **调解非前置**：存在不经过调解、直接申请仲裁后起诉的合法路径。这是第 79 条
    第 3 句"当事人一方也可以直接向劳动争议仲裁委员会申请仲裁"的程序含义。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem mediation_is_not_prerequisite :
    ∃ mid : List Stage, Walks .filed mid .litigation ∧ .mediation ∉ mid := by
  refine ⟨[.arbitration, .litigation], ?_, ?_⟩
  · exact Walks.step Move.arbitrateDirectly (Walks.step Move.sue (Walks.here .litigation))
  · decide

/-- 调解路径同样合法存在：申请调解、调解不成、仲裁、起诉构成三步路径。
    两条路径并存，说明调解是可选而非必经。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem mediation_path_exists :
    Walks .filed [.mediation, .arbitration, .litigation] .litigation :=
  Walks.step Move.mediate
    (Walks.step Move.arbitrateAfterMediation (Walks.step Move.sue (Walks.here .litigation)))

/-- 直接申请仲裁只需一步：仲裁本身不设任何前置程序。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem direct_arbitration_path : Walks .filed [.arbitration] .arbitration :=
  Walks.step Move.arbitrateDirectly (Walks.here .arbitration)

/-- 从争议发生到诉讼至少两步（仲裁、起诉），不可能一步到达。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem litigation_takes_at_least_two_steps (mid : List Stage)
    (h : Walks .filed mid .litigation) : 2 ≤ mid.length := by
  rcases litigation_path_shape mid h with h1 | h1 <;> rw [h1] <;> decide

/-- 从争议发生到诉讼至多三步：多一步的路径在类型层面不存在（阶段不重复且
    只有四个阶段，`Move` 的边也只连接相邻合法阶段）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem litigation_takes_at_most_three_steps (mid : List Stage)
    (h : Walks .filed mid .litigation) : mid.length ≤ 3 := by
  rcases litigation_path_shape mid h with h1 | h1 <;> rw [h1] <;> decide

/-! ### 2.3 第 77 条第 2 款：调解原则适用于仲裁和诉讼程序 -/

/-- 第 77 条第 2 款"调解原则适用于仲裁和诉讼程序"：该原则只被规定适用于仲裁与诉讼
    两个程序，不及于争议发生阶段与调解程序本身。 -/
@[legal_model]
def mediationPrincipleApplies : Stage → Bool
  | .arbitration => true
  | .litigation => true
  | .filed => false
  | .mediation => false

/-- 调解原则的适用范围恰为仲裁与诉讼两个阶段。 -/
theorem mediation_principle_scope (s : Stage) :
    mediationPrincipleApplies s = true ↔ s = .arbitration ∨ s = .litigation := by
  cases s <;> simp [mediationPrincipleApplies]

/-- **原则不等于前置**：把调解原则适用于仲裁和诉讼，并不使调解成为仲裁或诉讼的
    前置程序——第 77 条第 2 款与第 79 条的"调解非前置"并存不悖。 -/
theorem principle_does_not_make_mediation_mandatory :
    mediationPrincipleApplies .arbitration = true ∧
      (∃ mid : List Stage, Walks .filed mid .litigation ∧ .mediation ∉ mid) :=
  ⟨rfl, mediation_is_not_prerequisite⟩

/-! ## 三、第 78 条：合法、公正、及时三项原则 -/

/-- 第 78 条的处理情况：合法依据、公正、用时与相应程序的法定期限。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Handling where
  /-- 是否有合法依据（评价性事实标记，本模块不判断其内容）。 -/
  lawfulGround : Bool
  /-- 是否公正（评价性事实标记，本模块不判断其内容）。 -/
  impartial : Bool
  /-- 处理用时（日）。 -/
  elapsedDays : Nat
  /-- 相应程序的法定期限（日），例如第 83 条与第 84 条第 2 款的十五日。 -/
  deadlineDays : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 第 78 条的"及时"：处理用时不超过法定期限。 -/
@[legal_model]
abbrev timely (h : Handling) : Prop := h.elapsedDays ≤ h.deadlineDays

/-- 第 78 条的三项原则同时成立。 -/
@[legal_model]
def principled (h : Handling) : Prop :=
  h.lawfulGround = true ∧ h.impartial = true ∧ timely h

/-- 超期处理不符合第 78 条的"及时"要求，即使依据合法、处理公正。 -/
theorem overdue_violates_timeliness (h : Handling) (ho : h.deadlineDays < h.elapsedDays) :
    ¬ principled h := by
  intro hp
  obtain ⟨_, _, ht⟩ := hp
  simp only [timely] at ht
  omega

/-- 合法且公正并不足以满足第 78 条：存在依据合法、处理公正但超期的情形，
    故"及时"是独立于前两项的第三项要求。 -/
theorem lawful_and_impartial_insufficient :
    ∃ h : Handling, h.lawfulGround = true ∧ h.impartial = true ∧ ¬ principled h := by
  refine ⟨{ lawfulGround := true, impartial := true, elapsedDays := 70, deadlineDays := 60 },
    rfl, rfl, ?_⟩
  intro hp
  obtain ⟨_, _, ht⟩ := hp
  simp only [timely] at ht
  omega

/-- 合法但处理不公正，仍不符合第 78 条。 -/
theorem lawful_but_unfair :
    ∃ h : Handling, h.lawfulGround = true ∧ h.impartial = false ∧ ¬ principled h := by
  refine ⟨{ lawfulGround := true, impartial := false, elapsedDays := 10, deadlineDays := 60 },
    rfl, rfl, ?_⟩
  intro hp
  obtain ⟨_, hi, _⟩ := hp
  exact Bool.false_ne_true hi

/-- 及时但无合法依据，仍不符合第 78 条。 -/
theorem timely_without_lawful_ground :
    ∃ h : Handling, timely h ∧ h.lawfulGround = false ∧ ¬ principled h := by
  refine ⟨{ lawfulGround := false, impartial := true, elapsedDays := 10, deadlineDays := 60 },
    ?_, rfl, ?_⟩
  · simp only [timely]; omega
  · intro hp
    obtain ⟨hl, _, _⟩ := hp
    exact Bool.false_ne_true hl

/-- 第 78 条的三项原则是合取关系：任一缺失（无合法依据、不公正、不及时）都足以
    否定本条要求，三项之间不能互相替代。 -/
theorem any_missing_principle_breaks_art78 (h : Handling)
    (hmiss : h.lawfulGround = false ∨ h.impartial = false ∨ ¬ timely h) : ¬ principled h := by
  intro hp
  obtain ⟨hl, hi, ht⟩ := hp
  rcases hmiss with h1 | h2 | h3
  · rw [h1] at hl; exact Bool.false_ne_true hl
  · rw [h2] at hi; exact Bool.false_ne_true hi
  · exact h3 ht

/-! ## 四、第 80 条：劳动争议调解委员会的组成（劳动法本侧） -/

/-- 第 80 条调解委员会的三方代表来源。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive RepSource where
  /-- 职工代表。 -/
  | workers
  /-- 用人单位代表。 -/
  | employer
  /-- 工会代表。 -/
  | union
  deriving DecidableEq, Repr, Inhabited

/-- 第 80 条的调解委员会：在场的代表来源与主任来源。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure MediationCommittee where
  /-- 委员会实际包含的代表来源。 -/
  present : List RepSource
  /-- 主任的来源。 -/
  chair : RepSource
  deriving DecidableEq, Repr, Inhabited

/-- 第 80 条第 1 款的组成要件：职工代表、用人单位代表、工会代表三方齐备，
    且主任由工会代表担任。 -/
@[legal_model]
def art80Composition (c : MediationCommittee) : Prop :=
  .workers ∈ c.present ∧ .employer ∈ c.present ∧ .union ∈ c.present ∧
    c.chair = .union

/-- 主任必须是委员会成员：第 80 条要求主任由工会代表担任，而工会代表是三方组成之一，
    故不存在由委员会外部人员担任主任的合法调解委员会。 -/
theorem art80_chair_is_member (c : MediationCommittee) (h : art80Composition c) :
    c.chair ∈ c.present := by
  obtain ⟨_, _, hu, hc⟩ := h
  rw [hc]
  exact hu

/-- 三方代表缺一不可：缺少职工、用人单位或工会任一方，即不符合第 80 条的组成。 -/
theorem art80_missing_party_breaks_composition (c : MediationCommittee) (s : RepSource)
    (hs : s = .workers ∨ s = .employer ∨ s = .union) (hmiss : s ∉ c.present) :
    ¬ art80Composition c := by
  intro h
  obtain ⟨hw, he, hu, _⟩ := h
  rcases hs with rfl | rfl | rfl
  · exact hmiss hw
  · exact hmiss he
  · exact hmiss hu

/-! ### 4.1 第 80 条第 2 款：调解协议应当履行，以及它与第 79 条的分岔 -/

/-- 调解结果：达成协议或调解不成（第 79 条第 2 句、第 80 条第 2 款）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive MediationOutcome where
  /-- 调解达成协议。 -/
  | agreed
  /-- 调解不成。 -/
  | failed
  deriving DecidableEq, Repr, Inhabited

/-- 调解之后的下一步：达成协议的不再有后续程序阶段（转入第 80 条第 2 款的履行），
    调解不成的才进入仲裁（第 79 条第 2 句）。 -/
@[legal_model]
def advance : MediationOutcome → Option Stage
  | .agreed => none
  | .failed => some .arbitration

/-- 调解达成协议后程序链在该节点终止：`advance` 给出空后继，故不存在继续推进到
    仲裁或诉讼的合法下一步（第 80 条第 2 款的履行义务取代后续程序）。 -/
theorem agreed_mediation_blocks_further_procedure (o : MediationOutcome)
    (h : advance o = none) : ¬ ∃ s : Stage, advance o = some s := by
  intro ⟨s, hs⟩
  rw [h] at hs
  exact nomatch hs

/-- 只有调解不成才存在指向仲裁的推进：第 79 条第 2 句的"调解不成"是第 80 条第 2 款
    履行义务的补充条件。 -/
theorem arbitration_after_mediation_requires_failure :
    (∃ s : Stage, advance .failed = some s) ∧ ¬ (∃ s : Stage, advance .agreed = some s) := by
  refine ⟨⟨.arbitration, rfl⟩, ?_⟩
  intro ⟨s, hs⟩
  exact nomatch hs

/-! ## 五、第 81 条：劳动争议仲裁委员会的组成与主任归属 -/

/-- 第 81 条仲裁委员会的三方代表来源。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive TribunalSource where
  /-- 劳动行政部门代表。 -/
  | laborAdministration
  /-- 同级工会代表。 -/
  | unionAtSameLevel
  /-- 用人单位方面的代表。 -/
  | employerSide
  deriving DecidableEq, Repr, Inhabited

/-- 第 81 条的仲裁委员会：三方代表、主任来源，以及工会方面与仲裁委员会的层级。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ArbitrationTribunal where
  /-- 委员会实际包含的代表来源。 -/
  present : List TribunalSource
  /-- 主任的来源。 -/
  chair : TribunalSource
  /-- 工会方面的层级。 -/
  unionLevel : Nat
  /-- 仲裁委员会的层级（第 81 条要求工会代表"同级"）。 -/
  tribunalLevel : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 第 81 条的组成要件：劳动行政部门代表、同级工会代表、用人单位方面代表三方齐备，
    主任由劳动行政部门代表担任，且工会代表与仲裁委员会同级。 -/
@[legal_model]
def art81Composition (t : ArbitrationTribunal) : Prop :=
  .laborAdministration ∈ t.present ∧ .unionAtSameLevel ∈ t.present ∧
    .employerSide ∈ t.present ∧ t.chair = .laborAdministration ∧
      t.unionLevel = t.tribunalLevel

/-- 第 81 条的"同级"是组成要件：工会方面与仲裁委员会层级不同即不符合本条。 -/
theorem art81_cross_level_union_rep_unlawful (t : ArbitrationTribunal)
    (h : t.unionLevel ≠ t.tribunalLevel) : ¬ art81Composition t := by
  intro hc
  obtain ⟨_, _, _, _, hl⟩ := hc
  exact h hl

/-- **主任归属的对照**：调解委员会主任必由工会代表担任（第 80 条），仲裁委员会主任
    必由劳动行政部门代表担任（第 81 条），且确实存在符合第 81 条组成、主任不是工会
    代表的仲裁委员会——两条主任规则不可互换。

    这不是立法漏洞：调解属劳动关系内部协商机制，故由工会代表主持；仲裁属准司法程序，
    故由劳动行政部门代表主持。两条按各自程序性质配置主任，是对称的制度设计而非冲突。 -/
theorem art80_art81_chair_rules_differ :
    (∀ c : MediationCommittee, art80Composition c → c.chair = .union) ∧
      (∃ t : ArbitrationTribunal, art81Composition t ∧ t.chair ≠ .unionAtSameLevel) := by
  refine ⟨?_, ?_⟩
  · intro c h
    exact h.2.2.2
  · refine ⟨{ present := [.laborAdministration, .unionAtSameLevel, .employerSide],
              chair := .laborAdministration, unionLevel := 0, tribunalLevel := 0 }, ?_, ?_⟩
    · simp [art81Composition]
    · decide

/-- 把第 80 条的主任规则套到仲裁委员会上会得到空集：不存在主任由工会代表担任、
    同时符合第 81 条组成的仲裁委员会。 -/
theorem art81_tribunal_cannot_have_union_chair (t : ArbitrationTribunal)
    (h : art81Composition t) (hc : t.chair = .unionAtSameLevel) : False := by
  obtain ⟨_, _, _, hchair, _⟩ := h
  rw [hc] at hchair
  exact nomatch hchair

/-- 仲裁委员会的三方代表同样缺一不可。 -/
theorem art81_missing_party_breaks_composition (t : ArbitrationTribunal) (s : TribunalSource)
    (hs : s = .laborAdministration ∨ s = .unionAtSameLevel ∨ s = .employerSide)
    (hmiss : s ∉ t.present) : ¬ art81Composition t := by
  intro h
  obtain ⟨hl, hu, he, _, _⟩ := h
  rcases hs with rfl | rfl | rfl
  · exact hmiss hl
  · exact hmiss hu
  · exact hmiss he

/-! ## 六、第 83 条：裁决履行、十五日起诉期与强制执行 -/

/-- 第 83 条（与第 84 条第 2 款相同）的起诉期间：自收到仲裁裁决书之日起十五日。 -/
@[legal_model]
def suitPeriodDays : Nat := 15

/-- 通用期间判定：经过 `elapsed` 日是否仍在 `limit` 日期间之内（含届满日）。
    用 `abbrev` 是为了让 `decide` 能经由展开找到 `Nat` 的判定实例。 -/
@[legal_model]
abbrev withinDays (limit elapsed : Nat) : Prop := elapsed ≤ limit

/-- 第 83 条的十五日起诉期判定。 -/
@[legal_model]
abbrev withinSuitPeriod (elapsed : Nat) : Prop := withinDays suitPeriodDays elapsed

/-- **十五日与六十日的边界对偶**：第 14 日、第 15 日在期内，第 16 日逾期；
    第 59 日、第 60 日在期内，第 61 日逾期。六十日一侧的时效规则（起算点、中断中止、
    与一年的跨法比较）见 `LaborArbitrationLimitation`，此处只作边界常数对照。 -/
theorem day_boundaries_dual :
    withinDays 15 14 ∧ withinDays 15 15 ∧ ¬ withinDays 15 16 ∧
      withinDays 60 59 ∧ withinDays 60 60 ∧ ¬ withinDays 60 61 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- 起诉期短于申请仲裁期，故同一经过日数在两者上可能给出相反结论：
    第 30 日已过十五日起诉期，却仍在六十日期间之内。 -/
theorem suit_period_is_stricter_than_arbitration_period :
    (∀ e : Nat, withinSuitPeriod e → withinDays 60 e) ∧
      ∃ e : Nat, withinDays 60 e ∧ ¬ withinSuitPeriod e := by
  refine ⟨?_, ⟨30, ?_, ?_⟩⟩
  · intro e h
    simp only [withinSuitPeriod, withinDays, suitPeriodDays] at *
    omega
  · simp only [withinDays]; omega
  · simp only [withinSuitPeriod, withinDays, suitPeriodDays]; omega

/-- 当事人对仲裁裁决的回应事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure AwardFacts where
  /-- 是否在十五日内向人民法院起诉。 -/
  suedWithinPeriod : Bool
  /-- 是否已履行裁决。 -/
  performed : Bool
  deriving DecidableEq, Repr, Inhabited

/-- 第 83 条第 2 款：一方当事人在法定期限内不起诉又不履行仲裁裁决的，另一方当事人
    可以申请人民法院强制执行。 -/
@[legal_model]
def enforcementAvailable (f : AwardFacts) : Prop :=
  f.suedWithinPeriod = false ∧ f.performed = false

/-- 未在期限内起诉即视为对裁决无异议，第 82 条末句的履行义务由此产生。
    第 82 条的时效与裁决期限本身见 `LaborArbitrationLimitation`，本模块只引用其
    履行义务这一效果。 -/
@[legal_model]
def mustPerform (f : AwardFacts) : Prop := f.suedWithinPeriod = false

/-- 四种回应组合下能否申请强制执行：只有"不起诉且不履行"一种可以，
    这是第 83 条第 2 款两个条件的完整判定表。 -/
theorem enforcement_table (sued performed : Bool) :
    enforcementAvailable ⟨sued, performed⟩ ↔ sued = false ∧ performed = false := by
  cases sued <;> cases performed <;> simp [enforcementAvailable]

/-- 在十五日内起诉的，不得申请强制执行：起诉阻断了裁决的强制执行力。 -/
theorem timely_suit_bars_enforcement (f : AwardFacts) (h : f.suedWithinPeriod = true) :
    ¬ enforcementAvailable f := by
  intro he
  simp only [enforcementAvailable] at he
  rw [h] at he
  exact Bool.noConfusion he.1

/-- 已履行的，不得申请强制执行：强制执行以不履行为前提。 -/
theorem performance_bars_enforcement (f : AwardFacts) (h : f.performed = true) :
    ¬ enforcementAvailable f := by
  intro he
  simp only [enforcementAvailable] at he
  rw [h] at he
  exact Bool.noConfusion he.2

/-- 第 82 条末句与第 83 条的衔接：未在期限内起诉（视为无异议）却又不履行的，
    对方当事人可以申请强制执行。 -/
theorem nonperformance_after_acceptance_enables_enforcement (f : AwardFacts)
    (h : mustPerform f) (hp : f.performed = false) : enforcementAvailable f :=
  ⟨h, hp⟩

/-- 两种阻却事由各自独立地排除申请资格：只要及时起诉或已履行其中之一，
    即不得申请强制执行。 -/
theorem either_bar_blocks_enforcement (f : AwardFacts)
    (h : f.suedWithinPeriod = true ∨ f.performed = true) : ¬ enforcementAvailable f := by
  rcases h with h | h
  · exact timely_suit_bars_enforcement f h
  · exact performance_bars_enforcement f h

/-! ## 七、第 84 条：集体合同争议的双轨处理 -/

/-- 集体合同争议的两个阶段（第 84 条两款）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CollectivePhase where
  /-- 因签订集体合同发生的争议。 -/
  | conclusion
  /-- 因履行集体合同发生的争议。 -/
  | performance
  deriving DecidableEq, Repr, Inhabited

/-- 集体合同争议可用的处理步骤。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CollectiveStep where
  /-- 协商解决。 -/
  | negotiate
  /-- 由劳动行政部门组织有关各方协调处理。 -/
  | coordinate
  /-- 申请仲裁。 -/
  | arbitrate
  /-- 向人民法院提起诉讼。 -/
  | sue
  deriving DecidableEq, Repr, Inhabited

/-- 第 84 条的两条处理序列：签订争议为"协商—协调处理"，履行争议为
    "协商—仲裁—起诉"。 -/
@[legal_model]
def collectiveRoute : CollectivePhase → List CollectiveStep
  | .conclusion => [.negotiate, .coordinate]
  | .performance => [.negotiate, .arbitrate, .sue]

/-- 签订集体合同的争议不进入仲裁与诉讼：第 84 条第 1 款对这类争议只规定协调处理，
    这是它与第 79 条普通争议程序的关键差别。 -/
theorem conclusion_dispute_excludes_arbitration :
    .arbitrate ∉ collectiveRoute .conclusion ∧ .sue ∉ collectiveRoute .conclusion := by
  refine ⟨?_, ?_⟩ <;> decide

/-- 履行集体合同的争议仍须经仲裁才能起诉：第 84 条第 2 款与第 79 条的仲裁前置一致，
    第 79 条的必经性结论在此可直接援用。 -/
theorem performance_dispute_reuses_arbitration_first :
    collectiveRoute .performance = [.negotiate, .arbitrate, .sue] ∧
      (∀ mid : List Stage, Walks .filed mid .litigation → .arbitration ∈ mid) :=
  ⟨rfl, litigation_requires_arbitration⟩

/-- 协商在第 84 条是前置步骤：两类集体合同争议的处理序列都以协商开头。 -/
theorem negotiation_is_prerequisite_for_collective (p : CollectivePhase) :
    ∃ rest : List CollectiveStep, collectiveRoute p = .negotiate :: rest := by
  cases p
  · exact ⟨[.coordinate], rfl⟩
  · exact ⟨[.arbitrate, .sue], rfl⟩

/-- **对照定理**：集体合同争议的协商是法定前置，而普通劳动争议的协商不是前置——
    第 79 条的程序起点只能是申请调解或直接申请仲裁。 -/
theorem negotiation_required_for_collective_only :
    (∀ p : CollectivePhase, ∃ rest : List CollectiveStep,
        collectiveRoute p = .negotiate :: rest) ∧
      (∀ s : Stage, Move .filed s → s = .mediation ∨ s = .arbitration) :=
  ⟨negotiation_is_prerequisite_for_collective, first_step_is_mediation_or_arbitration⟩

/-- 集体合同争议可得的处置结果类型：协调处理不产生裁决。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CollectiveOutcome where
  /-- 协调处理（第 84 条第 1 款）。 -/
  | coordinated
  /-- 仲裁裁决（第 84 条第 2 款）。 -/
  | award
  deriving DecidableEq, Repr, Inhabited

/-- 各阶段可得的处置结果。 -/
@[legal_model]
def collectiveOutcome : CollectivePhase → CollectiveOutcome
  | .conclusion => .coordinated
  | .performance => .award

/-- 签订争议的处置不是裁决：协调处理与仲裁裁决性质不同，故该阶段不存在
    "不服裁决再起诉"的问题。 -/
theorem conclusion_yields_no_award : collectiveOutcome .conclusion ≠ .award := by
  decide

/-- 第 84 条第 2 款与第 83 条共用同一个十五日起诉期：两处的边界值一致，
    第 15 日在期内、第 16 日逾期。 -/
theorem both_suit_deadlines_share_boundary :
    withinSuitPeriod 15 ∧ ¬ withinSuitPeriod 16 ∧
      withinDays suitPeriodDays 15 ∧ ¬ withinDays suitPeriodDays 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨79, 0⟩, "1"⟩
  quotation := "劳动争议发生后，当事人可以向本单位劳动争议调解委员会申请调解；调解不成，当事人一方要求仲裁的，可以向劳动争议仲裁委员会申请仲裁。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (advance, art80Composition, art81Composition, collectiveOutcome, collectiveRoute, enforcementAvailable, mediationPrincipleApplies, modeledArticles, mustPerform, principled, suitPeriodDays, timely, withinDays, withinSuitPeriod)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 77 至 84 条核对劳动争议的处理程序路径与期限"
      scopeNote := "第 79 条确立调解自愿、仲裁前置、诉讼终局的路径，期限见第 82 条"
      assumptions := ["每一程序步骤的受理结果单独记录，不跨步推定"]
      externalFacts := ["争议发生事实、所选择的程序与每一程序的受理结果"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawDisputes
