import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Social.LaborContract.Basic

/-!
# CnLaw.Semantics.LaborLawContractFormation — 《劳动法》第三章前半（第 16 至 27 条）

依据条款：`corpus/labor_law.md` 第 87 行起第三章正文，第 89 至 157 行为第 16 条至第 27 条
（第 16 条劳动合同定义与订立义务、第 17 条订立与变更原则、第 18 条无效情形、第 19 条书面
形式与七项必备条款、第 20 条期限三类型与满十年强制无固定期限、第 21 条试用期上限、第 22 条
保密约定、第 23 条终止、第 24 条协商解除、第 25 条过失性解除四项、第 26 条非过失性解除三项
与三十日书面通知、第 27 条裁员程序与优先录用）。

## 一、与《劳动合同法》既有模型的分工

`CnLaw/Semantics/Social/LaborContract/` 下的 40 余个模块依据《劳动合同法》（2012 修正）
建模。本模块**不重写**已被覆盖的规则，只建模劳动法侧的规定，并写出两法参数差异定理，
差异定理的注释指回既有实现：

| 主题 | 既有实现 | 本模块的处理 |
| --- | --- | --- |
| 试用期分档上限（后法第 19 条） | `Basic.lean` 的 `maxProbationMonths`、`ProbationOverrun.lean` | 只证第 21 条「一律六个月」对分档上限的支配关系（`laborLaw_cap_dominates_lcl`）与两者相等的充要条件（`cap_equal_iff`） |
| 经济性裁员人数门槛与程序（后法第 41 条） | `EconomicLayoff.lean` | 只证第 27 条文本无人事门槛、无优先留用义务（`laborLaw_no_headcount_threshold`、`retention_gap`） |
| 竞业限制与补偿（后法第 23、24 条） | `Noncompete.lean`、`NoncompeteCompensation.lean` | 只证第 22 条只授权保密约定，不构成竞业限制的规范依据（`art22_no_noncompete_ground`） |
| 经济补偿与违法解除赔偿（后法第 47、87 条） | `Basic.lean`（`severanceFen`、`unlawfulTerminationDamagesFen`） | 不建模；第 28 条以下不在本模块范围 |
| 未订书面合同的双倍工资（后法第 82 条） | `Basic.lean`（`doubleWagePenaltyMonths`）、`FirstHireDoubleWage.lean` | 不建模；本模块只判第 19 条的书面形式要件 |
| 满十年续订无固定期限（后法第 14 条） | `Basic.lean`（`mustSignOpenEnded`、`SecondTermCase`） | 只写第 20 条第 2 款与后法第 14 条第 2 款第（一）项的强弱关系（`laborLaw_renewal_implies_lcl`、`lcl_renewal_strictly_stronger`） |
| 裁员说明与工会法第 23 条的关系 | `TradeUnions/UnionLaborLawCross.lean`（事前程序 vs 事后交涉） | 只建劳动法侧的程序要件与优先录用义务，不重复跨法结论 |

## 二、建模边界

1. **外部核定事实**（本模块只作为 `Bool` / `Nat` 输入接收，不作推断）：
   第 18 条「欺诈、威胁」的成立；第 25 条第（一）项「不符合录用条件」的证明、
   第（二）（三）项「严重违反」「严重失职、营私舞弊、重大损害」的程度判断；
   第 26 条第（一）项医疗期是否届满、第（二）项「不能胜任工作」的考核结论、
   第（三）项「客观情况发生重大变化」的认定；第 27 条「濒临破产进行法定整顿期间」
   「生产经营状况发生严重困难」「确需裁减人员」。
2. **裁量**：第 21、22、24 条为授权性规范（「可以」），约定与否本身不产生违法性；
   本模块只约束上限与法定要件。
3. **不建模**：劳动关系的事实认定标准（第 16 条只取「是否建立」「是否订约」两个状态位）；
   第 19 条各必备条款的具体内容；第 27 条裁减方案的具体构成；第 28 条以下的补偿、
   限制解除与工会救济。
4. **解释性前提**（非文本直陈，已在对应定理的 docstring 中标注）：超出第 21 条上限的
   试用期约定部分不作为第 25 条第（一）项的基础；「六个月内」按次月起算六个月内（含第六个月）
   理解为优先录用义务期间。
-/

namespace CnLaw.Semantics.LaborLawContractFormation

open CnLaw
open CnLaw.Generated.LaborLaw
open CnLaw.Semantics.LaborContract (maxProbationMonths ContractKind)

/-! ## 一、条文骨架覆盖（第 16 至 27 条） -/

/-- 第三章前半的十二条，按条号升序取自生成骨架 `CnLaw.Generated.Social.LaborLaw`。 -/
@[legal_model]
def chapterArticles : List Sec :=
  [sec_16, sec_17, sec_18, sec_19, sec_20, sec_21,
   sec_22, sec_23, sec_24, sec_25, sec_26, sec_27]

/-- 骨架覆盖定理（第 16 至 27 条）：十二条连续、条号恰为 16 至 27，无缺号无重号。
    适用范围：只核对生成骨架的条号登记，不涉及条文内容。 -/
theorem chapterArticles_articleNos :
    chapterArticles.map Sec.articleNo = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by
  decide

/-- 效力登记定理（第 16 至 27 条）：本模块引用的十二条在语料中均登记为现行有效。
    适用边界：骨架若把某条登记为已废止或已修正，本定理即失败。 -/
theorem chapterArticles_all_inForce :
    chapterArticles.all (fun s => decide (s.status = Status.inForce)) = true := by
  decide

/-- 分项登记对应定理（第 18、19、25、26 条）：骨架登记的分项数依次为 2、7、4、3，
    与下文四处穷尽性枚举一一对应；任一条漏登分项则本定理失败。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem chapterArticles_item_counts :
    sec_18.childPaths.length = 2 ∧ sec_19.childPaths.length = 7 ∧
      sec_25.childPaths.length = 4 ∧ sec_26.childPaths.length = 3 := by
  decide

/-! ## 二、第 16 条：劳动合同的定义与订立义务

第十六条：「劳动合同是劳动者与用人单位确立劳动关系、明确双方权利和义务的协议。
建立劳动关系应当订立劳动合同。」 -/

/-- 第 16 条第 1 款的两个定义要素。二者都是外部事实：一份协议是否确立劳动关系、
    是否明确双方权利义务，由裁判者认定，本模块只接收结论。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure DefinitionalElements where
  /-- 是否确立劳动关系。 -/
  establishesRelation : Bool
  /-- 是否明确双方权利和义务。 -/
  definesRightsAndObligations : Bool
deriving DecidableEq, Repr

/-- 第 16 条第 1 款的定义判据：须同时「确立劳动关系」与「明确权利义务」。 -/
@[legal_model]
def IsEmploymentContract (e : DefinitionalElements) : Prop :=
  e.establishesRelation = true ∧ e.definesRightsAndObligations = true

/-- 定义要素穷尽定理（第 16 条第 1 款）：要素齐备当且仅当两个状态位全为真，
    不存在第三种构成劳动合同的方式。适用边界：不判断劳务合同、承揽合同等其他合同类型。 -/
theorem art16_definition_iff (e : DefinitionalElements) :
    IsEmploymentContract e ↔ e = ⟨true, true⟩ := by
  rcases e with ⟨r, o⟩
  cases r <;> cases o <;> simp [IsEmploymentContract]

/-- 第 16 条第 2 款的两项事实：是否已建立劳动关系、是否已订立劳动合同。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure RelationState where
  relationEstablished : Bool
  contractConcluded : Bool
deriving DecidableEq, Repr

/-- 第 16 条第 2 款的规范表述：建立劳动关系者应当订立劳动合同。 -/
@[legal_model]
def CompliesArt16 (s : RelationState) : Prop :=
  s.relationEstablished = true → s.contractConcluded = true

/-- 违法状态刻画定理（第 16 条第 2 款）：违反订立义务当且仅当「已建立劳动关系而未订约」。
    这正是后法第 82 条双倍工资的事实基础（该后果由 `Basic.doubleWagePenaltyMonths`
    与 `FirstHireDoubleWage.lean` 建模，本模块不重复）。 -/
theorem art16_violation_iff (s : RelationState) :
    ¬ CompliesArt16 s ↔ s.relationEstablished = true ∧ s.contractConcluded = false := by
  rcases s with ⟨r, c⟩
  cases r <;> cases c <;> simp [CompliesArt16]

/-- 非空洞性定理（第 16 条第 2 款）：确实存在「已用工、未订约」的违法状态，
    故该款的义务不能被解释为对所有情形都自动满足。 -/
theorem art16_violation_exists : ∃ s : RelationState, ¬ CompliesArt16 s :=
  ⟨⟨true, false⟩, by simp [CompliesArt16]⟩

/-- 义务触发条件定理（第 16 条第 2 款）：未建立劳动关系时，订立义务不被触发。
    适用边界：本定理只说规范射程，不评价未用工即签约的效力。 -/
theorem art16_no_relation_no_duty (s : RelationState) (h : s.relationEstablished = false) :
    CompliesArt16 s := by
  intro hh
  rw [h] at hh
  cases hh

/-- 单向性定理（第 16 条第 2 款）：订立义务是「关系 → 合同」的单向要求，
    不能由「签了合同」反推「已建立劳动关系」。反例：合同已订而关系未建立。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art16_contract_does_not_imply_relation :
    ¬ ∀ s : RelationState, s.contractConcluded = true → s.relationEstablished = true := by
  intro h
  have hc : (⟨false, true⟩ : RelationState).relationEstablished = true := h ⟨false, true⟩ rfl
  cases hc

/-! ## 三、第 17 条：订立与变更的原则

第十七条：「订立和变更劳动合同，应当遵循平等自愿、协商一致的原则，不得违反法律、
行政法规的规定。劳动合同依法订立即具有法律约束力，当事人必须履行劳动合同规定的义务。」 -/

/-- 第 17 条第 1 款的四项原则性事实，均为外部核定或裁量判断。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FormationFacts where
  /-- 双方法律地位平等（不含从属性的事实判断）。 -/
  equalStanding : Bool
  /-- 意思表示自愿。 -/
  voluntary : Bool
  /-- 经协商达成一致。 -/
  consensus : Bool
  /-- 不违反法律、行政法规。 -/
  lawful : Bool
deriving DecidableEq, Repr

/-- 第 17 条第 1 款的合规判据：四项原则同时满足。 -/
@[legal_model]
def CompliesArt17 (f : FormationFacts) : Prop :=
  f.equalStanding = true ∧ f.voluntary = true ∧ f.consensus = true ∧ f.lawful = true

/-- 四项计数。用于把「四项原则」表述成可计算判据。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def FormationFacts.trueCount (f : FormationFacts) : Nat :=
  (if f.equalStanding = true then 1 else 0) + (if f.voluntary = true then 1 else 0) +
    (if f.consensus = true then 1 else 0) + (if f.lawful = true then 1 else 0)

/-- 计数判据定理（第 17 条第 1 款）：合规当且仅当四项原则全部成立（计数为 4）。
    适用边界：四项均为外部判断，本定理只保证组合逻辑，不给出各项的认定标准。 -/
theorem art17_trueCount_iff (f : FormationFacts) : CompliesArt17 f ↔ f.trueCount = 4 := by
  rcases f with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [CompliesArt17, FormationFacts.trueCount]

/-- 三项不足定理（第 17 条第 1 款）：任缺一项即不合规，故「四项原则」不是可替代的清单，
    而是累积条件。 -/
theorem art17_three_of_four_insufficient :
    ∃ f : FormationFacts, f.trueCount = 3 ∧ ¬ CompliesArt17 f :=
  ⟨⟨true, true, true, false⟩, by decide, by simp [CompliesArt17]⟩

/-- 第 17 条第 2 款的约束力判据：依法订立即产生法律约束力。 -/
@[legal_model]
def Binding (f : FormationFacts) : Prop := CompliesArt17 f

/-- 违法阻断定理（第 17 条第 1 款与第 2 款的衔接）：违反法律、行政法规的，不产生
    法律约束力。该结论在第 18 条第（一）项另有独立的无效事由表述，本定理只做衔接。 -/
theorem art17_violation_blocks_binding (f : FormationFacts) (h : f.lawful = false) :
    ¬ Binding f := by
  intro hb
  have hlawful : f.lawful = true := hb.2.2.2
  rw [h] at hlawful
  cases hlawful

/-- 独立性定理（第 17 条第 1 款）：四项原则互不蕴含——对每一项都能造出「只缺该项、
    其余三项成立」的配置，故没有任何一项可以被另一项替代。该款同时约束「订立」与
    「变更」，两者共用这一判据。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art17_four_principles_independent :
    (∃ f : FormationFacts, f.trueCount = 3 ∧ f.equalStanding = false) ∧
      (∃ f : FormationFacts, f.trueCount = 3 ∧ f.voluntary = false) ∧
        (∃ f : FormationFacts, f.trueCount = 3 ∧ f.consensus = false) ∧
          (∃ f : FormationFacts, f.trueCount = 3 ∧ f.lawful = false) :=
  ⟨⟨⟨false, true, true, true⟩, by decide, rfl⟩, ⟨⟨true, false, true, true⟩, by decide, rfl⟩,
   ⟨⟨true, true, false, true⟩, by decide, rfl⟩, ⟨⟨true, true, true, false⟩, by decide, rfl⟩⟩

/-! ## 四、第 18 条：无效劳动合同

第十八条：「下列劳动合同无效：（一）违反法律、行政法规的劳动合同；（二）采取欺诈、
威胁等手段订立的劳动合同。无效的劳动合同，从订立的时候起，就没有法律约束力。
确认劳动合同部分无效的，如果不影响其余部分的效力，其余部分仍然有效。
劳动合同的无效，由劳动争议仲裁委员会或者人民法院确认。」 -/

/-- 第 18 条第 1 款的两项无效事由。枚举的封闭性即该款的穷尽性主张。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive InvalidityGround where
  | violatesLaw
  | fraudOrThreat
deriving DecidableEq, Repr

/-- 两项事由的清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def InvalidityGround.all : List InvalidityGround := [.violatesLaw, .fraudOrThreat]

/-- 项号（第 18 条第 1 款第（一）（二）项）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def InvalidityGround.item : InvalidityGround → Nat
  | .violatesLaw => 1
  | .fraudOrThreat => 2

@[simp, legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem invalidityGround_mem_all (g : InvalidityGround) : g ∈ InvalidityGround.all := by
  cases g <;> decide

/-- 穷尽性定理（第 18 条第 1 款）：无效事由只有两项，不存在第三项。
    适用边界：只穷尽该款列举的事由；其他法律另有无效规定的，不在本款射程。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art18_two_grounds_exhaustive (g : InvalidityGround) :
    g = .violatesLaw ∨ g = .fraudOrThreat := by
  cases g <;> simp

/-- 清单完整性定理（第 18 条第 1 款）：两项、无重复、项号为 1 与 2。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art18_two_grounds_count :
    InvalidityGround.all.length = 2 ∧ InvalidityGround.all.eraseDups.length = 2 ∧
      InvalidityGround.all.map InvalidityGround.item = [1, 2] := by
  decide

/-- 无效认定的事实输入：两项事由是否成立，均由外部核定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ValidityFacts where
  violatesLaw : Bool
  fraudOrThreat : Bool
deriving DecidableEq, Repr

/-- 第 18 条第 1 款的认定结果：已成立的事由清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def ValidityFacts.grounds (v : ValidityFacts) : List InvalidityGround :=
  InvalidityGround.all.filter (fun g =>
    match g with
    | .violatesLaw => v.violatesLaw
    | .fraudOrThreat => v.fraudOrThreat)

/-- 有效判据：没有任何一项事由成立。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
abbrev ValidityFacts.Valid (v : ValidityFacts) : Prop := v.grounds = []

/-- 有效等价定理（第 18 条第 1 款）：合同有效当且仅当两项事由均不成立。
    适用边界：有效性只依该款两项事由判断，不含其他法律的效力规定。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art18_valid_iff (v : ValidityFacts) :
    v.Valid ↔ v.violatesLaw = false ∧ v.fraudOrThreat = false := by
  rcases v with ⟨a, b⟩
  cases a <;> cases b <;> simp [ValidityFacts.Valid, ValidityFacts.grounds, InvalidityGround.all]

/-- 事由数上界定理（第 18 条第 1 款）：任何合同的无效事由不超过两项，
    即该款封闭列举在计数上成立。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art18_at_most_two_grounds (v : ValidityFacts) : v.grounds.length ≤ 2 := by
  rcases v with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- 自始无效定理（第 18 条第 2 款）：无效合同在订立后的任一时点都没有法律约束力，
    即「从订立的时候起」不是溯及力问题而是自始不产生。 -/
@[legal_model]
def bindingForceAt (v : ValidityFacts) (_day : Nat) : Bool := decide v.Valid

/-- 自始无效定理（第 18 条第 2 款）：无效合同在任意时点的约束力恒为假。 -/
theorem art18_invalid_never_binding (v : ValidityFacts) (h : ¬ v.Valid) (day : Nat) :
    bindingForceAt v day = false := by
  simp only [bindingForceAt, decide_eq_false_iff_not]
  exact h

/-- 对照定理（第 18 条第 2 款）：有效合同自订立时（第 0 日）起即有约束力，
    与无效合同的自始无约束力构成互补。 -/
theorem art18_valid_binding_from_start (v : ValidityFacts) (h : v.Valid) :
    bindingForceAt v 0 = true := by
  simp only [bindingForceAt, decide_eq_true_eq]
  exact h

/-- 部分无效的两项事实：某部分是否无效、其余部分效力是否依附于该部分。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PartialInvalidity where
  partInvalid : Bool
  restDependsOnPart : Bool
deriving DecidableEq, Repr

/-- 第 18 条第 3 款前半：部分无效且其余部分依附于无效部分时，整体无效。 -/
@[legal_model]
def WholeInvalid (p : PartialInvalidity) : Prop :=
  p.partInvalid = true ∧ p.restDependsOnPart = true

/-- 第 18 条第 3 款后半：其余部分不受影响时，其余部分仍有效。 -/
@[legal_model]
def RestSurvives (p : PartialInvalidity) : Prop :=
  p.partInvalid = false ∨ p.restDependsOnPart = false

/-- 二分支穷尽定理（第 18 条第 3 款）：任一情形或整体无效、或其余部分存活，
    不存在第三种处理。 -/
theorem art18_partial_dichotomy (p : PartialInvalidity) : WholeInvalid p ∨ RestSurvives p := by
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> simp [WholeInvalid, RestSurvives]

/-- 互斥定理（第 18 条第 3 款）：整体无效与其余部分存活不能同时成立，
    故该款是一个真正的二分而非两种可叠加的效果。 -/
theorem art18_partial_exclusive (p : PartialInvalidity) : ¬ (WholeInvalid p ∧ RestSurvives p) := by
  rintro ⟨⟨h1, h2⟩, h3 | h3⟩
  · rw [h1] at h3; cases h3
  · rw [h2] at h3; cases h3

/-- 确认主体（第 18 条第 4 款）：争议仲裁机构、人民法院，以及用人单位。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive InvalidityConfirmer where
  | laborArbitration
  | peopleCourt
  | employer
deriving DecidableEq, Repr

/-- 第 18 条第 4 款的确认权限：只有仲裁机构与人民法院有权确认无效。 -/
@[legal_model]
def canConfirmInvalidity : InvalidityConfirmer → Bool
  | .laborArbitration => true
  | .peopleCourt => true
  | .employer => false

/-- 权限穷尽定理（第 18 条第 4 款）：有权确认无效者恰为仲裁机构与人民法院，
    用人单位自行宣告无效不在其列。适用边界：本定理只判确认权限归属，
    不判断用人单位在争议中的抗辩权。 -/
theorem art18_confirmer_exhaustive (c : InvalidityConfirmer) :
    canConfirmInvalidity c = true ↔ c = .laborArbitration ∨ c = .peopleCourt := by
  cases c <;> simp [canConfirmInvalidity]

/-! ## 五、第 19 条：书面形式与七项必备条款

第十九条：「劳动合同应当以书面形式订立，并具备以下条款：（一）劳动合同期限；
（二）工作内容；（三）劳动保护和劳动条件；（四）劳动报酬；（五）劳动纪律；
（六）劳动合同终止的条件；（七）违反劳动合同的责任。劳动合同除前款规定的必备条款外，
当事人可以协商约定其他内容。」 -/

/-- 第 19 条第 1 款的七项必备条款。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive MandatoryClause where
  | term
  | workContent
  | laborProtectionAndConditions
  | remuneration
  | laborDiscipline
  | terminationConditions
  | breachLiability
deriving DecidableEq, Repr

/-- 七项必备条款的清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def MandatoryClause.all : List MandatoryClause :=
  [.term, .workContent, .laborProtectionAndConditions, .remuneration,
   .laborDiscipline, .terminationConditions, .breachLiability]

/-- 项号（第 19 条第 1 款第（一）至（七）项）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def MandatoryClause.item : MandatoryClause → Nat
  | .term => 1
  | .workContent => 2
  | .laborProtectionAndConditions => 3
  | .remuneration => 4
  | .laborDiscipline => 5
  | .terminationConditions => 6
  | .breachLiability => 7

@[simp, legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem mandatoryClause_mem_all (c : MandatoryClause) : c ∈ MandatoryClause.all := by
  cases c <;> decide

/-- 穷尽性定理（第 19 条第 1 款）：必备条款只有七项，不存在第八项，
    也不存在未列举却仍属「必备」的条款。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_seven_items_exhaustive (c : MandatoryClause) : c ∈ MandatoryClause.all :=
  mandatoryClause_mem_all c

/-- 清单完整性定理（第 19 条第 1 款）：七项、无重复、项号恰为 1 至 7。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_seven_items_count :
    MandatoryClause.all.length = 7 ∧ MandatoryClause.all.eraseDups.length = 7 ∧
      MandatoryClause.all.map MandatoryClause.item = [1, 2, 3, 4, 5, 6, 7] := by
  decide

/-- 合同草案：是否书面、七项条款的具备状态、以及必备条款之外协商约定的其他内容。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Draft where
  writtenForm : Bool
  present : MandatoryClause → Bool
  agreedOther : List String

/-- 第 19 条第 1 款的条款齐备判据。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def Draft.Complete (d : Draft) : Prop := ∀ c, d.present c = true

/-- 单一缺失即不齐备定理（第 19 条第 1 款）：任何一项必备条款缺失，合同即不合该款。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_missing_clause_incomplete (d : Draft) (c : MandatoryClause)
    (h : d.present c = false) : ¬ d.Complete := by
  intro hc
  have := hc c
  rw [h] at this
  cases this

/-- 逐项强制性定理（第 19 条第 1 款）：对七项中的任意一项，都能构造出「只缺该项」的草案
    且该草案不合规，故七项均为强制，无一可省略。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_each_clause_is_mandatory (c : MandatoryClause) :
    ¬ (Draft.mk true (fun x => decide (x ≠ c)) []).Complete := by
  intro h
  have := h c
  simp at this

/-- 形式与内容独立定理（第 19 条第 1 款）：条款齐备不保证书面形式，书面形式也不保证
    条款齐备——「应当以书面形式订立」与「并具备以下条款」是两个独立要件
    （后法第 82 条对未订书面合同另设双倍工资后果，见 `Basic.doubleWagePenaltyMonths`）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_form_and_content_independent :
    (∃ d : Draft, d.Complete ∧ d.writtenForm = false) ∧
      (∃ d : Draft, d.writtenForm = true ∧ ¬ d.Complete) :=
  ⟨⟨Draft.mk false (fun _ => true) [], by intro c; rfl, rfl⟩,
   ⟨Draft.mk true (fun x => decide (x ≠ .term)) [],
    rfl, by
      intro h
      have := h .term
      simp at this⟩⟩

/-- 第 19 条第 1 款的合规判据：书面形式且条款齐备。 -/
@[legal_model]
def CompliesArt19 (d : Draft) : Prop := d.writtenForm = true ∧ d.Complete

/-- 缺项刻画定理（第 19 条第 1 款）：合规当且仅当书面且不存在任何缺失条款——
    把「七项齐备」等价于「缺项集合为空」，是逐项核查实现与条文对应关系的判据。
    适用边界：不含第 19 条第 2 款「协商约定其他内容」的合法性判断。 -/
theorem art19_complies_iff (d : Draft) :
    CompliesArt19 d ↔ d.writtenForm = true ∧ ¬ ∃ c, d.present c = false := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro ⟨c, hc⟩
    have := h2 c
    rw [hc] at this
    cases this
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro c
    cases h : d.present c with
    | true => rfl
    | false => exact (h2 ⟨c, h⟩).elim

/-- 其他内容不补足定理（第 19 条第 2 款）：协商约定的其他内容再充分，也不能替代必备条款；
    故「约定了别的内容」不构成对第 1 款的遵守。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_other_content_does_not_cure :
    ∃ d : Draft, d.agreedOther = ["补充协议", "保密条款"] ∧ ¬ d.Complete :=
  ⟨Draft.mk true (fun _ => false) ["补充协议", "保密条款"], rfl, by
    intro h
    have := h .term
    simp at this⟩

/-- 单调性定理（第 19 条第 1 款）：在齐备的草案上追加条款不会破坏齐备性，
    即必备条款集合只增不减，缺失才是唯一缺陷来源。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art19_complete_monotone (d : Draft) (h : d.Complete) (c : MandatoryClause) :
    (Draft.mk d.writtenForm (fun x => if x = c then true else d.present x) d.agreedOther).Complete := by
  intro x
  by_cases hx : x = c
  · simp [hx]
  · simp [hx, h x]

/-! ## 六、第 20 条：期限类型与满十年强制无固定期限

第二十条：「劳动合同的期限分为有固定期限、无固定期限和以完成一定的工作为期限。
劳动者在同一用人单位连续工作满十年以上，当事人双方同意续延劳动合同的，如果劳动者
提出订立无固定期限的劳动合同，应当订立无固定期限的劳动合同。」 -/

/-- 第 20 条第 1 款的三种期限类型。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive TermKind where
  | fixedTerm
  | openEnded
  | projectBased
deriving DecidableEq, Repr

/-- 三种期限类型的清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def TermKind.all : List TermKind := [.fixedTerm, .openEnded, .projectBased]

/-- 穷尽性定理（第 20 条第 1 款）：期限类型只有三种，不存在第四种。
    适用边界：后法第 68 条的非全日制用工属工时形态，不构成第四种期限类型。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art20_three_kinds_exhaustive (k : TermKind) :
    k = .fixedTerm ∨ k = .openEnded ∨ k = .projectBased := by
  cases k <;> simp

/-- 清单完整性定理（第 20 条第 1 款）：三种、无重复。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art20_three_kinds_count :
    TermKind.all.length = 3 ∧ TermKind.all.eraseDups.length = 3 := by
  decide

/-- 第 20 条第 2 款的三项事实：连续工作年数、双方是否同意续延、劳动者是否提出订立
    无固定期限合同。三项均属外部核定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure RenewalFacts where
  continuousYears : Nat
  bothAgreeToRenew : Bool
  workerRequestsOpenEnded : Bool
deriving DecidableEq, Repr

/-- 第 20 条第 2 款的强制订立判据：满十年、双方同意续延、劳动者提出，三者同时具备。 -/
@[legal_model]
def mustConcludeOpenEnded (f : RenewalFacts) : Bool :=
  decide (10 ≤ f.continuousYears) && f.bothAgreeToRenew && f.workerRequestsOpenEnded

/-- 十年门槛定理（第 20 条第 2 款）：在双方同意续延且劳动者提出的前提下，
    强制订立义务的成立当且仅当连续工作满十年。 -/
theorem art20_ten_year_threshold (f : RenewalFacts) (agree : f.bothAgreeToRenew = true)
    (request : f.workerRequestsOpenEnded = true) :
    mustConcludeOpenEnded f = true ↔ 10 ≤ f.continuousYears := by
  simp [mustConcludeOpenEnded, agree, request]

/-- 边界跳变定理（第 20 条第 2 款）：九年不强制、十年强制，门槛值为十且无过渡带。 -/
theorem art20_boundary_jump :
    mustConcludeOpenEnded ⟨9, true, true⟩ = false ∧
      mustConcludeOpenEnded ⟨10, true, true⟩ = true := by
  decide

/-- 劳动者提出要件定理（第 20 条第 2 款）：劳动者未提出订立无固定期限合同的，
    即使满十年且双方同意续延，也不产生强制订立义务。 -/
theorem art20_no_request_no_duty (f : RenewalFacts) (h : f.workerRequestsOpenEnded = false) :
    mustConcludeOpenEnded f = false := by
  simp [mustConcludeOpenEnded, h]

/-- 续延合意要件定理（第 20 条第 2 款）：双方未就续延达成一致的，不产生强制订立义务；
    这是该款与后法第 14 条第 2 款第（一）项的实质分野。 -/
theorem art20_no_consensus_no_duty (f : RenewalFacts) (h : f.bothAgreeToRenew = false) :
    mustConcludeOpenEnded f = false := by
  simp [mustConcludeOpenEnded, h]

/-- 不满十年一律不强制定理（第 20 条第 2 款）：连续工作不超过九年的，任何组合下都不触发
    强制订立义务。 -/
theorem art20_under_ten_years_never_mandatory (f : RenewalFacts) (h : f.continuousYears ≤ 9) :
    mustConcludeOpenEnded f = false := by
  have hlt : ¬ (10 ≤ f.continuousYears) := by omega
  simp [mustConcludeOpenEnded, hlt]

/-- 《劳动合同法》第 14 条第 2 款第（一）项的对应判据：满十年且劳动者提出或同意续订
    （劳动者未要求订立固定期限合同），不要求用人单位同意续延。
    既有实现见 `Basic.mustSignOpenEnded`、`Basic.SecondTermCase`。 -/
@[legal_model]
def lclMustConcludeOpenEnded (f : RenewalFacts) : Bool :=
  decide (10 ≤ f.continuousYears) && f.workerRequestsOpenEnded

/-- 差异定理（第 20 条第 2 款 vs 后法第 14 条第 2 款第（一）项）：劳动法的强制订立
    包含「双方同意续延」要件，故其成立必然蕴含后法判据成立——后法放宽了合意要件。 -/
theorem laborLaw_renewal_implies_lcl (f : RenewalFacts) :
    mustConcludeOpenEnded f = true → lclMustConcludeOpenEnded f = true := by
  intro h
  simp only [mustConcludeOpenEnded, lclMustConcludeOpenEnded, Bool.and_eq_true] at h ⊢
  exact ⟨h.1.1, h.2⟩

/-- 严格强弱定理（第 20 条第 2 款 vs 后法第 14 条第 2 款第（一）项）：存在满十年、
    劳动者提出订立无固定期限合同、但用人单位不同意续延的情形——后法要求订立，
    劳动法不要求。此即两法在无固定期限合同上的实质差异。
    适用边界：两法判据都以「续订实际发生（或劳动者提出续订）」为前提，本定理只在
    该前提内比较合意要件的强弱；用人单位拒绝续订的后果（后法第 14、48 条的违法终止）
    不在本模块范围。 -/
theorem lcl_renewal_strictly_stronger :
    ∃ f : RenewalFacts,
      lclMustConcludeOpenEnded f = true ∧ mustConcludeOpenEnded f = false :=
  ⟨⟨10, false, true⟩, by decide, by decide⟩

/-! ## 七、第 21 条：试用期上限

第二十一条：「劳动合同可以约定试用期。试用期最长不得超过六个月。」 -/

/-- 第 21 条的试用期上限：六个月，且不区分合同期限档次。
    对照 `CnLaw.Semantics.LaborContract.maxProbationMonths`（后法第 19 条第 1 款的分档上限：
    不满三个月不得约定、一年以下不超过一个月、一至三年不超过两个月、三年以上不超过六个月）。 -/
@[legal_model]
def probationCapMonths : Nat := 6

/-- 上限相邻性定理（第 21 条）：六个月合法、七个月违法，上限值恰为六。
    适用边界：只判上限，不判「可以约定」的裁量与试用期工资（后者见 `Basic`）。 -/
theorem art21_six_month_boundary :
    ¬ (7 ≤ probationCapMonths) ∧ 6 ≤ probationCapMonths := by
  decide

/-- 支配定理（第 21 条 vs 后法第 19 条）：后法的分档上限在任何合同种类下都不超过劳动法的
    一律六个月上限，故劳动法第 21 条不构成对后法分档规则的更严限制。 -/
theorem laborLaw_cap_dominates_lcl (k : ContractKind) :
    maxProbationMonths k ≤ probationCapMonths := by
  rcases k with m | _ | _ | _
  · by_cases h3 : m < 3
    · simp [maxProbationMonths, probationCapMonths, h3]
    · by_cases h12 : m < 12
      · simp [maxProbationMonths, probationCapMonths, h3, h12]
      · by_cases h36 : m < 36
        · simp [maxProbationMonths, probationCapMonths, h3, h12, h36]
        · simp [maxProbationMonths, probationCapMonths, h3, h12, h36]
  · simp [maxProbationMonths, probationCapMonths]
  · simp [maxProbationMonths, probationCapMonths]
  · simp [maxProbationMonths, probationCapMonths]

/-- 相等条件定理（第 21 条 vs 后法第 19 条）：分档上限与一律六个月相等，当且仅当合同期限
    不少于三十六个月；其余期限档次上后法一律更严。 -/
theorem cap_equal_iff (m : Nat) :
    maxProbationMonths (.fixedTerm m) = probationCapMonths ↔ 36 ≤ m := by
  by_cases h3 : m < 3
  · have hge : ¬ 36 ≤ m := by omega
    simp [maxProbationMonths, probationCapMonths, h3, hge]
  · by_cases h12 : m < 12
    · have hge : ¬ 36 ≤ m := by omega
      simp [maxProbationMonths, probationCapMonths, h3, h12, hge]
    · by_cases h36 : m < 36
      · have hge : ¬ 36 ≤ m := by omega
        simp [maxProbationMonths, probationCapMonths, h3, h12, h36, hge]
      · have hge : 36 ≤ m := by omega
        simp [maxProbationMonths, probationCapMonths, h3, h12, h36, hge]

/-- 差异定理（第 21 条 vs 后法第 19 条第 1 款）：两个月期限的合同，后法禁止约定试用期
    （上限 0 个月），劳动法文本未设此门槛，其上限仍为六个月。这是两法在试用期上的
    参数差异中最极端的一档。 -/
theorem lcl_forbids_where_laborLaw_allows :
    maxProbationMonths (.fixedTerm 2) = 0 ∧ probationCapMonths = 6 := by
  decide

/-- 差异定理（第 21 条 vs 后法第 19 条第 1 款）：十一个月（不满一年）的合同，
    后法上限一个月，劳动法上限六个月，相差五个月；十二个月起后法跳到两个月档
    （见 `Basic.maxProbationMonths`），差额缩为四个月。 -/
theorem under_one_year_cap_gap :
    maxProbationMonths (.fixedTerm 11) = 1 ∧ probationCapMonths - 1 = 5 := by
  decide

/-- 试用期约定：已约定的月数（0 表示未约定）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ProbationAgreement where
  agreedMonths : Nat
deriving DecidableEq, Repr

/-- 第 21 条的合法性判据：不超过上限即合法。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
abbrev ProbationAgreement.Lawful (p : ProbationAgreement) : Prop := p.agreedMonths ≤ probationCapMonths

/-- 裁量定理（第 21 条「可以约定」）：不约定试用期在任何情形下都合法。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art21_no_probation_lawful : (ProbationAgreement.mk 0).Lawful := by
  decide

/-- 反例定理（第 21 条）：约定七个月试用期即超出上限，为违法约定。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art21_seven_months_unlawful : ¬ (ProbationAgreement.mk 7).Lawful := by
  decide

/-- 交叉定理（第 21 条 × 第 25 条第（一）项）：第 25 条第（一）项以「试用期间」为前提，
    故未约定试用期时该项无适用空间；超出第 21 条上限的约定部分不作为该项的基础。
    适用边界：后一句是本模块采用的解释口径（超出上限部分无效），非文本直陈。 -/
@[legal_model]
def probationGroundUsable (p : ProbationAgreement) : Bool :=
  decide (0 < p.agreedMonths && p.agreedMonths ≤ probationCapMonths)

/-- 交叉定理（第 21 条 × 第 25 条第（一）项）：试用期为零或超限时，第 25 条第（一）项
    不可用；六个月时可用。 -/
theorem probation_ground_boundaries :
    probationGroundUsable ⟨0⟩ = false ∧ probationGroundUsable ⟨6⟩ = true ∧
      probationGroundUsable ⟨7⟩ = false := by
  decide

/-! ## 八、第 22 条：保密事项的约定

第二十二条：「劳动合同当事人可以在劳动合同中约定保守用人单位商业秘密的有关事项。」 -/

/-- 两类与商业秘密有关的约定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive SecretClauseKind where
  | confidentiality
  | nonCompete
deriving DecidableEq, Repr

/-- 第 22 条的授权范围：只授权约定保守商业秘密事项。
    竞业限制及其补偿由后法第 23、24 条创设，既有实现见 `Noncompete.lean` 与
    `NoncompeteCompensation.lean`。 -/
@[legal_model]
def groundedInArt22 : SecretClauseKind → Bool
  | .confidentiality => true
  | .nonCompete => false

/-- 射程定理（第 22 条）：第 22 条能作为规范依据的约定只有保密约定。 -/
theorem art22_no_noncompete_ground (k : SecretClauseKind) :
    groundedInArt22 k = true → k = .confidentiality := by
  cases k <;> simp [groundedInArt22]

/-- 反例定理（第 22 条）：竞业限制不能以第 22 条为依据，其规范基础在后法第 23 条第 2 款
    与第 24 条。 -/
theorem art22_noncompete_ungrounded : groundedInArt22 .nonCompete = false := by
  decide

/-- 保密与竞业限制的条款组合：是否约定保密、是否约定竞业限制、是否约定竞业限制补偿。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure SecretTerms where
  confidentiality : Bool
  nonCompete : Bool
  nonCompeteCompensation : Bool
deriving DecidableEq, Repr

/-- 有效性判据：竞业限制须有补偿（后法第 23 条第 2 款）；保密约定不要求对价。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def SecretTerms.Valid : SecretTerms → Prop
  | t => t.nonCompete = true → t.nonCompeteCompensation = true

/-- 差异定理（第 22 条 vs 后法第 23 条第 2 款）：单纯保密约定无补偿仍然有效——
    第 22 条不要求对价，这是保密义务与竞业限制义务的关键区别。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art22_confidentiality_without_compensation :
    SecretTerms.Valid ⟨true, false, false⟩ := by
  intro h
  cases h

/-- 差异定理（第 22 条 vs 后法第 23 条第 2 款）：约定竞业限制而不约定补偿的，不能依后法
    获得支持；本定理与上一条共同标出两项义务的对价差异。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem noncompete_without_compensation_invalid :
    ¬ SecretTerms.Valid ⟨true, true, false⟩ := by
  intro h
  have := h rfl
  cases this

/-! ## 九、第 23 条：劳动合同终止

第二十三条：「劳动合同期满或者当事人约定的劳动合同终止条件出现，劳动合同即行终止。」 -/

/-- 第 23 条的两项终止触发事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure TerminationTrigger where
  expires : Bool
  agreedConditionOccurs : Bool
deriving DecidableEq, Repr

/-- 第 23 条的终止判据：期满或约定终止条件成就。 -/
@[legal_model]
def TerminatesByArt23 (t : TerminationTrigger) : Prop :=
  t.expires = true ∨ t.agreedConditionOccurs = true

/-- 反向刻画定理（第 23 条）：不发生终止当且仅当既未期满、约定条件亦未成就。 -/
theorem art23_no_trigger_iff (t : TerminationTrigger) :
    ¬ TerminatesByArt23 t ↔ t.expires = false ∧ t.agreedConditionOccurs = false := by
  rcases t with ⟨a, b⟩
  cases a <;> cases b <;> simp [TerminatesByArt23]

/-- 非空洞性定理（第 23 条）：存在既未期满、条件亦未成就的状态，此时不终止。 -/
theorem art23_no_termination_exists : ∃ t : TerminationTrigger, ¬ TerminatesByArt23 t :=
  ⟨⟨false, false⟩, by simp [TerminatesByArt23]⟩

/-- 终止事由的外部性定理（第 23 条）：终止由期限或约定条件自动发生，无须任何一方作出
    意思表示；这与第 24 至 27 条的解除（须有合意或单方解除行为）在结构上不同。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive EndingSource where
  | expiry
  | agreedCondition
  | mutualAgreement
  | employerUnilateral
  | workerUnilateral
deriving DecidableEq, Repr

/-- 各类终止/解除事由是否需要意思表示。 -/
@[legal_model]
def requiresDeclaration : EndingSource → Bool
  | .expiry => false
  | .agreedCondition => false
  | .mutualAgreement => true
  | .employerUnilateral => true
  | .workerUnilateral => true

/-- 结构差异定理（第 23 条 vs 第 24 至 27 条）：无须意思表示的只有期满与约定条件成就，
    即第 23 条的终止事由；解除一律须有合意或单方行为。 -/
theorem art23_termination_needs_no_declaration (s : EndingSource) :
    requiresDeclaration s = false ↔ s = .expiry ∨ s = .agreedCondition := by
  cases s <;> simp [requiresDeclaration]

/-! ## 十、第 24 条：协商一致解除

第二十四条：「经劳动合同当事人协商一致，劳动合同可以解除。」 -/

/-- 协商解除的三项事实：用人单位是否同意、劳动者是否同意、法定事由是否成就。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure DissolutionFacts where
  employerAgrees : Bool
  workerAgrees : Bool
  statutoryGroundConfirmed : Bool
deriving DecidableEq, Repr

/-- 第 24 条的解除判据：双方合意即足。 -/
@[legal_model]
def MayDissolveByAgreement (f : DissolutionFacts) : Prop :=
  f.employerAgrees = true ∧ f.workerAgrees = true

/-- 单方不足定理（第 24 条）：仅用人单位一方同意不构成协商一致，不能据本条解除。 -/
theorem art24_unilateral_insufficient :
    ∃ f : DissolutionFacts, ¬ MayDissolveByAgreement f ∧ f.employerAgrees = true :=
  ⟨⟨true, false, false⟩, by simp [MayDissolveByAgreement]⟩

/-- 事由无关定理（第 24 条）：法定事由是否成就对协商解除的合法性没有影响——
    与第 25、26 条以法定事由为要件的解除形成对照。 -/
theorem art24_ground_irrelevant (f : DissolutionFacts) (b : Bool) :
    MayDissolveByAgreement { f with statutoryGroundConfirmed := b } ↔ MayDissolveByAgreement f := by
  simp [MayDissolveByAgreement]

/-- 无事由协商解除存在定理（第 24 条）：存在无法定事由而依法解除的配置，
    故第 24 条不是第 25、26 条的补充，而是独立路径。 -/
theorem art24_lawful_without_ground :
    ∃ f : DissolutionFacts, MayDissolveByAgreement f ∧ f.statutoryGroundConfirmed = false :=
  ⟨⟨true, true, false⟩, ⟨rfl, rfl⟩, rfl⟩

/-! ## 十一、第 25 条：过失性解除的四项情形

第二十五条：「劳动者有下列情形之一的，用人单位可以解除劳动合同：（一）在试用期间被
证明不符合录用条件的；（二）严重违反劳动纪律或者用人单位规章制度的；（三）严重失职，
营私舞弊，对用人单位利益造成重大损害的；（四）被依法追究刑事责任的。」 -/

/-- 第 25 条的四项过失性解除事由。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive FaultGround where
  | probationUnfit
  | seriousBreach
  | seriousDereliction
  | criminalLiability
deriving DecidableEq, Repr

/-- 四项事由的清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def FaultGround.all : List FaultGround :=
  [.probationUnfit, .seriousBreach, .seriousDereliction, .criminalLiability]

/-- 项号（第 25 条第（一）至（四）项）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def FaultGround.item : FaultGround → Nat
  | .probationUnfit => 1
  | .seriousBreach => 2
  | .seriousDereliction => 3
  | .criminalLiability => 4

@[simp, legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem faultGround_mem_all (g : FaultGround) : g ∈ FaultGround.all := by
  cases g <;> decide

/-- 穷尽性定理（第 25 条）：用人单位可即时解除的事由只有四项，不存在第五项。
    适用边界：本定理只封闭第 25 条的列举；其他条文（如第 26、27 条）另设解除路径。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art25_four_items_exhaustive (g : FaultGround) : g ∈ FaultGround.all :=
  faultGround_mem_all g

/-- 清单完整性定理（第 25 条）：四项、无重复、项号恰为 1 至 4。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art25_four_items_count :
    FaultGround.all.length = 4 ∧ FaultGround.all.eraseDups.length = 4 ∧
      FaultGround.all.map FaultGround.item = [1, 2, 3, 4] := by
  decide

/-- 第 26 条的三项非过失性解除事由。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive NonFaultGround where
  | medicalIncapacity
  | incompetence
  | majorChange
deriving DecidableEq, Repr

/-- 三项事由的清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def NonFaultGround.all : List NonFaultGround :=
  [.medicalIncapacity, .incompetence, .majorChange]

@[simp, legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem nonFaultGround_mem_all (g : NonFaultGround) : g ∈ NonFaultGround.all := by
  cases g <;> decide

/-- 穷尽性定理（第 26 条）：须提前通知的解除事由只有三项。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art26_three_items_exhaustive (g : NonFaultGround) : g ∈ NonFaultGround.all :=
  nonFaultGround_mem_all g

/-- 清单完整性定理（第 26 条）：三项、无重复。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art26_three_items_count :
    NonFaultGround.all.length = 3 ∧ NonFaultGround.all.eraseDups.length = 3 := by
  decide

/-- 解除事由的并集：第 25 条（过失）与第 26 条（非过失）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DismissalGround where
  | fault (g : FaultGround)
  | nonFault (g : NonFaultGround)
deriving DecidableEq, Repr

/-- 通知义务参数：第 25 条无须提前通知，第 26 条须提前三十日书面通知劳动者本人。 -/
@[legal_model]
def noticeDaysRequired : DismissalGround → Nat
  | .fault _ => 0
  | .nonFault _ => 30

/-- 对照定理（第 25 条 vs 第 26 条）：须提前三十日通知的恰为第 26 条的三项，
    第 25 条的四项一律零日通知。 -/
theorem notice_zero_iff_art25 (d : DismissalGround) :
    noticeDaysRequired d = 0 ↔ ∃ g, d = .fault g := by
  cases d with
  | fault g =>
      constructor
      · intro _
        exact ⟨g, rfl⟩
      · intro _
        rfl
  | nonFault g =>
      constructor
      · intro h
        cases h
      · rintro ⟨g', h⟩
        cases h

/-- 取值穷尽定理（第 25、26 条）：通知期限只有零日与三十日两种，无中间档。 -/
theorem notice_days_two_values (d : DismissalGround) :
    noticeDaysRequired d = 0 ∨ noticeDaysRequired d = 30 := by
  cases d with
  | fault g => exact Or.inl rfl
  | nonFault g => exact Or.inr rfl

/-- 《劳动合同法》第 39 条的六项过失性解除事由（既有实现见 `Basic.SecondTermCase`
    的 `noArt39Or40Exclusion` 与 `EconomicLayoff.lean` 的相关假定）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive LclFaultGround where
  | probationUnfit
  | seriousBreachOfRules
  | seriousDereliction
  | concurrentEmployment
  | invalidByFraudOrThreat
  | criminalLiability
deriving DecidableEq, Repr

/-- 六项事由的清单。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def LclFaultGround.all : List LclFaultGround :=
  [.probationUnfit, .seriousBreachOfRules, .seriousDereliction,
   .concurrentEmployment, .invalidByFraudOrThreat, .criminalLiability]

/-- 后法事由到劳动法事由的对应关系；无对应者即后法新增。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def LclFaultGround.laborLawCorrespondent : LclFaultGround → Option FaultGround
  | .probationUnfit => some .probationUnfit
  | .seriousBreachOfRules => some .seriousBreach
  | .seriousDereliction => some .seriousDereliction
  | .concurrentEmployment => none
  | .invalidByFraudOrThreat => none
  | .criminalLiability => some .criminalLiability

/-- 项数差异定理（第 25 条 vs 后法第 39 条）：劳动法四项，后法六项。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art25_vs_lcl39_counts :
    FaultGround.all.length = 4 ∧ LclFaultGround.all.length = 6 := by
  decide

/-- 新增事项定位定理（第 25 条 vs 后法第 39 条）：后法多出的两项恰为「兼职」与
    「欺诈、胁迫致合同无效」，二者在劳动法第 25 条中无对应事由。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem lcl39_two_extra_grounds :
    LclFaultGround.all.filter (fun g => (LclFaultGround.laborLawCorrespondent g).isNone) =
      [.concurrentEmployment, .invalidByFraudOrThreat] := by
  decide

/-- 严格扩张定理（第 25 条 vs 后法第 39 条）：存在后法可即时解除而劳动法第 25 条无对应
    事由的情形，故后法在事由数量上严格扩张。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem lcl39_strictly_broader :
    ∃ g : LclFaultGround, LclFaultGround.laborLawCorrespondent g = none :=
  ⟨.concurrentEmployment, rfl⟩

/-- 违反规章制度的射程：是否违反劳动纪律、是否违反用人单位规章制度。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure BreachScope where
  violatesDiscipline : Bool
  violatesRules : Bool
deriving DecidableEq, Repr

/-- 第 25 条第（二）项的射程：违反劳动纪律或违反规章制度，二者择一。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def BreachScope.CoveredByArt25 (b : BreachScope) : Prop :=
  b.violatesDiscipline = true ∨ b.violatesRules = true

/-- 后法第 39 条第（二）项的射程：只写「严重违反用人单位的规章制度」。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def BreachScope.CoveredByLcl39 : BreachScope → Prop
  | b => b.violatesRules = true

/-- 反向差异定理（第 25 条第（二）项 vs 后法第 39 条第（二）项）：劳动法把「劳动纪律」
    单列为一条腿，后法只写「规章制度」；故仅违反劳动纪律而规章制度未作规定的情形，
    在劳动法文本下落入该项、在后法文本下不落入。后法在此处文本射程反而收窄。
    适用边界：实践中劳动纪律多以规章制度为载体，本定理只针对文本射程。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art25_breach_scope_wider :
    ∃ b : BreachScope, BreachScope.CoveredByArt25 b ∧ ¬ BreachScope.CoveredByLcl39 b :=
  ⟨⟨true, false⟩, Or.inl rfl, by simp [BreachScope.CoveredByLcl39]⟩

/-! ## 十二、第 26 条：非过失性解除与三十日书面通知

第二十六条：「有下列情形之一的，用人单位可以解除劳动合同，但是应当提前三十日以书面
形式通知劳动者本人：（一）劳动者患病或者非因工负伤，医疗期满后，不能从事原工作也不能
从事由用人单位另行安排的工作的；（二）劳动者不能胜任工作，经过培训或者调整工作岗位，
仍不能胜任工作的；（三）劳动合同订立时所依据的客观情况发生重大变化，致使原劳动合同
无法履行，经当事人协商不能就变更劳动合同达成协议的。」 -/

/-- 对劳动者的预告：提前日数与是否书面。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure NoticeToWorker where
  advanceDays : Nat
  written : Bool
deriving DecidableEq, Repr

/-- 第 26 条的通知要件：提前三十日且书面。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
abbrev NoticeToWorker.SatisfiesArt26 (n : NoticeToWorker) : Prop :=
  30 ≤ n.advanceDays ∧ n.written = true

/-- 边界定理（第 26 条）：二十九日不足，三十日足；「三十日」为下限而非约数。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art26_twenty_nine_days_insufficient : ¬ (NoticeToWorker.mk 29 true).SatisfiesArt26 := by
  decide

/-- 充分性定理（第 26 条）：提前三十日且书面通知即满足通知要件。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art26_thirty_days_written_sufficient : (NoticeToWorker.mk 30 true).SatisfiesArt26 := by
  decide

/-- 形式要件定理（第 26 条）：三十日通知但未采用书面形式的，不满足该条。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art26_oral_notice_insufficient : ¬ (NoticeToWorker.mk 30 false).SatisfiesArt26 := by
  decide

/-- 单调性定理（第 26 条）：超过三十日的书面通知同样满足要件，多通知不受处罚。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art26_longer_notice_sufficient (n : NoticeToWorker) (h : 30 ≤ n.advanceDays)
    (w : n.written = true) : n.SatisfiesArt26 := ⟨h, w⟩

/-- 通知期限与事由的耦合定理（第 25、26 条）：同一通知配置在不同事由下合法性不同——
    零日通知在过失性解除下合法，在非过失性解除下不合法。 -/
theorem notice_duty_depends_on_ground :
    ∃ (g₁ : FaultGround) (g₂ : NonFaultGround) (n : NoticeToWorker),
      n.advanceDays = 0 ∧ noticeDaysRequired (.fault g₁) = 0 ∧
        n.advanceDays < noticeDaysRequired (.nonFault g₂) :=
  ⟨.probationUnfit, .incompetence, ⟨0, false⟩, rfl, rfl, by decide⟩

/-! ## 十三、第 27 条：裁员程序与优先录用

第二十七条：「用人单位濒临破产进行法定整顿期间或者生产经营状况发生严重困难，确需
裁减人员的，应当提前三十日向工会或者全体职工说明情况，听取工会或者职工的意见，
经向劳动行政部门报告后，可以裁减人员。用人单位依据本条规定裁减人员，在六个月内录用
人员的，应当优先录用被裁减的人员。」 -/

/-- 第 27 条第 1 款的裁员事由：两类经济性事由，均属外部核定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure LayoffGround where
  bankruptcyReorganization : Bool
  seriousBusinessDifficulty : Bool
deriving DecidableEq, Repr

/-- 事由判据（第 27 条第 1 款）：濒临破产法定整顿期间，或生产经营状况发生严重困难。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def LayoffGround.Exists (g : LayoffGround) : Prop :=
  g.bankruptcyReorganization = true ∨ g.seriousBusinessDifficulty = true

/-- 事由穷尽定理（第 27 条第 1 款）：经济性裁员只有两类事由，两类都不成立时
    唯一的状态是「都不是」，不存在第三类事由可以补位。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art27_no_third_ground (g : LayoffGround) (h : ¬ LayoffGround.Exists g) :
    g = ⟨false, false⟩ := by
  rcases g with ⟨a, b⟩
  cases a <;> cases b <;> simp [LayoffGround.Exists] at h ⊢

/-- 裁员程序：提前日数、向工会说明、向全体职工说明、听取意见、向劳动行政部门报告。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure LayoffProcedure where
  advanceDays : Nat
  explainedToUnion : Bool
  explainedToAllEmployees : Bool
  opinionsHeard : Bool
  reportedToLaborAdmin : Bool
deriving DecidableEq, Repr

/-- 第 27 条第 1 款的程序要件：提前三十日、向工会或全体职工说明、听取意见、
    向劳动行政部门报告，四者齐备。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
abbrev LayoffProcedure.Procedural (p : LayoffProcedure) : Prop :=
  30 ≤ p.advanceDays ∧ (p.explainedToUnion = true ∨ p.explainedToAllEmployees = true) ∧
    p.opinionsHeard = true ∧ p.reportedToLaborAdmin = true

/-- 报告要件定理（第 27 条第 1 款）：其余三步齐备而未向劳动行政部门报告的，程序不合。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art27_missing_report_not_procedural :
    ¬ (LayoffProcedure.mk 30 true false true false).Procedural := by
  decide

/-- 听取意见要件定理（第 27 条第 1 款）：仅说明而不听取意见的，程序不合。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art27_missing_opinion_not_procedural :
    ¬ (LayoffProcedure.mk 30 true false false true).Procedural := by
  decide

/-- 说明对象要件定理（第 27 条第 1 款）：「向工会或者全体职工」是说明对象的穷尽列举，
    既不向工会、也不向全体职工说明的，程序不合。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art27_explanation_targets_exhaustive :
    ¬ (LayoffProcedure.mk 30 false false true true).Procedural := by
  decide

/-- 三十日边界定理（第 27 条第 1 款）：二十九日不足，三十日足。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art27_twenty_nine_days_insufficient :
    ¬ (LayoffProcedure.mk 29 true false true true).Procedural := by
  decide

/-- 四步齐备定理（第 27 条第 1 款）：提前三十日、向全体职工说明、听取意见、报告
    四步齐备时程序合规。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art27_full_compliance :
    (LayoffProcedure.mk 30 false true true true).Procedural := by
  decide

/-- 第 27 条第 2 款的优先录用义务：距裁减的月数与是否录用人员。 -/
@[legal_model]
def priorityRehireDuty (monthsSinceReduction : Nat) (isHiring : Bool) : Bool :=
  decide (monthsSinceReduction ≤ 6) && isHiring

/-- 边界定理（第 27 条第 2 款）：第六个月录用仍负优先录用义务，第七个月起不再负。 -/
theorem art27_rehire_boundary :
    priorityRehireDuty 6 true = true ∧ priorityRehireDuty 7 true = false := by
  decide

/-- 充要条件定理（第 27 条第 2 款）：优先录用义务成立当且仅当六个月内且确有录用。 -/
theorem art27_rehire_iff (m : Nat) :
    priorityRehireDuty m true = true ↔ m ≤ 6 := by
  simp [priorityRehireDuty]

/-- 无录用无义务定理（第 27 条第 2 款）：六个月内不录用人员的，优先录用义务不成立。 -/
theorem art27_no_hiring_no_duty (m : Nat) : priorityRehireDuty m false = false := by
  simp [priorityRehireDuty]

/-- 《劳动合同法》第 41 条第 1 款的人数门槛（与 `EconomicLayoff.Headcount.Meets` 同式：
    二十人以上，或不足二十人但占职工总数百分之十以上）。 -/
@[legal_model]
abbrev lclLayoffThresholdApplies (planned total : Nat) : Prop :=
  20 ≤ planned ∨ (planned < 20 ∧ total ≤ 10 * planned)

/-- 差异定理（第 27 条 vs 后法第 41 条）：后法设人数门槛，劳动法第 27 条文本只要求
    「确需裁减人员」，无人事门槛；故存在后法门槛不适用、而劳动法程序仍适用的裁减规模。
    适用边界：本定理只针对文本射程，不评价地方性规定或司法口径。 -/
theorem laborLaw_no_headcount_threshold :
    ∃ planned total : Nat, 0 < planned ∧ ¬ lclLayoffThresholdApplies planned total :=
  ⟨19, 1000, by decide, by decide⟩

/-- 优先留用的三类依据（后法第 41 条第 2 款：较长固定期限、无固定期限、
    家庭无其他就业人员且有需扶养的老人或未成年人）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive RetentionBasis where
  | longFixedTerm
  | openEnded
  | familySupport
deriving DecidableEq, Repr

/-- 劳动法第 27 条在裁减时不设优先留用义务。 -/
@[legal_model]
def laborLawRetentionProtects (_ : RetentionBasis) : Bool := false

/-- 后法第 41 条第 2 款设优先留用义务。 -/
@[legal_model]
def lclRetentionProtects (_ : RetentionBasis) : Bool := true

/-- 差异定理（第 27 条 vs 后法第 41 条第 2 款）：后法新设优先留用，劳动法只有优先录用；
    对每一类优先留用依据，两法结论相反。 -/
theorem retention_gap (b : RetentionBasis) :
    lclRetentionProtects b = true ∧ laborLawRetentionProtects b = false := by
  cases b <;> decide

/-! ## 十四、第 24 至 27 条的解除路径与通知义务横向对照 -/

/-- 劳动法第 24 至 27 条的四条解除路径。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DismissalRoute where
  | byAgreement
  | byFault
  | byNonFault
  | byLayoff
deriving DecidableEq, Repr

/-- 向劳动者本人预告的日数：第 26 条三十日，其余路径不设对劳动者的预告期
    （第 27 条的三十日是向工会或全体职工说明的期间，不是对劳动者的预告）。 -/
@[legal_model]
def noticeDaysToWorker : DismissalRoute → Nat
  | .byAgreement => 0
  | .byFault => 0
  | .byNonFault => 30
  | .byLayoff => 0

/-- 集体程序的提前日数：第 27 条三十日，其余路径无集体程序。 -/
@[legal_model]
def collectiveProcedureDays : DismissalRoute → Nat
  | .byAgreement => 0
  | .byFault => 0
  | .byNonFault => 0
  | .byLayoff => 30

/-- 路径穷尽定理（第 24 至 27 条）：用人单位一侧的解除只有协商、过失、非过失、裁员四条
    路径。适用边界：不含第 31、32 条的劳动者解除，也不含第 29 条的限制解除。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art24_27_four_routes_exhaustive (r : DismissalRoute) :
    r = .byAgreement ∨ r = .byFault ∨ r = .byNonFault ∨ r = .byLayoff := by
  cases r <;> simp

/-- 不叠加定理（第 26 条 vs 第 27 条）：两个三十日期限从不落在同一条路径上，
    即对劳动者的预告与对集体的说明程序不会同时构成同一路径的要件。 -/
theorem notice_thirty_days_never_double (r : DismissalRoute) :
    ¬ (noticeDaysToWorker r = 30 ∧ collectiveProcedureDays r = 30) := by
  cases r <;> decide

/-- 定位定理（第 26 条 vs 第 27 条）：三十日期限的归属唯一——非过失解除属对劳动者预告，
    裁员属对集体说明。 -/
theorem notice_thirty_days_located (r : DismissalRoute) :
    (noticeDaysToWorker r = 30 ∨ collectiveProcedureDays r = 30) ↔
      (r = .byNonFault ∨ r = .byLayoff) := by
  cases r <;> decide

/-- 通知对象差异定理（第 26 条 vs 第 27 条）：裁员程序齐备可以完全不向劳动者本人预告，
    故第 27 条的程序履行不能替代第 26 条的通知义务（两者适用路径互斥）。 -/
theorem collective_procedure_does_not_replace_worker_notice :
    (LayoffProcedure.mk 30 true false true true).Procedural ∧
      noticeDaysToWorker .byLayoff = 0 :=
  ⟨by decide, rfl⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨19, 0⟩, "1"⟩
  quotation := "劳动合同应当以书面形式订立，并具备以下条款："

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (Binding, CompliesArt16, CompliesArt17, CompliesArt19, IsEmploymentContract, MayDissolveByAgreement, RestSurvives, TerminatesByArt23, WholeInvalid, bindingForceAt, canConfirmInvalidity, chapterArticles, collectiveProcedureDays, groundedInArt22, laborLawRetentionProtects, lclLayoffThresholdApplies, lclMustConcludeOpenEnded, lclRetentionProtects, mustConcludeOpenEnded, noticeDaysRequired, noticeDaysToWorker, priorityRehireDuty, probationCapMonths, probationGroundUsable, requiresDeclaration)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 16 至 27 条核对劳动合同的订立形式、必备条款与效力"
      scopeNote := "第 19 条列举的必备条款与第 18 条无效情形分别核对，不相互替代"
      assumptions := ["合同订立形式与条款内容以书面文本为准"]
      externalFacts := ["合同是否以书面形式订立、条款内容与试用期长短"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawContractFormation
