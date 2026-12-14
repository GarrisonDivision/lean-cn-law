import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.WomenWorkersProtection

/-!
# CnLaw.Semantics.LaborLawWomenProtectionRemedies — 第 95 条与《女职工劳动保护特别规定》第 13、15 条

《劳动法》第 95 条对侵害女职工、未成年工权益只给了一条合并规定；《女职工劳动保护特别
规定》把它拆成罚则（第 13 条）与赔偿（第 15 条）两条，并把主管机关一分为二。

## 原文

**《劳动法》第 95 条**：「用人单位违反本法对女职工和未成年工的保护规定，侵害其合法权益
的，由**劳动行政部门**责令改正，处以**罚款**；对女职工或者未成年工造成损害的，应当承担
**赔偿责任**。」

**《女职工劳动保护特别规定》第 13 条**：「用人单位违反本规定第六条第二款、第七条、第九条
第一款规定的，由县级以上人民政府**人力资源社会保障行政部门**责令**限期改正**，按照受侵害
女职工每人一千元以上五千元以下的标准计算，处以罚款。

用人单位违反本规定附录第一条、第二条规定的，由县级以上人民政府**安全生产监督管理部门**
责令限期改正，按照受侵害女职工每人一千元以上五千元以下的标准计算，处以罚款。用人单位
违反本规定附录第三条、第四条规定的，由县级以上人民政府安全生产监督管理部门责令**限期
治理**，处五万元以上三十万元以下的罚款；**情节严重的，责令停止有关作业，或者提请有关
人民政府按照国务院规定的权限责令关闭**。」

**第 15 条**：「用人单位违反本规定，侵害女职工合法权益，造成女职工损害的，依法给予
赔偿；用人单位及其直接负责的主管人员和其他直接责任人员构成犯罪的，依法追究刑事责任。」

## 四项结构差异

| 差异 | 劳动法第 95 条 | 特别规定第 13、15 条 |
|---|---|---|
| 要素编排 | 责令改正、罚款、赔偿**合于一条** | 罚则入第 13 条、赔偿入第 15 条，**分置两条** |
| 主管机关 | 劳动行政部门，**一个** | 人力资源社会保障行政部门／安全生产监督管理部门，**按违法行为分属两个** |
| 罚款金额 | **未规定金额** | 按人计算 1000 至 5000 元／人；定额 5 万至 30 万元两档 |
| 责令内容与阶梯 | 「责令改正」 | 「责令限期改正」「责令限期治理」，且第三档**情节严重的可责令停止作业或提请关闭** |

建模边界：**本模块不重算罚则金额**——特别规定第 13 条的按人计算与定额区间，上游
`CnLaw/Semantics/Social/LaborContract/WomenWorkerPenalty.lean` 已有完整建模（`per_person_band`、
`fixed_band`、`sum_bounds`、`amount_iff` 等），本模块只做跨法的**结构对照**，不重复其算术。
不核定「情节严重」「造成损害」的事实认定；第 13 条三档针对**不同违法行为**（第六条第二款／
第七条／第九条第一款；附录第一、二条；附录第三、四条），故本模块不把不同档的金额放在
同一尺度上比较。
-/

namespace CnLaw.Semantics.LaborLawWomenProtectionRemedies

/-! ## 一、第 95 条的三项措施合于一条 -/

/-- 第 95 条给出的三项措施，顺序照录原文。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art95Measure where
  /-- 责令改正。 -/
  | orderCorrection
  /-- 处以罚款。 -/
  | fine
  /-- 承担赔偿责任。 -/
  | compensation
  deriving DecidableEq, Repr

/-- 第 95 条的措施清单：三项同在一条之内。 -/
@[legal_model]
def art95Measures : List Art95Measure := [.orderCorrection, .fine, .compensation]

/-- 第 95 条恰含三项措施，不多不少。 -/
theorem art95_has_three_measures : art95Measures.length = 3 := by decide

/-- 三项措施互不相同。 -/
theorem art95_measures_nodup : art95Measures.Nodup := by decide

/-- 三项措施穷尽：第 95 条没有第四项措施。 -/
theorem art95_measures_exhaustive (m : Art95Measure) : m ∈ art95Measures := by
  cases m <;> decide

/-! ## 二、特别规定把三要素拆到两条 -/

/-- 特别规定第 13 条承载的措施：责令限期改正与罚款。 -/
@[legal_model]
def art13Measures : List Art95Measure := [.orderCorrection, .fine]

/-- 特别规定第 15 条承载的措施：赔偿（另有刑事责任，不属本模块的措施类型）。 -/
@[legal_model]
def art15Measures : List Art95Measure := [.compensation]

/-- **分置**：后法把同一组三要素拆到两条，前法装在一条。第 13 条二项、第 15 条一项，
    合起来仍是三项。 -/
theorem measures_split_across_two_articles :
    art13Measures.length = 2 ∧ art15Measures.length = 1 ∧
      (art13Measures ++ art15Measures).eraseDups.length = 3 := by
  decide

/-- 分置不改变覆盖面：两法覆盖的措施集合相同，差别只在编排位置。 -/
theorem coverage_preserved :
    (art13Measures ++ art15Measures).eraseDups.length = art95Measures.length := by
  decide

/-- 赔偿责任的载体后移：前法在第 95 条内，后法在第 15 条。 -/
theorem compensation_moved_to_art15 :
    Art95Measure.compensation ∈ art95Measures ∧
      Art95Measure.compensation ∉ art13Measures ∧
      Art95Measure.compensation ∈ art15Measures := by
  decide

/-! ## 三、主管机关：从一到二 -/

/-- 主管机关。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Authority where
  /-- 劳动行政部门（劳动法第 95 条的表述）。 -/
  | laborAdmin
  /-- 人力资源社会保障行政部门（特别规定第 13 条第 1 款）。 -/
  | humanResourcesSecurity
  /-- 安全生产监督管理部门（特别规定第 13 条第 2 款）。 -/
  | workSafety
  deriving DecidableEq, Repr

/-- 第 95 条只列一个主管机关。 -/
@[legal_model]
def art95Authorities : List Authority := [.laborAdmin]

/-- 特别规定第 13 条按违法行为分属两个主管机关。 -/
@[legal_model]
def art13Authorities : List Authority := [.humanResourcesSecurity, .workSafety]

/-- **机关分化**：前法一个，后法两个。 -/
theorem authority_splits_in_two :
    art95Authorities.length = 1 ∧ art13Authorities.length = 2 := by
  decide

/-- 两个机关互不相同，不是同一机关的两个称谓。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem authorities_are_distinct :
    Authority.humanResourcesSecurity ≠ Authority.workSafety := by
  decide

/-- 分属的依据是违法行为的类别：第一、二款（第六条第二款、第七条、第九条第一款）与
    附录第一、二条归人社部门；附录第三、四条归安全生产监督管理部门。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ViolationClass where
  /-- 第六条第二款、第七条、第九条第一款。 -/
  | protectiveDuty
  /-- 附录第一条、第二条。 -/
  | prohibitedWorkRange
  /-- 附录第三条、第四条。 -/
  | specialWorkRange
  deriving DecidableEq, Repr

/-- 各违法类别的主管机关。 -/
@[legal_model]
def competentAuthority : ViolationClass → Authority
  | .protectiveDuty => .humanResourcesSecurity
  | .prohibitedWorkRange => .workSafety
  | .specialWorkRange => .workSafety

/-- 两个机关都有管辖的违法行为，故「劳动行政部门」这一单一表述在后法下必须拆开。 -/
theorem both_authorities_have_jurisdiction :
    (∃ c : ViolationClass, competentAuthority c = .humanResourcesSecurity) ∧
      (∃ c : ViolationClass, competentAuthority c = .workSafety) :=
  ⟨⟨.protectiveDuty, rfl⟩, ⟨.prohibitedWorkRange, rfl⟩⟩

/-! ## 四、罚款金额：从未规定到两档 -/

/-- 第 95 条是否规定了罚款金额。原文只写「处以罚款」，无金额。 -/
@[legal_model]
def art95SpecifiesFineAmount : Bool := false

/-- 特别规定第 13 条是否规定了罚款金额。 -/
@[legal_model]
def art13SpecifiesFineAmount : Bool := true

/-- **金额从无到有**：前法授权罚款但不给额度，后法给出两档。 -/
theorem fine_amount_added_by_regulation :
    art95SpecifiesFineAmount = false ∧ art13SpecifiesFineAmount = true := by
  decide

/-- 罚款的两种计算基准。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive FineBasis where
  /-- 按受侵害人数计算（第 13 条第 1 款、第 2 款前半）。 -/
  | perPerson
  /-- 定额区间（第 13 条第 2 款后半）。 -/
  | lumpSum
  deriving DecidableEq, Repr

/-- 第 13 条三档各自的基准。 -/
@[legal_model]
def art13FineBasis : ViolationClass → FineBasis
  | .protectiveDuty => .perPerson
  | .prohibitedWorkRange => .perPerson
  | .specialWorkRange => .lumpSum

/-- 两种基准都存在：第 13 条不是单一计算方式。 -/
theorem both_fine_bases_used :
    (∃ c : ViolationClass, art13FineBasis c = .perPerson) ∧
      (∃ c : ViolationClass, art13FineBasis c = .lumpSum) :=
  ⟨⟨.protectiveDuty, rfl⟩, ⟨.specialWorkRange, rfl⟩⟩

/-- 按人计算的档位：每人在 1000 元以上 5000 元以下，照录原文。以元为单位。 -/
@[legal_model]
def perPersonLowerYuan : Nat := 1000

@[legal_model]
def perPersonUpperYuan : Nat := 5000

/-- 按人档的区间非退化。 -/
theorem per_person_band_nondegenerate : perPersonLowerYuan < perPersonUpperYuan := by
  decide

/-- 定额档位：5 万元以上 30 万元以下，照录原文。以元为单位。 -/
@[legal_model]
def lumpSumLowerYuan : Nat := 50000

@[legal_model]
def lumpSumUpperYuan : Nat := 300000

/-- 定额档的区间非退化。 -/
theorem lump_sum_band_nondegenerate : lumpSumLowerYuan < lumpSumUpperYuan := by
  decide

/-- 按人档的总额随人数线性增长：n 人时的下限为 n × 1000。以交叉相乘形式固定。 -/
@[legal_model]
def perPersonLowerTotal (workers : Nat) : Nat := perPersonLowerYuan * workers

@[legal_model]
def perPersonUpperTotal (workers : Nat) : Nat := perPersonUpperYuan * workers

/-- 无人受害时不产生按人计算的罚款。 -/
theorem no_victim_no_per_person_fine :
    perPersonLowerTotal 0 = 0 ∧ perPersonUpperTotal 0 = 0 := by
  unfold perPersonLowerTotal perPersonUpperTotal
  decide

/-- 按人档总额对人数严格递增（人数增加 1，下限至少增加 1000 元）。 -/
theorem per_person_total_strictly_increases (workers : Nat) :
    perPersonLowerTotal workers < perPersonLowerTotal (workers + 1) := by
  unfold perPersonLowerTotal perPersonLowerYuan
  rw [Nat.mul_succ]
  exact Nat.lt_add_of_pos_right (by decide)

/-- **不跨档比较**：按人档与定额档针对不同违法行为（`art13FineBasis` 由 `ViolationClass`
    决定），同一违法行为只落入一个档，故两档金额不在同一尺度上可比。这条定理固定的是
    「基准由违法类别决定」这一函数性，不是金额大小关系。 -/
theorem basis_is_function_of_violation (c₁ c₂ : ViolationClass)
    (h : art13FineBasis c₁ = art13FineBasis c₂) :
    c₁ = .specialWorkRange ↔ c₂ = .specialWorkRange := by
  cases c₁ <;> cases c₂ <;> simp [art13FineBasis] at h ⊢

/-! ## 五、责令内容与加严阶梯 -/

/-- 责令的类型。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive OrderKind where
  /-- 责令改正（无期限修饰）。 -/
  | correct
  /-- 责令限期改正。 -/
  | correctWithinDeadline
  /-- 责令限期治理。 -/
  | treatWithinDeadline
  deriving DecidableEq, Repr

/-- 第 95 条的责令内容：原文只写「责令改正」。 -/
@[legal_model]
def art95Order : OrderKind := .correct

/-- 第 13 条第 1、2 款的责令内容：写明「限期」。 -/
@[legal_model]
def art13Order : OrderKind := .correctWithinDeadline

/-- 第 13 条第 2 款后半的责令内容：写明「限期治理」。 -/
@[legal_model]
def art13ThirdOrder : OrderKind := .treatWithinDeadline

/-- **期限被写入**：前法不带期限修饰，后法三处都写了期限或治理要求。 -/
theorem deadline_written_into_later_law :
    art95Order ≠ art13Order ∧ art13Order ≠ art13ThirdOrder ∧
      art95Order ≠ art13ThirdOrder := by
  decide

/-- 处罚的加严阶梯，照录第 13 条第 2 款后半原文的顺序。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Escalation where
  /-- 罚款。 -/
  | fine
  /-- 情节严重的，责令停止有关作业。 -/
  | stopOperation
  /-- 情节严重的，提请有关人民政府按照国务院规定的权限责令关闭。 -/
  | requestClosure
  deriving DecidableEq, Repr

/-- 阶梯三层。 -/
@[legal_model]
def art13Escalation : List Escalation := [.fine, .stopOperation, .requestClosure]

/-- 阶梯恰三层且互不相同。 -/
theorem escalation_three_tiers :
    art13Escalation.length = 3 ∧ art13Escalation.Nodup := by
  decide

/-- 后两档以「情节严重」为共同前提：原文用分号把「处五万元以上三十万元以下的罚款」与
    「情节严重的，责令停止有关作业……」分开，故后两档不是并行于罚款，而是罚款之上的
    加重。 -/
@[legal_model]
def escalationRequiresAggravation : Escalation → Bool
  | .fine => false
  | .stopOperation => true
  | .requestClosure => true

/-- 加重的两档需要「情节严重」，罚款不需要。 -/
theorem aggravation_gates_the_last_two_tiers :
    escalationRequiresAggravation .fine = false ∧
      escalationRequiresAggravation .stopOperation = true ∧
      escalationRequiresAggravation .requestClosure = true := by
  decide

/-- 阶梯单向：加重档不得反向作为减轻档使用（后两档的前提各自独立于罚款档）。 -/
theorem escalation_monotone_in_severity (e : Escalation) :
    escalationRequiresAggravation e = true → e ≠ .fine := by
  cases e <;> simp [escalationRequiresAggravation]

/-! ## 六、与上游罚则模块的分工

特别规定第 13 条的金额算术（按人计算与定额区间的求和、边界、计数校验）已由
`CnLaw/Semantics/Social/LaborContract/WomenWorkerPenalty.lean` 完整建模。本模块只做
跨法结构对照，不重算金额，故不定义任何与金额求和有关的判定。 -/

/-- 本模块的职责边界标记：只做结构对照，金额算术在 `WomenWorkerPenalty`。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def scopeIsStructuralOnly : Bool := true

/-- 结构对照的四项差异全部成立：编排、机关、金额、阶梯。 -/
theorem four_structural_differences :
    (art13Measures ++ art15Measures).eraseDups.length = art95Measures.length ∧
      art95Authorities.length = 1 ∧ art13Authorities.length = 2 ∧
      art95SpecifiesFineAmount = false ∧ art13SpecifiesFineAmount = true ∧
      art95Order ≠ art13Order := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨95, 0⟩, "1"⟩
  quotation := "用人单位违反本法对女职工和未成年工的保护规定，侵害其合法权益的，由劳动行政部门责令改正，处以罚款；对女职工或者未成年工造成损害的，应当承担赔偿责任。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art13Authorities, art13Escalation, art13FineBasis, art13Measures, art13Order, art13SpecifiesFineAmount, art13ThirdOrder, art15Measures, art95Authorities, art95Measures, art95Order, art95SpecifiesFineAmount, competentAuthority, escalationRequiresAggravation, lumpSumLowerYuan, lumpSumUpperYuan, perPersonLowerTotal, perPersonLowerYuan, perPersonUpperTotal, perPersonUpperYuan)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第 95 条与《女职工劳动保护特别规定》第 13、15 条的衔接"
      scopeNote := "第 95 条的罚款未定数额，具体幅度由后法规补足"
      assumptions := ["责令改正与罚款并行，赔偿责任独立于行政处罚"]
      externalFacts := ["侵害事实、损害后果、责任主体与人数"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawWomenProtectionRemedies
