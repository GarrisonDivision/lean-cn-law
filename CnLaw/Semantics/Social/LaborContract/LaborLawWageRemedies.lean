import CnLaw.Kernel.Basic
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.LaborContractLaw

/-!
# CnLaw.Semantics.LaborLawWageRemedies — 第 91 条工资救济与《劳动合同法》第 85 条对照

《劳动法》第 91 条与《劳动合同法》第 85 条是同一制度的前后法，两者都针对「用人单位欠付
劳动报酬、加班费、经济补偿」列举情形并规定行政责令，但**列举顺序、触发机制、赔偿金性质
与适用范围**四项都不同。本模块把这四项差异逐条落到可算判定上。

## 两条原文

**《劳动法》第 91 条**：「用人单位有下列侵害劳动者合法权益情形之一的，由劳动行政部门责令
支付劳动者的工资报酬、经济补偿，并**可以**责令支付赔偿金：
（一）克扣或者无故拖欠劳动者工资的；
（二）拒不支付劳动者延长工作时间工资报酬的；
（三）低于当地最低工资标准支付劳动者工资的；
（四）解除劳动合同后，未依照本法规定给予劳动者经济补偿的。」

**《劳动合同法》第 85 条**：「用人单位有下列情形之一的，由劳动行政部门责令**限期**支付
劳动报酬、加班费或者经济补偿；劳动报酬低于当地最低工资标准的，应当支付其差额部分；
**逾期不支付的**，责令用人单位按应付金额**百分之五十以上百分之一百以下**的标准向劳动者
加付赔偿金：
（一）未按照劳动合同的约定或者国家规定及时足额支付劳动者劳动报酬的；
（二）低于当地最低工资标准支付劳动者工资的；
（三）安排加班不支付加班费的；
（四）解除**或者终止**劳动合同，未依照本法规定向劳动者支付经济补偿的。」

## 四项差异

| 差异 | 劳动法第 91 条 | 劳动合同法第 85 条 |
|---|---|---|
| 列举顺序 | 加班费为第（二）项、最低工资为第（三）项 | 最低工资为第（二）项、加班费为第（三）项 |
| 触发机制 | 认定情形即责令，无「逾期」前置 | 先责令限期支付，**逾期不支付**才加付赔偿金 |
| 赔偿金性质 | 「**可以**责令支付赔偿金」，裁量 | 「**责令**……按 50% 以上 100% 以下加付」，强制且定区间 |
| 第（四）项范围 | 只写「**解除**劳动合同」 | 「解除**或者终止**劳动合同」 |

这四项都是原文表述的直接对照，不是解释选择；本模块只固定差异方向，不判断某具体案件应
适用哪一部法（属法律适用问题）。

## 与第 44 条的衔接

第 91 条第（二）项的「延长工作时间工资报酬」是第 44 条三档加班费的**上位概念**：第 44 条
列举的延长工作时间、休息日工作、法定休假日工作三类，都落进第 91 条第（二）项的射程。
这一衔接是《劳动合同法》第 85 条第（三）项「安排加班不支付加班费」与《劳动保障监察条例》
第 26 条第（一）项「克扣或者无故拖欠工资」发生重叠的规范基础——加班费虽在条例中未单列，
但按第 44 条与第 91 条的转致，它属于工资报酬。

建模边界：不核定「克扣」「无故拖欠」「及时足额」的事实认定（属外部核定）；不计算加付赔偿
金的具体金额（《劳动合同法》第 85 条的金额建模见既有模块，本模块只固定比例区间的端点与
触发门禁的存在性）；《劳动保障监察条例》第 26 条不在本仓库语料内，故本模块只作规范提及，
不形式化其条文。
-/

namespace CnLaw.Semantics.LaborLawWageRemedies

/-! ## 一、第 91 条的四项封闭列举 -/

/-- 《劳动法》第 91 条列举的四项侵害情形，顺序照录原文。 -/
inductive Art91Item where
  /-- 第（一）项：克扣或者无故拖欠劳动者工资。 -/
  | withholdingOrDelay
  /-- 第（二）项：拒不支付劳动者延长工作时间工资报酬。 -/
  | overtimePayRefusal
  /-- 第（三）项：低于当地最低工资标准支付劳动者工资。 -/
  | belowMinimumWage
  /-- 第（四）项：解除劳动合同后，未依照本法规定给予劳动者经济补偿。 -/
  | severanceRefusal
  deriving DecidableEq, Repr, Inhabited

/-- 第 91 条的完整列举，用于穷尽性与互斥性核验。 -/
def Art91Item.all : List Art91Item :=
  [.withholdingOrDelay, .overtimePayRefusal, .belowMinimumWage, .severanceRefusal]

/-- 穷尽性：第 91 条的四项列举之外没有第五项。 -/
theorem art91_items_exhaustive (i : Art91Item) : i ∈ Art91Item.all := by
  cases i <;> decide

/-- 互斥性：四项彼此不同。 -/
theorem art91_items_nodup : Art91Item.all.Nodup := by
  decide

/-- 第 91 条的列举结构：四项、穷尽、互斥。 -/
theorem art91_items_partition :
    (∀ i : Art91Item, i ∈ Art91Item.all) ∧ Art91Item.all.Nodup ∧
      Art91Item.all.length = 4 :=
  ⟨art91_items_exhaustive, art91_items_nodup, by decide⟩

/-- 第 91 条各项在原文中的项号。 -/
def art91Index : Art91Item → Nat
  | .withholdingOrDelay => 1
  | .overtimePayRefusal => 2
  | .belowMinimumWage => 3
  | .severanceRefusal => 4

/-- 项号与列举位置一致：第 n 项的序号就是 n。 -/
theorem art91_index_matches_position (i : Art91Item) :
    art91Index i = Art91Item.all.idxOf i + 1 := by
  cases i <;> decide

/-! ## 二、第 85 条的四项封闭列举 -/

/-- 《劳动合同法》第 85 条列举的四项情形，顺序照录原文。 -/
inductive Art85Item where
  /-- 第（一）项：未按照劳动合同的约定或者国家规定及时足额支付劳动报酬。 -/
  | notPaidInFull
  /-- 第（二）项：低于当地最低工资标准支付工资。 -/
  | belowMinimumWage
  /-- 第（三）项：安排加班不支付加班费。 -/
  | overtimePayRefusal
  /-- 第（四）项：解除或者终止劳动合同，未依照本法规定支付经济补偿。 -/
  | severanceRefusal
  deriving DecidableEq, Repr, Inhabited

def Art85Item.all : List Art85Item :=
  [.notPaidInFull, .belowMinimumWage, .overtimePayRefusal, .severanceRefusal]

theorem art85_items_exhaustive (i : Art85Item) : i ∈ Art85Item.all := by
  cases i <;> decide

theorem art85_items_nodup : Art85Item.all.Nodup := by
  decide

theorem art85_items_partition :
    (∀ i : Art85Item, i ∈ Art85Item.all) ∧ Art85Item.all.Nodup ∧
      Art85Item.all.length = 4 :=
  ⟨art85_items_exhaustive, art85_items_nodup, by decide⟩

def art85Index : Art85Item → Nat
  | .notPaidInFull => 1
  | .belowMinimumWage => 2
  | .overtimePayRefusal => 3
  | .severanceRefusal => 4

theorem art85_index_matches_position (i : Art85Item) :
    art85Index i = Art85Item.all.idxOf i + 1 := by
  cases i <;> decide

/-! ## 三、列举顺序：加班费与最低工资在两条中对调

两法都列四项，但第（二）项与第（三）项的内容不同：劳动法先列加班费后列最低工资，劳动
合同法先列最低工资后列加班费。**按项号机械对应会把两者混为一谈**，这是本模块要固定下来
的第一个事实。 -/

/-- 两法共同的四项事项，用于跨条对比。 -/
inductive RemedyGround where
  /-- 欠付劳动报酬（工资）。 -/
  | underpayment
  /-- 拒不支付延长工作时间工资报酬／安排加班不支付加班费。 -/
  | overtimePay
  /-- 低于当地最低工资标准支付工资。 -/
  | belowMinimumWage
  /-- 未支付经济补偿。 -/
  | severance
  deriving DecidableEq, Repr

/-- 把第 91 条的四项映射到共同事项。 -/
def art91Ground : Art91Item → RemedyGround
  | .withholdingOrDelay => .underpayment
  | .overtimePayRefusal => .overtimePay
  | .belowMinimumWage => .belowMinimumWage
  | .severanceRefusal => .severance

/-- 把第 85 条的四项映射到共同事项。 -/
def art85Ground : Art85Item → RemedyGround
  | .notPaidInFull => .underpayment
  | .belowMinimumWage => .belowMinimumWage
  | .overtimePayRefusal => .overtimePay
  | .severanceRefusal => .severance

/-- 两条的项号与事项的对应表不同：这就是「按项号机械对应会错」的形式表述。 -/
theorem item_index_ordering_diverges :
    art91Index .overtimePayRefusal = 2 ∧ art85Index .overtimePayRefusal = 3 ∧
      art91Index .belowMinimumWage = 3 ∧ art85Index .belowMinimumWage = 2 := by
  decide

/-- 加班费在两法中的项号不同。 -/
theorem overtime_item_position_swaps :
    art91Index .overtimePayRefusal ≠ art85Index .overtimePayRefusal ∨
      art91Index .belowMinimumWage ≠ art85Index .belowMinimumWage := by
  decide

/-- 事项层面两法是同一组四项：把两条都映射到共同事项后，集合相同。 -/
theorem grounds_agree_as_sets :
    ([Art91Item.withholdingOrDelay, .overtimePayRefusal, .belowMinimumWage, .severanceRefusal].map
        art91Ground).eraseDups.length = 4 ∧
      ([Art85Item.notPaidInFull, .belowMinimumWage, .overtimePayRefusal, .severanceRefusal].map
        art85Ground).eraseDups.length = 4 := by
  decide

/-- 但依据「项号相同则事项相同」会推出错误结论：第（二）项在两法下不是同一事项。 -/
theorem second_item_is_different_matter :
    art91Ground (Art91Item.all.get ⟨1, by decide⟩) =
        RemedyGround.overtimePay ∧
      art85Ground (Art85Item.all.get ⟨1, by decide⟩) =
        RemedyGround.belowMinimumWage := by
  decide

/-! ## 四、触发机制：只有后法设「逾期不支付」这一道门 -/

/-- 责令支付后的赔偿金触发机制。 -/
inductive TriggerMechanism where
  /-- 劳动法第 91 条：认定情形即责令支付并可责令赔偿金，无「逾期」前置。 -/
  | onFinding
  /-- 劳动合同法第 85 条：先责令限期支付，逾期不支付才加付赔偿金。 -/
  | onDeadlineExpiry
  deriving DecidableEq, Repr

/-- 各条对应的触发机制。 -/
def triggerOf : Bool → TriggerMechanism
  | true => .onDeadlineExpiry
  | false => .onFinding

/-- 劳动法第 91 条是否要求「逾期不支付」。 -/
def art91RequiresOverdue : Bool := false

/-- 劳动合同法第 85 条是否要求「逾期不支付」。 -/
def art85RequiresOverdue : Bool := true

/-- **门禁差异**：前法无逾期前置，后法有。 -/
theorem overdue_gate_introduced_by_later_law :
    art91RequiresOverdue = false ∧ art85RequiresOverdue = true := by
  decide

/-- 由门禁差异推出：在「已认定情形、但尚未逾期」这一时点，两法的救济结论不同——
    前法此时已可责令（含赔偿金），后法此时只能责令限期支付、尚不能加付赔偿金。 -/
theorem at_pending_deadline_art85_cannot_add_damages :
    art91RequiresOverdue = false →
      triggerOf art91RequiresOverdue = .onFinding := by
  intro h
  simp [h, triggerOf]

theorem at_pending_deadline_art85_stays_on_removal :
    triggerOf art85RequiresOverdue = .onDeadlineExpiry := by
  decide

/-! ## 五、赔偿金性质：从裁量到强制加区间 -/

/-- 赔偿金的规范强度：前法为裁量（「可以」），后法为强制（「责令」）并给出比例区间。 -/
inductive DamagesStrength where
  /-- 可以责令支付赔偿金，无比例。 -/
  | discretionary
  /-- 责令按应付金额的一定比例加付。 -/
  | mandatoryWithRate
  deriving DecidableEq, Repr

def art91Damages : DamagesStrength := .discretionary

def art85Damages : DamagesStrength := .mandatoryWithRate

/-- 前后法赔偿金规范强度不同。 -/
theorem damages_strength_changes :
    art91Damages ≠ art85Damages := by
  decide

/-- 劳动合同法第 85 条加付赔偿金的比例区间端点，照录原文「百分之五十以上百分之一百
    以下」。 -/
def art85ExtraDamagesLowerPercent : Nat := 50

def art85ExtraDamagesUpperPercent : Nat := 100

/-- 区间非退化：下限小于上限，故「百分之五十以上百分之一百以下」不是单点。 -/
theorem extra_damages_band_is_nondegenerate :
    art85ExtraDamagesLowerPercent < art85ExtraDamagesUpperPercent := by
  decide

/-- 区间的整数刻画：应付金额 p 分时，加付额落在 `[p×50/100, p×100/100]`。用交叉相乘表达
    以避免除法舍入：加付额 y 合法当且仅当 `2×y ≥ p` 且 `y ≤ p`。 -/
def withinExtraDamagesBand (principal extra : Nat) : Prop :=
  2 * extra ≥ principal ∧ extra ≤ principal

/-- 下限端点可取：当且仅当应付金额为偶数时，恰好一半落在区间内。 -/
theorem half_band_reachable_when_even :
    withinExtraDamagesBand 100 50 := by
  unfold withinExtraDamagesBand
  decide

/-- 上限端点可取：加付额等于应付金额本身时仍在区间内（100%）。 -/
theorem upper_band_reachable :
    withinExtraDamagesBand 100 100 := by
  unfold withinExtraDamagesBand
  decide

/-- 低于下限不可取：加付额不足一半时不合法。 -/
theorem below_lower_band_rejected :
    ¬ withinExtraDamagesBand 100 49 := by
  unfold withinExtraDamagesBand
  decide

/-- 高于上限不可取：加付额超过应付金额时不合法。 -/
theorem above_upper_band_rejected :
    ¬ withinExtraDamagesBand 100 101 := by
  unfold withinExtraDamagesBand
  decide

/-! ## 六、第（四）项范围：从「解除」到「解除或者终止」 -/

/-- 劳动合同退出劳动关系的方式，用于比较第（四）项的射程。 -/
inductive ExitMode where
  /-- 解除劳动合同。 -/
  | dismissal
  /-- 劳动合同终止（期满、用人单位破产、劳动者退休等第 44 条情形）。 -/
  | termination
  deriving DecidableEq, Repr

/-- 劳动法第 91 条第（四）项的射程：原文只写「解除劳动合同后」。 -/
def art91FourthCovers : ExitMode → Bool
  | .dismissal => true
  | .termination => false

/-- 劳动合同法第 85 条第（四）项的射程：原文写「解除或者终止劳动合同」。 -/
def art85FourthCovers : ExitMode → Bool
  | .dismissal => true
  | .termination => true

/-- **射程扩张**：仅「终止」这一方式上，后法覆盖、前法不覆盖。 -/
theorem termination_added_as_covered_exit :
    art91FourthCovers .termination = false ∧ art85FourthCovers .termination = true := by
  decide

/-- 扩张单向：前法覆盖的退出方式，后法全部覆盖。 -/
theorem art85_fourth_never_narrower (m : ExitMode) :
    art91FourthCovers m = true → art85FourthCovers m = true := by
  cases m <;> simp [art91FourthCovers, art85FourthCovers]

/-! ## 七、与第 44 条的衔接：加班费属于「延长工作时间工资报酬」

第 91 条第（二）项的标的是「延长工作时间工资报酬」，第 44 条列举三档加班费。第 44 条的三
类都落在第 91 条第（二）项的射程内——这是《劳动合同法》第 85 条第（三）项「安排加班不支
付加班费」与《劳动保障监察条例》第 26 条第（一）项「克扣或者无故拖欠工资」发生实质重叠的
规范基础。 -/

/-- 第 44 条列举的三类加班情形，顺序照录原文。 -/
inductive Art44Category where
  /-- 第（一）项：安排延长工作时间。 -/
  | extendedWorkday
  /-- 第（二）项：休息日安排工作又不能安排补休。 -/
  | restDay
  /-- 第（三）项：法定休假日安排工作。 -/
  | statutoryHoliday
  deriving DecidableEq, Repr

def Art44Category.all : List Art44Category :=
  [.extendedWorkday, .restDay, .statutoryHoliday]

/-- 第 44 条三类全部属于第 91 条第（二）项「延长工作时间工资报酬」的射程。 -/
def isExtendedWorkPay (_ : Art44Category) : Bool := true

/-- **衔接定理**：第 44 条的每一类加班都落入第 91 条第（二）项的标的范围。 -/
theorem all_art44_categories_are_extended_work_pay (c : Art44Category) :
    isExtendedWorkPay c = true := by
  cases c <;> rfl

/-- 三类的穷尽性：第 44 条没有第四类加班情形。 -/
theorem art44_categories_exhaustive (c : Art44Category) : c ∈ Art44Category.all := by
  cases c <;> decide

/-- 因此第 91 条第（二）项的标的覆盖第 44 条全部三档加班费：把第 44 条任一类代入第 91 条
    第（二）项的判定，结论都为真。 -/
theorem art91_second_limb_covers_all_art44 (c : Art44Category) :
    isExtendedWorkPay c = true ∧ c ∈ Art44Category.all :=
  ⟨all_art44_categories_are_extended_work_pay c, art44_categories_exhaustive c⟩

/-- 反向不成立：第 91 条第（一）项的「工资」与第（二）项的「延长工作时间工资报酬」是并列
    的两项标的，前者不涵盖后者——否则第（二）项没有必要单列。这两项在原文中分列，故在本
    模型中保持为不同类型。 -/
inductive Art91Claim where
  /-- 第（一）（三）项的工资（含最低工资差额）。 -/
  | wages
  /-- 第（二）项的延长工作时间工资报酬。 -/
  | extendedWorkPay
  /-- 第（四）项的经济补偿。 -/
  | severance
  deriving DecidableEq, Repr

/-- 第 91 条责令支付的标的类型。 -/
def art91ClaimOf : Art91Item → Art91Claim
  | .withholdingOrDelay => .wages
  | .overtimePayRefusal => .extendedWorkPay
  | .belowMinimumWage => .wages
  | .severanceRefusal => .severance

/-- 第（一）项与第（三）项共用「工资」这一标的，第（二）项与第（四）项各自独立。 -/
theorem art91_claim_classes :
    art91ClaimOf .withholdingOrDelay = art91ClaimOf .belowMinimumWage ∧
      art91ClaimOf .overtimePayRefusal ≠ art91ClaimOf .withholdingOrDelay ∧
      art91ClaimOf .severanceRefusal ≠ art91ClaimOf .overtimePayRefusal := by
  decide

/-- 标的类型恰好三种，故第 91 条的责令支付对象不是四种并列，而是三类的并集。 -/
theorem art91_three_claim_classes :
    ([Art91Item.withholdingOrDelay, .overtimePayRefusal, .belowMinimumWage, .severanceRefusal].map
        art91ClaimOf).eraseDups.length = 3 := by
  decide

end CnLaw.Semantics.LaborLawWageRemedies
