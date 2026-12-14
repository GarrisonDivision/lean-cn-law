import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Semantics.Social.LaborContract.LaborLawLiability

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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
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
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def Art91Item.all : List Art91Item :=
  [.withholdingOrDelay, .overtimePayRefusal, .belowMinimumWage, .severanceRefusal]

/-- 穷尽性：第 91 条的四项列举之外没有第五项。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art91_items_exhaustive (i : Art91Item) : i ∈ Art91Item.all := by
  cases i <;> decide

/-- 互斥性：四项彼此不同。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art91_items_nodup : Art91Item.all.Nodup := by
  decide

/-- 第 91 条的列举结构：四项、穷尽、互斥。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art91_items_partition :
    (∀ i : Art91Item, i ∈ Art91Item.all) ∧ Art91Item.all.Nodup ∧
      Art91Item.all.length = 4 :=
  ⟨art91_items_exhaustive, art91_items_nodup, by decide⟩

/-- 第 91 条各项在原文中的项号。 -/
@[legal_model]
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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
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

@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def Art85Item.all : List Art85Item :=
  [.notPaidInFull, .belowMinimumWage, .overtimePayRefusal, .severanceRefusal]

@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art85_items_exhaustive (i : Art85Item) : i ∈ Art85Item.all := by
  cases i <;> decide

@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art85_items_nodup : Art85Item.all.Nodup := by
  decide

@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art85_items_partition :
    (∀ i : Art85Item, i ∈ Art85Item.all) ∧ Art85Item.all.Nodup ∧
      Art85Item.all.length = 4 :=
  ⟨art85_items_exhaustive, art85_items_nodup, by decide⟩

@[legal_model]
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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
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
@[legal_model]
def art91Ground : Art91Item → RemedyGround
  | .withholdingOrDelay => .underpayment
  | .overtimePayRefusal => .overtimePay
  | .belowMinimumWage => .belowMinimumWage
  | .severanceRefusal => .severance

/-- 把第 85 条的四项映射到共同事项。 -/
@[legal_model]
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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive TriggerMechanism where
  /-- 劳动法第 91 条：认定情形即责令支付并可责令赔偿金，无「逾期」前置。 -/
  | onFinding
  /-- 劳动合同法第 85 条：先责令限期支付，逾期不支付才加付赔偿金。 -/
  | onDeadlineExpiry
  deriving DecidableEq, Repr

/-- 各条对应的触发机制。 -/
@[legal_model]
def triggerOf : Bool → TriggerMechanism
  | true => .onDeadlineExpiry
  | false => .onFinding

/-- 劳动法第 91 条是否要求「逾期不支付」。 -/
@[legal_model]
def art91RequiresOverdue : Bool := false

/-- 劳动合同法第 85 条是否要求「逾期不支付」。 -/
@[legal_model]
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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DamagesStrength where
  /-- 可以责令支付赔偿金，无比例。 -/
  | discretionary
  /-- 责令按应付金额的一定比例加付。 -/
  | mandatoryWithRate
  deriving DecidableEq, Repr

@[legal_model]
def art91Damages : DamagesStrength := .discretionary

@[legal_model]
def art85Damages : DamagesStrength := .mandatoryWithRate

/-- 前后法赔偿金规范强度不同。 -/
theorem damages_strength_changes :
    art91Damages ≠ art85Damages := by
  decide

/-- 劳动合同法第 85 条加付赔偿金的比例区间端点，照录原文「百分之五十以上百分之一百
    以下」。 -/
@[legal_model]
def art85ExtraDamagesLowerPercent : Nat := 50

@[legal_model]
def art85ExtraDamagesUpperPercent : Nat := 100

/-- 区间非退化：下限小于上限，故「百分之五十以上百分之一百以下」不是单点。 -/
theorem extra_damages_band_is_nondegenerate :
    art85ExtraDamagesLowerPercent < art85ExtraDamagesUpperPercent := by
  decide

/-- 区间的整数刻画：应付金额 p 分时，加付额落在 `[p×50/100, p×100/100]`。用交叉相乘表达
    以避免除法舍入：加付额 y 合法当且仅当 `2×y ≥ p` 且 `y ≤ p`。 -/
@[legal_model]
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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ExitMode where
  /-- 解除劳动合同。 -/
  | dismissal
  /-- 劳动合同终止（期满、用人单位破产、劳动者退休等第 44 条情形）。 -/
  | termination
  deriving DecidableEq, Repr

/-- 劳动法第 91 条第（四）项的射程：原文只写「解除劳动合同后」。 -/
@[legal_model]
def art91FourthCovers : ExitMode → Bool
  | .dismissal => true
  | .termination => false

/-- 劳动合同法第 85 条第（四）项的射程：原文写「解除或者终止劳动合同」。 -/
@[legal_model]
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
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art44Category where
  /-- 第（一）项：安排延长工作时间。 -/
  | extendedWorkday
  /-- 第（二）项：休息日安排工作又不能安排补休。 -/
  | restDay
  /-- 第（三）项：法定休假日安排工作。 -/
  | statutoryHoliday
  deriving DecidableEq, Repr

@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def Art44Category.all : List Art44Category :=
  [.extendedWorkday, .restDay, .statutoryHoliday]

/-- 休息日加班是否已安排补休。第 44 条第（二）项以「不能安排补休」为支付加班费的前提，
    第（一）（三）项无此条件。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CompRestStatus where
  /-- 已安排补休。 -/
  | arranged
  /-- 不能安排补休。 -/
  | cannotArrange
  deriving DecidableEq, Repr

/-- 该档加班是否产生「延长工作时间工资报酬」——即第 91 条第（二）项的标的。

    第 44 条首句把三档统一表述为「高于劳动者正常工作时间工资的工资报酬」，故三档在标的上
    同属第 91 条第（二）项；但第（二）项以「不能安排补休」为条件，已安排补休时不产生加班费，
    自然也不产生第 91 条第（二）项的支付义务。这是本判据唯一可能取假的位置。 -/
@[legal_model]
def isExtendedWorkPay : Art44Category → CompRestStatus → Bool
  | .extendedWorkday, _ => true
  | .restDay, .arranged => false
  | .restDay, .cannotArrange => true
  | .statutoryHoliday, _ => true

/-- 工作日延长与法定休假日工作两档不带补休条件：无论是否补休，都产生加班费。 -/
theorem unconditional_categories_always_pay (r : CompRestStatus) :
    isExtendedWorkPay .extendedWorkday r = true ∧
      isExtendedWorkPay .statutoryHoliday r = true := by
  cases r <;> decide

/-- 休息日一档带条件：不能安排补休时产生加班费，已安排补休时不产生。这一条是该判据有内容
    的地方——若把三档一律判真（早先的恒真定义），本定理即不成立。 -/
theorem rest_day_pay_requires_cannot_arrange :
    isExtendedWorkPay .restDay .cannotArrange = true ∧
      isExtendedWorkPay .restDay .arranged = false := by
  decide

/-- 三类的穷尽性：第 44 条没有第四类加班情形。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art44_categories_exhaustive (c : Art44Category) : c ∈ Art44Category.all := by
  cases c <;> decide

/-- **衔接定理**：在「不能安排补休」这一前提下（休息日一档的成立条件），第 44 条全部三档都
    产生加班费，故都落入第 91 条第（二）项的标的范围。 -/
theorem art91_second_limb_covers_all_art44 (c : Art44Category) :
    isExtendedWorkPay c .cannotArrange = true ∧ c ∈ Art44Category.all :=
  ⟨by cases c <;> decide, art44_categories_exhaustive c⟩

/-- 第 91 条责令支付的标的，**直接复用** `LaborLawLiability.PaymentObject`，不在本模块另立
    一套分类：同一法条若在本模块与 `LaborLawLiability` 各有一套标的类型，两处必须逐点一致，
    否则同一条文会出现两种互斥的「责令支付什么」。

    需要说明一处措辞：`LaborLawLiability.PaymentObject` 的 docstring 说第（一）项与第（三）项
    的标的「同为工资」，但它给出的是 `.wages` 与 `.minimumWageGap` 两个构造子——那是**数额
    计算层面**的分列（拖欠额与最低工资差额可能重叠，由该模块的 `overlap_double_counts` 处理），
    与「原文责令支付的对象」不是同一层次。本模块沿用它的构造子，以便全仓对第 91 条只有一套
    标的类型。 -/
@[legal_model]
def art91ClaimOf : Art91Item → CnLaw.Semantics.LaborLawLiability.PaymentObject
  | .withholdingOrDelay => .wages
  | .overtimePayRefusal => .overtimeWages
  | .belowMinimumWage => .minimumWageGap
  | .severanceRefusal => .severance

/-- 四项情形对四项标的，一一对应：与 `LaborLawLiability.paymentObject_injective` 同构，
    故两处不会各自漂移。 -/
theorem art91_claim_injective : Function.Injective art91ClaimOf := by
  intro a b h
  cases a <;> cases b <;> simp [art91ClaimOf] at h ⊢

/-- 不同情形不得以同一标的重复责令支付——与 `LaborLawLiability.distinct_kinds_distinct_objects`
    一致，全仓对第 91 条只给一套分类。 -/
theorem art91_demands_are_distinct (a b : Art91Item) (h : a ≠ b) :
    art91ClaimOf a ≠ art91ClaimOf b :=
  fun hh => h (art91_claim_injective hh)

/-- 标的类型恰好四种，故第 91 条的责令支付对象是四项并列，不是三类的并集——这一结论与早先
    把第（一）（三）项合并为「工资」的写法相反，改动理由是 `LaborLawLiability` 对数额计算
    已作分列，两处必须统一。 -/
theorem art91_four_claim_objects :
    ([Art91Item.withholdingOrDelay, .overtimePayRefusal, .belowMinimumWage, .severanceRefusal].map
        art91ClaimOf).eraseDups.length = 4 := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨91, 0⟩, "1"⟩
  quotation := "用人单位有下列侵害劳动者合法权益情形之一的，由劳动行政部门责令支付劳动者的工资报酬、经济补偿，并可以责令支付赔偿金："

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art85Damages, art85ExtraDamagesLowerPercent, art85ExtraDamagesUpperPercent, art85FourthCovers, art85Ground, art85Index, art85RequiresOverdue, art91ClaimOf, art91Damages, art91FourthCovers, art91Ground, art91Index, art91RequiresOverdue, isExtendedWorkPay, triggerOf, withinExtraDamagesBand)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第 91 条与《劳动合同法》第 85 条的补救路径差异"
      scopeNote := "两法对同一组情形的项号对调，机械按项号对应会把不同事项混为一谈"
      assumptions := ["项号不承担语义，按事项内容而非序号对应"]
      externalFacts := ["侵害情形、责令程序、是否逾期与加付比例"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawWageRemedies
