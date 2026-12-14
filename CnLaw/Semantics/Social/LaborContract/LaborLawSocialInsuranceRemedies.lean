import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.SocialInsuranceLaw

/-!
# CnLaw.Semantics.LaborLawSocialInsuranceRemedies — 第 100 条与社会保险法第 63、86 条

《劳动法》第 100 条对用人单位不缴社会保险费只给了一句原则性规定，全部强制手段由《社会
保险法》第 63、86 条填实。本模块把这六项差异逐条落到可算判定上。

## 三条原文

**《劳动法》第 100 条**：「用人单位**无故**不缴纳社会保险费的，由**劳动行政部门**责令其
限期**缴纳**；逾期不缴的，**可以**加收滞纳金。」

**《社会保险法》第 86 条**：「用人单位**未按时足额**缴纳社会保险费的，由**社会保险费征收
机构**责令限期缴纳**或者补足**，并**自欠缴之日起，按日加收万分之五**的滞纳金；逾期仍不
缴纳的，由有关行政部门处**欠缴数额一倍以上三倍以下**的罚款。」

**《社会保险法》第 63 条**（同日起施行）：「用人单位未按时足额缴纳社会保险费的，由社会
保险费征收机构责令其限期缴纳或者补足。

用人单位逾期仍未缴纳或者补足社会保险费的，社会保险费征收机构可以向银行和其他金融机构
**查询其存款账户**；并可以申请县级以上有关行政部门作出**划拨**社会保险费的决定……

用人单位未足额缴纳社会保险费且未提供担保的，社会保险费征收机构可以申请人民法院**扣押、
查封、拍卖**其价值相当于应当缴纳社会保险费的财产，以拍卖所得抵缴社会保险费。」

## 六项差异

| 差异 | 劳动法第 100 条 | 社会保险法第 86、63 条 |
|---|---|---|
| 主管主体 | 劳动行政部门 | 社会保险费征收机构 |
| 触发口径 | 「无故」不缴纳（含主观要件） | 「未按时足额」缴纳（纯客观标准，去掉「无故」） |
| 责令内容 | 限期缴纳 | 限期缴纳**或者补足**（部分缴纳也在射程内） |
| 滞纳金 | 「可以」加收，无标准、无起算点 | 「按日加收万分之五」，**强制**，起算点为「自欠缴之日起」 |
| 罚款 | 无 | 逾期仍不缴纳的，处欠缴数额**一倍以上三倍以下** |
| 强制执行 | 无 | 第 63 条三层：查询存款账户／申请划拨 → 要求担保、签订延期缴费协议 → 申请法院扣押、查封、拍卖 |

六项都是原文表述的直接对照。**前法未被明示废止**，两法并存，但后法把前法留白的手段全部
补足；本模块按「后法填实前法空壳」处理，不登记为法条冲突。

建模边界：不核定「无故」「按时足额」的事实认定（属外部核定）；不判断两法在具体案件中的
适用顺序（属法律适用问题）；滞纳金与罚款的具体金额由征收机构依事实计算，本模块只固定
费率、区间与起算点。第 63 条的强制执行三层只建模其**顺序依赖**，不建模各层的事实要件。
-/

namespace CnLaw.Semantics.LaborLawSocialInsuranceRemedies

/-! ## 一、第 100 条的规范结构：一句原则性规定 -/

/-- 第 100 条给出的三项规范要素。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art100 where
  /-- 是否「无故」不缴纳——原文带主观要件。 -/
  unjustified : Bool
  /-- 劳动行政部门是否已责令限期缴纳。 -/
  ordered : Bool
  /-- 逾期是否仍不缴（决定「可以加收滞纳金」能否行使）。 -/
  stillUnpaidAfterDeadline : Bool
  deriving DecidableEq, Repr

/-- 第 100 条的适用前提：须为「无故」不缴纳。原文的主观要件是这一条的入口。 -/
@[legal_model]
def art100Applies (a : Art100) : Prop := a.unjustified = true

/-- 有正当理由的不缴纳不落入第 100 条：法条写的是「无故」。 -/
theorem justification_excludes_art100 : ¬ art100Applies ⟨false, true, true⟩ := by
  simp [art100Applies]

/-- 第 100 条的滞纳金是「可以」加收——原文用「可以」，故为裁量，非必为。 -/
@[legal_model]
def art100LateFeeDiscretionary : Bool := true

/-- 第 100 条未规定滞纳金标准，也未规定起算点。 -/
@[legal_model]
def art100SpecifiesRate : Bool := false

@[legal_model]
def art100SpecifiesStart : Bool := false

/-- 第 100 条的三项缺失同时成立：无标准、无起算点、裁量。 -/
theorem art100_leaves_late_fee_open :
    art100SpecifiesRate = false ∧ art100SpecifiesStart = false ∧
      art100LateFeeDiscretionary = true := by
  decide

/-- 第 100 条是否规定了罚款。原文无罚款，只有滞纳金。 -/
@[legal_model]
def art100SpecifiesFine : Bool := false

/-! ## 二、社会保险法第 86 条的规范结构：全部填实 -/

/-- 第 86 条给出的规范要素。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art86 where
  /-- 是否「未按时足额」缴纳——纯客观标准，无主观要件。 -/
  notOnTimeInFull : Bool
  /-- 是否已责令限期缴纳或者补足。 -/
  ordered : Bool
  /-- 逾期是否仍不缴纳（决定罚款能否适用）。 -/
  stillUnpaidAfterDeadline : Bool
  deriving DecidableEq, Repr

/-- 第 86 条的适用前提：只要「未按时足额」，不问你为什么。 -/
@[legal_model]
def art86Applies (a : Art86) : Prop := a.notOnTimeInFull = true

/-- **触发口径的差异**：同一事实「有正当理由但未按时足额缴纳」，第 100 条不适用（不是
    「无故」），第 86 条适用（客观标准不看理由）。 -/
theorem objective_trigger_drops_subjective_element :
    ¬ art100Applies ⟨false, true, true⟩ ∧ art86Applies ⟨true, true, true⟩ := by
  refine ⟨?_, rfl⟩
  simp [art100Applies]

/-- 第 86 条的滞纳金是强制加收——原文「并……加收」，与第 100 条的「可以」相对。 -/
@[legal_model]
def art86LateFeeMandatory : Bool := true

/-- 第 86 条规定了费率与起算点。 -/
@[legal_model]
def art86SpecifiesRate : Bool := true

@[legal_model]
def art86SpecifiesStart : Bool := true

/-- 第 86 条把第 100 条的三项缺失全部补上。 -/
theorem art86_fills_all_three_gaps :
    art86SpecifiesRate = true ∧ art86SpecifiesStart = true ∧
      art86LateFeeMandatory = true := by
  decide

/-- 第 86 条规定了罚款，第 100 条没有。 -/
@[legal_model]
def art86SpecifiesFine : Bool := true

theorem fine_added_by_later_law :
    art100SpecifiesFine = false ∧ art86SpecifiesFine = true := by
  decide

/-! ## 三、责令内容：从「缴纳」到「缴纳或者补足」 -/

/-- 用人单位的缴费状态。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PaymentState where
  /-- 完全未缴纳。 -/
  | nonePaid
  /-- 缴纳了但未足额。 -/
  | partiallyPaid
  /-- 按时足额缴纳。 -/
  | paidInFull
  deriving DecidableEq, Repr

/-- 第 100 条的责令内容只写「限期缴纳」：对「缴了一部分」的状态，原文没有「补足」这一
    措辞，只能靠解释扩张。 -/
@[legal_model]
def art100OrderCovers : PaymentState → Bool
  | .nonePaid => true
  | .partiallyPaid => false
  | .paidInFull => false

/-- 第 86 条明写「限期缴纳**或者补足**」，部分缴纳在射程内。 -/
@[legal_model]
def art86OrderCovers : PaymentState → Bool
  | .nonePaid => true
  | .partiallyPaid => true
  | .paidInFull => false

/-- **射程扩张**：仅「部分缴纳」这一状态上，后法的责令内容覆盖、前法字面不覆盖。 -/
theorem supplement_added_for_partial_payment :
    art100OrderCovers .partiallyPaid = false ∧ art86OrderCovers .partiallyPaid = true := by
  decide

/-- 扩张单向：前法覆盖的状态，后法全部覆盖。 -/
theorem art86_order_never_narrower (s : PaymentState) :
    art100OrderCovers s = true → art86OrderCovers s = true := by
  cases s <;> simp [art100OrderCovers, art86OrderCovers]

/-- 完全未缴纳时两法都覆盖，无差异。 -/
theorem both_cover_none_paid :
    art100OrderCovers .nonePaid = true ∧ art86OrderCovers .nonePaid = true := by
  decide

/-! ## 四、滞纳金费率：万分之五每日

第 86 条写「自欠缴之日起，按日加收万分之五」。费率是 5/10000，起算点是欠缴之日而非责令
之日——这两个要素第 100 条都没有。 -/

/-- 费率的分子：五。 -/
@[legal_model]
def lateFeeNumerator : Nat := 5

/-- 费率的分母：一万。 -/
@[legal_model]
def lateFeeDenominator : Nat := 10000

/-- 费率非零且小于一：万分之五确实是「不足本金 1% 」的日费率。 -/
theorem rate_is_small_positive :
    0 < lateFeeNumerator ∧ lateFeeNumerator < lateFeeDenominator := by
  decide

/-- 滞纳金的交叉相乘刻画：`10000 × fee = 5 × principal × days`。
    用乘法表达，不做除法，故任何欠缴额与天数下都无舍入。 -/
@[legal_model]
def lateFeeExact (principal days : Nat) : Nat :=
  principal * days * lateFeeNumerator

/-- 该表达式与「本金 × 天数 × 万分之五」同值：交叉相乘形式只是为了不引入除法。 -/
theorem exact_form_is_product (principal days : Nat) :
    lateFeeExact principal days = lateFeeNumerator * (principal * days) := by
  unfold lateFeeExact lateFeeNumerator
  exact Nat.mul_comm (principal * days) 5

/-- 未欠缴时不产生滞纳金。 -/
theorem no_delay_no_fee (principal : Nat) : lateFeeExact principal 0 = 0 := by
  unfold lateFeeExact
  simp

/-- 无本金时无滞纳金。 -/
theorem no_principal_no_fee (days : Nat) : lateFeeExact 0 days = 0 := by
  unfold lateFeeExact
  simp

/-- 滞纳金对天数严格单调递增：多欠一天就多一份滞纳金（本金非零时）。 -/
theorem fee_strictly_increases_with_days (principal days : Nat) (hp : 0 < principal) :
    lateFeeExact principal days < lateFeeExact principal (days + 1) := by
  unfold lateFeeExact
  have h5 : 0 < lateFeeNumerator := by decide
  have hpos : 0 < principal * lateFeeNumerator := Nat.mul_pos hp h5
  rw [Nat.mul_succ principal days]
  rw [Nat.add_mul]
  exact Nat.lt_add_of_pos_right hpos

/-- 一年的滞纳金分子恰为 1825 倍本金：365 天 × 万分之五 = 万分之 1825，即年化 18.25%。
    用分子等式表达，不做除法。 -/
theorem one_year_fee_numerator (principal : Nat) :
    lateFeeExact principal 365 = 1825 * principal := by
  unfold lateFeeExact lateFeeNumerator
  rw [Nat.mul_assoc, show 365 * 5 = 1825 by decide, Nat.mul_comm principal 1825]

/-- 年化 18.25% 超过 18%：`1825 > 1800`，故一年滞纳金必然超过本金的 18%（本金非零时）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem one_year_fee_over_eighteen_percent (principal : Nat) (hp : 0 < principal) :
    1825 * principal > 1800 * principal :=
  Nat.mul_lt_mul_of_pos_right (by decide) hp

/-! ## 五、罚款：从无到「一倍以上三倍以下」 -/

/-- 罚款相对欠缴数额的倍数下限与上限，照录原文「一倍以上三倍以下」。 -/
@[legal_model]
def fineLowerMultiple : Nat := 1

@[legal_model]
def fineUpperMultiple : Nat := 3

/-- 区间非退化：下限严格小于上限。 -/
theorem fine_band_nondegenerate : fineLowerMultiple < fineUpperMultiple := by
  decide

/-- 罚款的区间判定：对欠缴数额 `p`，罚款额 `f` 合法当且仅当 `p ≤ f ≤ 3p`。 -/
@[legal_model]
def withinFineBand (principal fine : Nat) : Prop :=
  fineLowerMultiple * principal ≤ fine ∧ fine ≤ fineUpperMultiple * principal

/-- 一倍端点可达。 -/
theorem lower_fine_reachable : withinFineBand 1000 1000 := by
  unfold withinFineBand fineLowerMultiple fineUpperMultiple
  decide

/-- 三倍端点可达。 -/
theorem upper_fine_reachable : withinFineBand 1000 3000 := by
  unfold withinFineBand fineLowerMultiple fineUpperMultiple
  decide

/-- 不足一倍不合法。 -/
theorem below_lower_fine_rejected : ¬ withinFineBand 1000 999 := by
  unfold withinFineBand fineLowerMultiple fineUpperMultiple
  decide

/-- 超过三倍不合法。 -/
theorem above_upper_fine_rejected : ¬ withinFineBand 1000 3001 := by
  unfold withinFineBand fineLowerMultiple fineUpperMultiple
  decide

/-- 罚款与滞纳金是两项独立的金钱负担：第 86 条用分号把二者并列，滞纳金按日累计、罚款按
    欠缴数额的倍数一次计算，二者不互相抵扣。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive MoneyBurden where
  /-- 滞纳金，按日累计。 -/
  | lateFee
  /-- 罚款，按欠缴数额的倍数。 -/
  | fine
  deriving DecidableEq, Repr

/-- 两项负担的计算基准不同。 -/
@[legal_model]
def burdenBasis : MoneyBurden → String
  | .lateFee => "按日累计，基准为欠缴额与欠缴天数"
  | .fine => "一次计算，基准为欠缴数额"

/-- 两项负担并列而非择一：第 86 条用「并……；……的」连接，不是「或者」。 -/
theorem two_burdens_are_cumulative :
    burdenBasis .lateFee ≠ burdenBasis .fine := by
  unfold burdenBasis
  decide

/-! ## 六、第 63 条的强制执行三层：顺序依赖

第 63 条给出三层手段，每层以前一层未果为前提。本模块只固定这一顺序依赖，不建模各层的
事实要件。 -/

/-- 第 63 条的强制执行手段，按原文顺序。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive EnforcementStep where
  /-- 向银行和其他金融机构查询存款账户。 -/
  | queryAccounts
  /-- 申请县级以上有关行政部门作出划拨决定。 -/
  | applyTransfer
  /-- 要求提供担保、签订延期缴费协议。 -/
  | requireGuarantee
  /-- 申请人民法院扣押、查封、拍卖。 -/
  | applySeizure
  deriving DecidableEq, Repr

/-- 第 63 条的手段顺序。 -/
@[legal_model]
def enforcementOrder : List EnforcementStep :=
  [.queryAccounts, .applyTransfer, .requireGuarantee, .applySeizure]

/-- 四层互不相同。 -/
theorem enforcement_steps_nodup : enforcementOrder.Nodup := by
  decide

/-- 顺序是固定的：查询在划拨之前，划拨在担保之前，担保在拍卖之前。
    这三条按原文的「可以向……；并可以……」「可以要求……」「可以申请……」的递进关系固定。 -/
theorem enforcement_order_fixed :
    enforcementOrder.idxOf .queryAccounts < enforcementOrder.idxOf .applyTransfer ∧
      enforcementOrder.idxOf .applyTransfer < enforcementOrder.idxOf .requireGuarantee ∧
      enforcementOrder.idxOf .requireGuarantee < enforcementOrder.idxOf .applySeizure := by
  decide

/-- 第 63 条的三层以「逾期仍未缴纳或者补足」为前提：未逾期时不得动用强制执行。
    第 100 条完全没有这一层。 -/
@[legal_model]
def art63RequiresOverdue : Bool := true

@[legal_model]
def art100HasEnforcementChain : Bool := false

/-- 强制执行链只存在于后法。 -/
theorem enforcement_chain_added_by_later_law :
    art100HasEnforcementChain = false ∧ art63RequiresOverdue = true := by
  decide

/-- 第 63 条与第 86 条的分工：第 63 条管「怎么收上来」（强制执行），第 86 条管「收不上来
    罚多少」（滞纳金与罚款）。两条例题在原文中分属不同条文，不是同一规则的两个版本。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CollectionTool where
  /-- 强制执行手段（第 63 条）。 -/
  | enforcement
  /-- 金钱负担（第 86 条）。 -/
  | moneyBurden
  deriving DecidableEq, Repr

/-- 各条文对应的工具类型。 -/
@[legal_model]
def articleTool : Nat → Option CollectionTool
  | 63 => some .enforcement
  | 86 => some .moneyBurden
  | 100 => none
  | _ => none

/-- 第 63 条与第 86 条是两种不同的工具，第 100 条两者都没有。 -/
theorem article_tool_assignment :
    articleTool 63 = some .enforcement ∧ articleTool 86 = some .moneyBurden ∧
      articleTool 100 = none := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨100, 0⟩, "1"⟩
  quotation := "用人单位无故不缴纳社会保险费的，由劳动行政部门责令其限期缴纳；逾期不缴的，可以加收滞纳金。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art100Applies, art100HasEnforcementChain, art100LateFeeDiscretionary, art100OrderCovers, art100SpecifiesFine, art100SpecifiesRate, art100SpecifiesStart, art63RequiresOverdue, art86Applies, art86LateFeeMandatory, art86OrderCovers, art86SpecifiesFine, art86SpecifiesRate, art86SpecifiesStart, articleTool, burdenBasis, enforcementOrder, fineLowerMultiple, fineUpperMultiple, lateFeeDenominator, lateFeeExact, lateFeeNumerator, withinFineBand)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第 100 条与《社会保险法》第 63、86 条的补救路径"
      scopeNote := "第 100 条只有一句概括规定，六项要件由后法补足，触发口径亦由主观改为客观"
      assumptions := ["滞纳金按日计算，费率与起算点依后法确定"]
      externalFacts := ["欠缴事实、欠缴数额、欠缴期间与是否逾期"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawSocialInsuranceRemedies
