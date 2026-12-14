import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.InsuranceLawDoubleInsurance — 《保险法》第五十六条（重复保险）

来源：`corpus/insurance_law_2015_article_56.md`（国家税务总局法规库公布文本，2015-04-24 修正
施行，对照 `lexifina/china-law`：`法律/保险法`）。本模块只建模第五十六条这一条，共四款。

## 四款的规范结构

**第一款是义务**：重复保险的投保人应当将重复保险的有关情况通知各保险人。条文只设义务，
没有规定违反义务的后果，故本模块只建「义务是否成立」与「是否履行到条文要求的程度」两个
判断，不虚构罚则，也不把「未通知」推成任何实体后果。

**第二款是两条规则**：一句上限——“重复保险的各保险人赔偿保险金的总和不得超过保险价值”；
一句默认分摊——除合同另有约定外，各保险人按照其保险金额与保险金额总和的比例承担赔偿
保险金的责任。第二句句首的「除合同另有约定外」是**任意性**标记，第一句不是。

**第三款是请求权**：投保人可以就保险金额总和超过保险价值的部分，请求各保险人按比例返还
保险费。基数是超额部分，比例分母与第二款同为保险金额总和。

**第四款是定义**：同一保险标的、同一保险利益、同一保险事故、两个以上保险人、保险金额
总和超过保险价值，五项同时成立才构成重复保险。

## 建模口径

1. 金额一律以「分」为单位的 `Nat`。分摊与返还的比例以「分子／分母」保存精确分数，不做
   除法，避免在「分」上产生舍入；需要单个保险人的应付金额时，由适用者按同一分母结算。
2. 台账口径：同一保险人就同一风险的多份保单先归并为一行（保险金额与保险费分别相加）。
   第四款问的是「几个保险人」，不是「几张保单」，故本模块要求行间保险人不重复。
3. 分工边界：不建模保险费率的形成与监管、保险价值的事后核定与不足额保险规则、
   海上保险的特别规则；这些另属本条之外的规范，本模块不代建。

## 本模块固定下来的判断

一是第四款的五项要件彼此独立（五项反例逐项证明缺一即不构成）；二是第二款的分摊以保险
价值为硬上限，且按比例分摊后单个保险人的赔付必然小于其自身保险金额；三是第三款的超额
基数在重复保险成立时必为正，且比例返还的分子恒不超过「保险费 × 保险金额总和」；四是
第一款只设义务不设后果，本模块如实登记「无规定」；五是「除合同另有约定外」只修饰比例
分摊，不及于上限——这一读法本身是可争的，本模块把两种读法的分歧显式证成并登记为解释
空白（`interpretiveGap`），交法学复核，不当作立法矛盾。
-/

namespace CnLaw.Semantics.InsuranceLawDoubleInsurance

/-! ## 一、重复保险的构成：第四款的五项要件 -/

/-- 一份有效保险合同在重复保险判断中需要固定六项事实：保险人、保险标的、保险利益、
保险事故、保险金额与保险费（后两项以「分」计）。

台账口径：同一保险人就同一风险的数份保单先归并为一行，保险金额与保险费分别相加。 -/
@[legal_auxiliary "合同事实的承载结构，本身不作出法律判断"]
structure Cover where
  /-- 保险人编号（同一编号代表同一保险人）。 -/
  insurer : Nat
  /-- 保险标的编号。 -/
  subjectMatter : Nat
  /-- 保险利益编号。 -/
  interest : Nat
  /-- 保险事故编号。 -/
  insuredEvent : Nat
  /-- 保险金额，单位「分」。 -/
  sumInsuredFen : Nat
  /-- 保险费，单位「分」。 -/
  premiumFen : Nat
  deriving DecidableEq, Repr

/-- 保险金额总和：第二款的分摊分母、第三款的超额基数、第四款超值判断的被比较项。 -/
@[legal_model]
def totalSumInsured (covers : List Cover) : Nat := (covers.map Cover.sumInsuredFen).sum

/-- 保险费总和，供第三款的返还比例校验使用。 -/
@[legal_model]
def totalPremium (covers : List Cover) : Nat := (covers.map Cover.premiumFen).sum

/-- 第四款要件之一：同一保险标的。 -/
@[legal_model]
def sameSubjectMatter (covers : List Cover) : Bool :=
  match covers with
  | [] => false
  | c :: _ => covers.all fun d => d.subjectMatter == c.subjectMatter

/-- 第四款要件之二：同一保险利益。 -/
@[legal_model]
def sameInsurableInterest (covers : List Cover) : Bool :=
  match covers with
  | [] => false
  | c :: _ => covers.all fun d => d.interest == c.interest

/-- 第四款要件之三：同一保险事故。 -/
@[legal_model]
def sameInsuredEvent (covers : List Cover) : Bool :=
  match covers with
  | [] => false
  | c :: _ => covers.all fun d => d.insuredEvent == c.insuredEvent

/-- 第四款要件之四：对同一风险分别与两个以上保险人订立保险合同。

「两个以上保险人」按**保险人数**计，不按保单数计：故两行以上且行间保险人不重复才满足
（归并口径见 `Cover` 的说明）；少于两行一律不满足。 -/
@[legal_model]
def multipleInsurers : List Cover → Bool
  | [] => false
  | [_] => false
  | cs => (cs.map Cover.insurer).Nodup

/-- 第四款要件之五：保险金额总和**超过**保险价值。等号不构成，故用严格小于的反面。 -/
@[legal_model]
def exceedsInsuredValue (covers : List Cover) (valueFen : Nat) : Bool :=
  decide (valueFen < totalSumInsured covers)

/-- 第四款的完整判据：五项要件同时成立才构成重复保险。 -/
@[legal_model]
def isDoubleInsurance (covers : List Cover) (valueFen : Nat) : Bool :=
  sameSubjectMatter covers && sameInsurableInterest covers && sameInsuredEvent covers &&
    multipleInsurers covers && exceedsInsuredValue covers valueFen

/-- 第四款的定义式展开：重复保险 ⇔ 三项同一性、复数保险人、金额超值五项同时成立。
这是本模块后续全部结论的入口。 -/
theorem double_insurance_decomposes (covers : List Cover) (valueFen : Nat) :
    isDoubleInsurance covers valueFen = true ↔
      sameSubjectMatter covers = true ∧ sameInsurableInterest covers = true ∧
        sameInsuredEvent covers = true ∧ multipleInsurers covers = true ∧
          exceedsInsuredValue covers valueFen = true := by
  unfold isDoubleInsurance
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- 重复保险必有「两个以上保险人」。 -/
theorem double_requires_multiple_insurers (covers : List Cover) (valueFen : Nat)
    (h : isDoubleInsurance covers valueFen = true) : multipleInsurers covers = true :=
  (double_insurance_decomposes covers valueFen).mp h |>.2.2.2.1

/-- 重复保险必有保险金额总和超过保险价值。 -/
theorem double_requires_exceeds_value (covers : List Cover) (valueFen : Nat)
    (h : isDoubleInsurance covers valueFen = true) : valueFen < totalSumInsured covers := by
  have h' : exceedsInsuredValue covers valueFen = true :=
    (double_insurance_decomposes covers valueFen).mp h |>.2.2.2.2
  unfold exceedsInsuredValue at h'
  exact of_decide_eq_true h'

/-- 保险金额总和未超过保险价值时，绝不构成重复保险（第四款末句的否定面）。 -/
theorem not_exceeding_is_not_double (covers : List Cover) (valueFen : Nat)
    (h : ¬ valueFen < totalSumInsured covers) : isDoubleInsurance covers valueFen = false := by
  unfold isDoubleInsurance exceedsInsuredValue
  rw [decide_eq_false_iff_not.mpr h, Bool.and_false]

/-- 保险金额总和**恰好等于**保险价值不构成重复保险：第四款用的是「超过」，不是「不低于」。 -/
theorem equal_value_is_not_double (covers : List Cover) (valueFen : Nat)
    (h : totalSumInsured covers = valueFen) : isDoubleInsurance covers valueFen = false := by
  refine not_exceeding_is_not_double covers valueFen ?_
  rw [h]
  exact Nat.lt_irrefl valueFen

/-- 只有一行保单时不构成重复保险：`multipleInsurers` 要求至少两行不同的保险人。 -/
theorem single_cover_is_not_double (c : Cover) (valueFen : Nat) :
    isDoubleInsurance [c] valueFen = false := by
  unfold isDoubleInsurance
  rw [show multipleInsurers [c] = false from rfl]
  simp

/-! ## 二、五项要件逐项必要（反例台账）

以下反例全部以「分」为单位，数值只用于区分情形，不指真实保险规模。 -/

/-- 反例台账模板：三项同一性一致、保险人各异、保险金额各 60 分、保险费各 3 分的一支保单。 -/
@[legal_auxiliary "反例台账的构造模板，本身不作出法律判断"]
def pairCover (insurer : Nat) : Cover :=
  { insurer := insurer, subjectMatter := 1, interest := 2, insuredEvent := 3,
    sumInsuredFen := 60, premiumFen := 3 }

/-- 正例：两个保险人对同一风险承保，保险金额合计 120 分，超过保险价值 100 分。 -/
theorem two_insurers_over_value_is_double :
    isDoubleInsurance [pairCover 1, pairCover 2] 100 = true := by decide

/-- 保险标的不同的两支保单不是重复保险。 -/
theorem different_subject_matter_is_not_double :
    isDoubleInsurance [pairCover 1, { pairCover 2 with subjectMatter := 9 }] 100 = false := by
  decide

/-- 保险利益不同的两支保单不是重复保险。 -/
theorem different_interest_is_not_double :
    isDoubleInsurance [pairCover 1, { pairCover 2 with interest := 9 }] 100 = false := by
  decide

/-- 保险事故不同的两支保单不是重复保险。 -/
theorem different_insured_event_is_not_double :
    isDoubleInsurance [pairCover 1, { pairCover 2 with insuredEvent := 9 }] 100 = false := by
  decide

/-- 同一保险人的两支保单不是重复保险：「两个以上保险人」是保险人数，不是保单数。 -/
theorem same_insurer_twice_is_not_double :
    isDoubleInsurance [pairCover 1, pairCover 1] 100 = false := by decide

/-! ## 三、第二款：分摊以保险价值为上限

上限句是第一句，与第二句的「除合同另有约定外」分开：约定可以改变**如何分摊**，不能改变
**总和的上限**。本节的定理只用到上限句与默认分摊的算术，不涉及约定条款的解释分歧
（该分歧见第六节）。 -/

/-- 第二款第一句：各保险人赔偿保险金的总和不得超过保险价值，故应付总额以保险价值为上限。 -/
@[legal_model]
def cappedIndemnity (valueFen assessedFen : Nat) : Nat := min assessedFen valueFen

/-- 第二款第二句的分母：各保险人保险金额的总和。 -/
@[legal_model]
def statutoryDenominator (covers : List Cover) : Nat := totalSumInsured covers

/-- 第二款第二句的分子：应付总额 × 该保险人保险金额。以「分子／分母」保存精确分数，
不做除法，避免在「分」上产生舍入。 -/
@[legal_model]
def statutoryShares (covers : List Cover) (payableFen : Nat) : List (Nat × Nat) :=
  covers.map fun c => (c.insurer, payableFen * c.sumInsuredFen)

/-- 保险金额总和的递推展开，供分母正性与上限比较使用。 -/
theorem total_cons (c : Cover) (cs : List Cover) :
    totalSumInsured (c :: cs) = c.sumInsuredFen + totalSumInsured cs := rfl

/-- 常数乘各项权重的和等于常数乘权重和：第二、三款共用的分配算术。 -/
@[legal_auxiliary "分配守恒的算术引理：常数乘各项权重后的和等于常数乘权重和，第二、三款共用"]
theorem mul_sum_map (covers : List Cover) (f : Cover → Nat) (k : Nat) :
    (covers.map fun c => k * f c).sum = k * (covers.map f).sum := by
  induction covers with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.mul_add]

/-- 同上，权重在前的写法（第三款的分子为「保险费 × 超额部分」）。 -/
@[legal_auxiliary "分配守恒的算术引理的另一书写序，供第三款的返还分子使用"]
theorem mul_sum_map_right (covers : List Cover) (f : Cover → Nat) (k : Nat) :
    (covers.map fun c => f c * k).sum = (covers.map f).sum * k := by
  induction covers with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.add_mul]

/-- 应付总额恒不超过保险价值：这是第二款第一句在上限方向的直接表述。 -/
theorem capped_within_value (valueFen assessedFen : Nat) :
    cappedIndemnity valueFen assessedFen ≤ valueFen := by
  unfold cappedIndemnity
  exact Nat.min_le_right _ _

/-- 只有应付总额超过保险价值时，上限才真正起截断作用。 -/
theorem cap_binds_above_value (valueFen assessedFen : Nat) (h : valueFen < assessedFen) :
    cappedIndemnity valueFen assessedFen = valueFen := by
  unfold cappedIndemnity
  exact Nat.min_eq_right (Nat.le_of_lt h)

/-- 台账内有正保险金额时，分摊分母为正，比例才有意义。 -/
theorem denominator_positive (c : Cover) (cs : List Cover) (h : 0 < c.sumInsuredFen) :
    0 < statutoryDenominator (c :: cs) := by
  unfold statutoryDenominator
  rw [total_cons]
  omega

/-- 按第二款第二句分摊后，各保险人应付之和恰等于应付总额（以同一分母计）：

    Σᵢ (应付总额 × 保险金额ᵢ) = 应付总额 × Σᵢ 保险金额ᵢ

这是「按比例承担」的精确表述，不产生舍入，也不产生多付或少付。 -/
theorem shares_conserve_payable (covers : List Cover) (payableFen : Nat) :
    ((statutoryShares covers payableFen).map Prod.snd).sum =
      payableFen * statutoryDenominator covers := by
  unfold statutoryShares statutoryDenominator totalSumInsured
  rw [List.map_map]
  exact mul_sum_map covers Cover.sumInsuredFen payableFen

/-- **第二款的核心结论**：无论实际认定的应付保险金是多少，按比例分摊后各保险人赔付之和
都等于被上限截断后的应付额，且该应付额不超过保险价值。故「赔偿保险金的总和不得超过
保险价值」在全称意义上成立。 -/
theorem aggregate_capped_by_value (covers : List Cover) (valueFen assessedFen : Nat) :
    ((statutoryShares covers (cappedIndemnity valueFen assessedFen)).map Prod.snd).sum =
        cappedIndemnity valueFen assessedFen * statutoryDenominator covers ∧
      cappedIndemnity valueFen assessedFen ≤ valueFen :=
  ⟨shares_conserve_payable covers _, capped_within_value valueFen assessedFen⟩

/-- 重复保险下应付总额严格小于分摊分母（因总和已超保险价值），故可作分母内的真分数。 -/
theorem capped_below_denominator (covers : List Cover) (valueFen assessedFen : Nat)
    (h : valueFen < totalSumInsured covers) :
    cappedIndemnity valueFen assessedFen < statutoryDenominator covers := by
  have hc := capped_within_value valueFen assessedFen
  unfold statutoryDenominator
  omega

/-- **单保险人赔付不超过其自身保险金额**：重复保险下按比例分摊，单个保险人的赔付额
恒小于其保险金额——因为分摊比例的真分数性质由「总和超值」保证。 -/
theorem share_strictly_below_own_sum (covers : List Cover) (valueFen assessedFen : Nat)
    (h : valueFen < totalSumInsured covers) (c : Cover) (hpos : 0 < c.sumInsuredFen) :
    cappedIndemnity valueFen assessedFen * c.sumInsuredFen <
      c.sumInsuredFen * statutoryDenominator covers := by
  have hlt := capped_below_denominator covers valueFen assessedFen h
  rw [Nat.mul_comm c.sumInsuredFen (statutoryDenominator covers)]
  exact Nat.mul_lt_mul_of_pos_right hlt hpos

/-! ## 四、第三款：超额部分的按比例返还 -/

/-- 第三款的基数：保险金额总和**超过保险价值的部分**，未超过时为零。 -/
@[legal_model]
def excessOverValue (covers : List Cover) (valueFen : Nat) : Nat :=
  totalSumInsured covers - valueFen

/-- 第三款的比例返还：分子 = 该保险人保险费 × 超额部分，分母 = 保险金额总和。 -/
@[legal_model]
def refundShares (covers : List Cover) (valueFen : Nat) : List (Nat × Nat) :=
  covers.map fun c => (c.insurer, c.premiumFen * excessOverValue covers valueFen)

/-- 保险金额总和未超过保险价值时，超额部分为零，返还基数为空。 -/
theorem excess_zero_when_within_value (covers : List Cover) (valueFen : Nat)
    (h : totalSumInsured covers ≤ valueFen) : excessOverValue covers valueFen = 0 := by
  unfold excessOverValue
  exact Nat.sub_eq_zero_of_le h

/-- 重复保险成立时超额部分为正：第三款的请求权与第四款的定义是同一件事的两面。 -/
theorem double_has_positive_excess (covers : List Cover) (valueFen : Nat)
    (h : isDoubleInsurance covers valueFen = true) : 0 < excessOverValue covers valueFen := by
  unfold excessOverValue
  exact Nat.sub_pos_of_lt (double_requires_exceeds_value covers valueFen h)

/-- 超额部分为零时，各保险人的返还分子全为零：请求权不成立。 -/
theorem refund_zero_without_excess (covers : List Cover) (valueFen : Nat)
    (h : totalSumInsured covers ≤ valueFen) :
    (refundShares covers valueFen).map Prod.snd = covers.map fun _ => 0 := by
  unfold refundShares
  rw [excess_zero_when_within_value covers valueFen h]
  simp

/-- 按比例返还的各分子之和等于「超额部分 × 保险费总和」，与第二款同为分配守恒：

    Σᵢ (保险费ᵢ × 超额部分) = 超额部分 × Σᵢ 保险费ᵢ -/
theorem refund_total_equals_excess_times_premium (covers : List Cover) (valueFen : Nat) :
    ((refundShares covers valueFen).map Prod.snd).sum =
      excessOverValue covers valueFen * totalPremium covers := by
  unfold refundShares totalPremium
  rw [List.map_map]
  show (covers.map fun c => c.premiumFen * excessOverValue covers valueFen).sum =
    excessOverValue covers valueFen * (covers.map Cover.premiumFen).sum
  rw [mul_sum_map_right covers Cover.premiumFen (excessOverValue covers valueFen), Nat.mul_comm]

/-- 单个保险人的返还分子不超过「其保险费 × 保险金额总和」：按比例返还既不退足全部保险费，
也不超出已缴保险费按超额比例的对应额度。 -/
theorem refund_numerator_le_premium_times_denominator (covers : List Cover) (valueFen : Nat)
    (c : Cover) :
    c.premiumFen * excessOverValue covers valueFen ≤
      c.premiumFen * statutoryDenominator covers := by
  unfold excessOverValue statutoryDenominator
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-! ## 五、第一款：通知义务（只建义务与履行，不建后果） -/

/-- 通知义务的履行状态。 -/
@[legal_auxiliary "履行状态的事实枚举，本身不作出法律判断"]
inductive NoticeState where
  /-- 已通知全部保险人。 -/
  | notifiedAll
  /-- 已通知部分保险人。 -/
  | notifiedPart
  /-- 未通知任何保险人。 -/
  | notifiedNone
  deriving DecidableEq, Repr

/-- 第一款的义务成立判据：以重复保险构成为前提。义务主体是投保人，本条不另行判定主体，
只在「是否构成重复保险」这一侧设条件。 -/
@[legal_model]
def noticeDutyHolds (covers : List Cover) (valueFen : Nat) : Bool :=
  isDoubleInsurance covers valueFen

/-- 义务是否已履行到第一款要求的程度：条文写的是「各保险人」，故只有全部通知才算履行。 -/
@[legal_model]
def noticePerformed (covers : List Cover) (valueFen : Nat) (state : NoticeState) : Bool :=
  noticeDutyHolds covers valueFen && (state == NoticeState.notifiedAll)

/-- 不构成重复保险时没有通知义务：义务以重复保险成立为射程。 -/
theorem notice_duty_only_when_double (covers : List Cover) (valueFen : Nat)
    (h : isDoubleInsurance covers valueFen = false) : noticeDutyHolds covers valueFen = false := h

/-- 义务成立时，「通知部分保险人」与「未通知」都不是履行，只有「通知各保险人」是履行：
「各」字在履行判断上不具裁量空间。 -/
theorem notice_states_under_duty (covers : List Cover) (valueFen : Nat)
    (h : noticeDutyHolds covers valueFen = true) :
    noticePerformed covers valueFen .notifiedAll = true ∧
      noticePerformed covers valueFen .notifiedPart = false ∧
        noticePerformed covers valueFen .notifiedNone = false := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [noticePerformed, h]

/-- 无义务即无违反：义务不成立时任何履行状态都不构成违反。 -/
theorem no_duty_no_performance (covers : List Cover) (valueFen : Nat)
    (h : noticeDutyHolds covers valueFen = false) (state : NoticeState) :
    noticePerformed covers valueFen state = false := by
  simp [noticePerformed, h]

/-- 第一款只设义务，未规定违反义务的法律后果。此处如实登记「无规定」：不虚构罚则，
也不把未通知推成免除赔付、解除合同或加算利息等条文未写的效果。 -/
@[legal_model]
def noticeBreachConsequence : Option String := none

/-- 违反通知义务的法定后果为空——这是第一款的规范留白，由其他规范或合同约定填补，
本模块不代为填充。 -/
theorem notice_breach_has_no_stipulated_consequence :
    noticeBreachConsequence = none := rfl

/-! ## 六、「除合同另有约定外」的射程与两读分歧

第二款两句话：上限（总和不得超过保险价值）与默认分摊（按比例承担）。例外从句位于第二句
句首。读法甲认为它只修饰第二句，上限仍是强制规范；读法乙认为它修饰整款，约定即可突破
上限。本模块按读法甲建模，并把两读的分歧显式证成、登记为解释空白。 -/

/-- 一份分摊方案：保险人编号与应付「分」。 -/
@[legal_auxiliary "分摊方案的承载结构，本身不作出法律判断"]
structure Allocation where
  /-- 各保险人及其分摊额（分）。 -/
  shares : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- 分摊方案的合计。 -/
@[legal_model]
def allocationTotal (a : Allocation) : Nat := (a.shares.map Prod.snd).sum

/-- 分摊方案是否落在第二款第一句的上限之内。 -/
@[legal_model]
def withinValueCap (a : Allocation) (valueFen : Nat) : Bool :=
  decide (allocationTotal a ≤ valueFen)

/-- 上限是否可由约定排除。本模块取读法甲，故为「不可」。 -/
@[legal_model]
def capWaivableByAgreement : Bool := false

/-- 在给定读法下该分摊方案是否被允许。 -/
@[legal_model]
def allocationPermitted (waivable : Bool) (a : Allocation) (valueFen : Nat) : Bool :=
  if waivable then true else withinValueCap a valueFen

/-- 读法甲：合计超过保险价值的约定分摊方案不被允许——上限句是强制规范，例外从句不及于它。 -/
theorem mandatory_cap_blocks_over_value (a : Allocation) (valueFen : Nat)
    (h : valueFen < allocationTotal a) : allocationPermitted false a valueFen = false := by
  simp [allocationPermitted, withinValueCap, Nat.not_le.mpr h]

/-- 读法乙：同一方案在「上限可由约定排除」的读法下被放行。 -/
theorem waivable_cap_permits_over_value (a : Allocation) (valueFen : Nat) :
    allocationPermitted true a valueFen = true := by
  simp [allocationPermitted]

/-- **口径分歧（`interpretiveGap`）**：对合计超过保险价值的同一分摊方案，两读得出相反结论。
分歧点是「除合同另有约定外」的修饰范围，属解释空白——条文并未自相矛盾，故登记为
`interpretiveGap` 而非 `legislativeDefect`，交法学复核确定射程。本模块的定理一律按读法甲
（上限强制）陈述，读法乙仅在此处作为对照保留。 -/
theorem interpretiveGap_cap_waiver_diverges (a : Allocation) (valueFen : Nat)
    (h : valueFen < allocationTotal a) :
    allocationPermitted true a valueFen ≠ allocationPermitted false a valueFen := by
  rw [waivable_cap_permits_over_value a valueFen, mandatory_cap_blocks_over_value a valueFen h]
  decide

/-- 两读在同一方案上的分岔恰好发生在超值一侧：未超值时两读结论一致。 -/
theorem cap_readings_agree_within_value (a : Allocation) (valueFen : Nat)
    (h : allocationTotal a ≤ valueFen) : allocationPermitted false a valueFen = true := by
  simp [allocationPermitted, withinValueCap, h]

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。引文逐字取自 `corpus/insurance_law_2015_article_56.md`，
四款以空行分隔照录。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 56, "1-4"⟩
  quotation := "重复保险的投保人应当将重复保险的有关情况通知各保险人。\n\n重复保险的各保险人赔偿保险金的总和不得超过保险价值。除合同另有约定外，各保险人按照其保险金额与保险金额总和的比例承担赔偿保险金的责任。\n\n重复保险的投保人可以就保险金额总和超过保险价值的部分，请求各保险人按比例返还保险费。\n\n重复保险是指投保人对同一保险标的、同一保险利益、同一保险事故分别与两个以上保险人订立保险合同，且保险金额总和超过保险价值的保险。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (allocationPermitted, allocationTotal, capWaivableByAgreement, cappedIndemnity,
   excessOverValue, exceedsInsuredValue, isDoubleInsurance, multipleInsurers,
   noticeBreachConsequence, noticeDutyHolds, noticePerformed, refundShares,
   sameInsurableInterest, sameInsuredEvent, sameSubjectMatter, statutoryDenominator,
   statutoryShares, totalPremium, totalSumInsured, withinValueCap)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第五十六条四款的通知义务、分摊上限与比例、超额保费返还与重复保险定义"
      scopeNote := "只建模第五十六条；保险费率、保险价值核定与海上保险特别规则另属他条"
      assumptions := ["保险金额与保险费均以「分」为单位记录", "同一保险人就同一风险的保单已归并为一行"]
      externalFacts := ["各保险人的保险金额与保险费", "保险价值", "实际损失与应付保险金", "合同对分摊方式的另行约定"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.InsuranceLawDoubleInsurance
