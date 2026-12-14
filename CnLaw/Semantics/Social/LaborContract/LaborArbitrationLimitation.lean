import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Procedural.LaborArbitrationLaw
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.LaborArbitrationLimitation — 仲裁时效与裁决期限的跨法变更

《劳动法》（1994，2018 修正）与《劳动争议调解仲裁法》（2007，2008-05-01 施行）对同一
制度给出不同参数，后者是前者的后法：

| 事项 | 劳动法 | 劳动争议调解仲裁法 |
|---|---|---|
| 申请仲裁的时效期间 | 第 82 条：六十日 | 第 27 条第 1 款：一年 |
| 时效起算点 | 第 82 条：劳动争议发生之日 | 第 27 条第 1 款：知道或应当知道权利被侵害之日 |
| 中断与中止 | 无规定 | 第 27 条第 2、3 款：中断重新计算、中止继续计算 |
| 拖欠劳动报酬 | 无特别规定 | 第 27 条第 4 款：劳动关系存续期间不受一年限制 |
| 裁决期限 | 第 82 条：一般六十日内 | 第 43 条：四十五日内，可延十五日 |

本模块只核对参数与起算点差异，不判断某个具体争议适用哪一部法（属法律适用问题，
须由有权机关认定），也不核定「知道或应当知道」的时点（属事实认定）。

建模边界：`elapsed` 为自相应起算点起已经过的天数，由调用方按证据确定。
-/

namespace CnLaw.Semantics.LaborArbitrationLimitation

/-! ## 一、时效期间：六十日与一年 -/

/-- 《劳动法》第 82 条的六十日。 -/
@[legal_model]
def art82LimitDays : Nat := 60

/-- 《劳动争议调解仲裁法》第 27 条第 1 款的一年，按 365 日计。 -/
@[legal_model]
def art27LimitDays : Nat := 365

/-- 时效起算点。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive AccrualPoint where
  /-- 《劳动法》第 82 条：劳动争议发生之日。 -/
  | disputeOccurred
  /-- 《劳动争议调解仲裁法》第 27 条第 1 款：知道或应当知道权利被侵害之日。 -/
  | rightInfringedKnown
  deriving DecidableEq, Repr

/-- 各起算点对应的时效期间。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def limitDays : AccrualPoint → Nat
  | .disputeOccurred => art82LimitDays
  | .rightInfringedKnown => art27LimitDays

/-- 时效是否已过（严格超过期间）。 -/
@[legal_model]
def expired (p : AccrualPoint) (elapsedDays : Nat) : Prop := limitDays p < elapsedDays

/-- 后法把期间延长了 305 日。 -/
theorem extension_days : art27LimitDays - art82LimitDays = 305 := rfl

/-- 存在这样一批案件：按《劳动法》第 82 条已过时效，按《劳动争议调解仲裁法》第 27 条
    仍在期间内。取第 100 日为例。 -/
theorem window_widened :
    ∃ e : Nat, expired .disputeOccurred e ∧ ¬ expired .rightInfringedKnown e := by
  refine ⟨100, ?_, ?_⟩
  · unfold expired limitDays art82LimitDays
    decide
  · unfold expired limitDays art27LimitDays
    decide

/-- 反向不可能：按一年期间已过时效的，按六十日期间必然也早已过。 -/
theorem one_year_expired_implies_sixty_days_expired (e : Nat) :
    expired .rightInfringedKnown e → expired .disputeOccurred e := by
  simp only [expired, limitDays, art82LimitDays, art27LimitDays]
  omega

/-- 从两个起算点分别计算时，一年期间的剩余可用天数不少于六十日期间的剩余可用天数。 -/
@[legal_model]
def remainingFromDispute (elapsed : Nat) : Nat := art82LimitDays - elapsed

@[legal_model]
def remainingFromKnowledge (elapsed : Nat) : Nat := art27LimitDays - elapsed

theorem knowledge_clock_more_generous (e : Nat) :
    remainingFromDispute e ≤ remainingFromKnowledge e := by
  unfold remainingFromDispute remainingFromKnowledge art82LimitDays art27LimitDays
  omega

/-! ## 二、中断与中止：后法新增的两种停止计算事由 -/

/-- 第 27 条第 2 款：时效因主张权利、请求救济或对方同意履行而中断，从中断时起重新计算。
    中断日已过 `elapsed` 日时，剩余可用期间按重新计算计。 -/
@[legal_model]
def remainingAfterInterruption (elapsed interruptionDay : Nat) : Nat :=
  interruptionDay + art27LimitDays - elapsed

/-- 中断不会缩短可用期间。 -/
theorem interruption_extends_capacity (e i : Nat) (h : e ≤ i) :
    art27LimitDays - e ≤ remainingAfterInterruption e i := by
  unfold remainingAfterInterruption
  omega

/-- 第 27 条第 3 款：中止期间不计入时效，原因消除后继续计算，故可用期间按中止天数顺延。 -/
@[legal_model]
def remainingAfterSuspension (elapsed suspensionDays : Nat) : Nat :=
  art27LimitDays + suspensionDays - elapsed

theorem suspension_extends_capacity (e s : Nat) :
    art27LimitDays - e ≤ remainingAfterSuspension e s := by
  unfold remainingAfterSuspension
  omega

/-! ## 三、拖欠劳动报酬的特殊规则 -/

/-- 第 27 条第 4 款：劳动关系存续期间因拖欠劳动报酬发生争议不受一年限制；
    劳动关系终止的，自终止之日起一年内提出。 -/
@[legal_model]
def withinLimitation (stillEmployed isWageArrear : Bool) (elapsed : Nat) : Prop :=
  (stillEmployed = true ∧ isWageArrear = true) ∨ elapsed ≤ art27LimitDays

/-- 在职期间主张拖欠劳动报酬，不受一年时效限制，经过多久都在期间内。 -/
theorem wage_arrear_exempt_while_employed (e : Nat) : withinLimitation true true e :=
  Or.inl ⟨rfl, rfl⟩

/-- 非劳动报酬争议超过一年即不在期间内。 -/
theorem ordinary_claim_needs_timeliness (e : Nat) (h : art27LimitDays < e) :
    ¬ withinLimitation false false e := by
  intro hc
  rcases hc with ⟨h1, _⟩ | h2
  · exact Bool.false_ne_true h1
  · omega

/-- 劳动关系终止后，拖欠劳动报酬争议回到一年期间。 -/
theorem termination_starts_one_year_clock (e : Nat) (h : art27LimitDays < e) :
    ¬ withinLimitation false true e := by
  intro hc
  rcases hc with ⟨h1, _⟩ | h2
  · exact Bool.false_ne_true h1
  · omega

/-! ## 四、裁决期限：六十日与"四十五日加十五日" -/

/-- 《劳动法》第 82 条的裁决期限：一般六十日内。 -/
@[legal_model]
def art82AwardDays : Nat := 60

/-- 《劳动争议调解仲裁法》第 43 条的基础裁决期限。 -/
@[legal_model]
def art43AwardDays : Nat := 45

/-- 第 43 条允许的延期上限。 -/
@[legal_model]
def art43MaxExtensionDays : Nat := 15

/-- 基础期限被缩短，但加上法定延期后与旧法的一般期限完全相同。 -/
theorem award_ceiling_unchanged : art43AwardDays + art43MaxExtensionDays = art82AwardDays := by
  decide

theorem base_award_period_shortened : art43AwardDays < art82AwardDays := by
  decide

/-- 延期不是无限：任何合法裁决期限都不超过六十日。 -/
theorem award_never_exceeds_sixty (extra : Nat) (h : extra ≤ art43MaxExtensionDays) :
    art43AwardDays + extra ≤ art82AwardDays := by
  unfold art43AwardDays art43MaxExtensionDays art82AwardDays at *
  omega

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨82, 0⟩, "1"⟩
  quotation := "提出仲裁要求的一方应当自劳动争议发生之日起六十日内向劳动争议仲裁委员会提出书面申请。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art27LimitDays, art43AwardDays, art43MaxExtensionDays, art82AwardDays, art82LimitDays, expired, remainingAfterInterruption, remainingAfterSuspension, remainingFromDispute, remainingFromKnowledge, withinLimitation)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 82 条与《劳动争议调解仲裁法》第 27、43 条核对时效与裁决期限"
      scopeNote := "第 82 条的六十日已被后法一年期间取代，两口径并列呈现并登记待复核"
      assumptions := ["时效期间按日计，起算点由条文指定的法律事实确定"]
      externalFacts := ["起算点、已经过天数与是否申请过仲裁"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborArbitrationLimitation
