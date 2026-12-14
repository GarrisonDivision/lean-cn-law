import CnLaw.Generated.Social.LaborLaw
import CnLaw.Semantics.Social.LaborContract.OvertimeHoursCap
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.LaborWorkingTime — 《劳动法》第 36、38、39、42 条的工时与休息建模

依据《中华人民共和国劳动法》（2018 年修正）语料 `corpus/labor_law.md`：

- 第三十六条：每日工作时间不超过八小时，**平均**每周工作时间不超过四十四小时。
- 第三十八条：用人单位应当保证劳动者每周至少休息一日。
- 第三十九条：因生产特点不能实行第三十六条、第三十八条的，经劳动行政部门批准，可以
  实行其他工作和休息办法。
- 第四十二条：三类情形下延长工作时间不受第四十一条限制。

`LaborContract/OvertimeHoursCap.lean` 已完整建模第四十一条（1 小时 / 3 小时 / 36 小时
上限与协商要件），其文件头明确不建模第四十二条。本模块补第四十二条，并给出第三十六条
两个上限的相容性算术。

建模边界：不核定实际工时（须由考勤证据确定），不判断某班次是否属于「生产特点」，
不解释「平均」的统计周期（法条未定，按调用方给定的周期周数折算）。
-/

namespace CnLaw.Semantics.LaborWorkingTime

/-! ## 一、第三十六条：两个上限及其相容性 -/

/-- 一小时的分钟数，与 `OvertimeHoursCap` 同一计量口径。 -/
@[legal_model]
def minutesPerHour : Nat := 60

/-- 第三十六条前段：每日不超过八小时。 -/
@[legal_model]
def dailyCapMinutes : Nat := 8 * minutesPerHour

/-- 第三十六条后段：平均每周不超过四十四小时。 -/
@[legal_model]
def weeklyCapMinutes : Nat := 44 * minutesPerHour

/-- 一周的日数。 -/
@[legal_model]
def daysPerWeek : Nat := 7

theorem daily_cap_is_480 : dailyCapMinutes = 480 := rfl

theorem weekly_cap_is_2640 : weeklyCapMinutes = 2640 := rfl

/-- 每日工时是否符合第三十六条前段。 -/
@[legal_auxiliary "以外部事实为输入的合规判定式，不单独构成法律模型"]
def dailyWithinCap (minutes : Nat) : Prop := minutes ≤ dailyCapMinutes

/-- 第三十六条后段是"平均"：以乘法表达"总工时不超过上限乘以周数"，避免除法舍入
    把略微超标的周期算成合规。`weeks` 为核算周期所含周数。 -/
@[legal_model]
def weeklyAverageWithinCap (totalMinutes weeks : Nat) : Prop :=
  totalMinutes ≤ weeklyCapMinutes * weeks

/-- 两个上限彼此相容：四十四小时恰等于八小时乘以五点五日。 -/
theorem caps_consistent : weeklyCapMinutes * 2 = dailyCapMinutes * 11 := by
  decide

/-- 四十四小时的周上限隐含每周工作不超过五点五个标准日，
    因此不触碰第三十八条"至少休息一日"的底线（最多工作六日）。 -/
theorem weekly_cap_leaves_rest_day : weeklyCapMinutes / dailyCapMinutes ≤ daysPerWeek - 1 := by
  decide

/-- 单周超过四十四小时本身不违反第三十六条后段：后段约束的是核算周期内的平均值。 -/
theorem single_week_over_cap_allowed (weeks : Nat) (hw : 1 < weeks) :
    weeklyAverageWithinCap (weeklyCapMinutes + dailyCapMinutes) weeks := by
  unfold weeklyAverageWithinCap weeklyCapMinutes dailyCapMinutes minutesPerHour
  omega

/-! ## 二、第三十八条：每周至少休息一日 -/

/-- 第三十八条：一周内至少一日休息，等价于工作天数不超过六日。 -/
@[legal_model]
def atLeastOneRestDay (workedDays : Nat) : Prop := workedDays ≤ daysPerWeek - 1

theorem six_working_days_satisfy : atLeastOneRestDay 6 := by
  unfold atLeastOneRestDay daysPerWeek
  decide

theorem seven_working_days_violate : ¬ atLeastOneRestDay 7 := by
  unfold atLeastOneRestDay daysPerWeek
  decide

/-- 工作天数与休息天数互补：两者之和为一周，若满足第三十八条则休息日至少一日。 -/
theorem rest_days_from_worked (worked rest : Nat) (hsum : worked + rest = daysPerWeek)
    (hworked : atLeastOneRestDay worked) : 1 ≤ rest := by
  simp only [atLeastOneRestDay, daysPerWeek] at hworked hsum ⊢
  omega

/-! ## 三、第三十九条：变通须经批准 -/

/-- 第三十九条：不能实行第三十六条、第三十八条时，须经劳动行政部门批准方可实行
    其他工作和休息办法。 -/
@[legal_model]
def alternativeWorkingTimeAllowed (approved : Bool) : Prop := approved = true

theorem alternative_needs_approval : ¬ alternativeWorkingTimeAllowed false := by
  simp [alternativeWorkingTimeAllowed]

theorem alternative_with_approval : alternativeWorkingTimeAllowed true := rfl

/-! ## 四、第四十二条：第四十一条上限的豁免情形 -/

/-- 第四十二条列举的三类豁免情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art42Ground where
  /-- 第（一）项：自然灾害、事故或其他威胁生命健康与财产安全、需紧急处理的情形。 -/
  | naturalDisasterOrAccident
  /-- 第（二）项：生产设备、交通运输线路、公共设施故障，影响生产和公众利益、必须及时抢修。 -/
  | facilityBreakdown
  /-- 第（三）项：法律、行政法规规定的其他情形。 -/
  | otherStatutoryGround
  deriving DecidableEq, Repr

/-- 一项加班安排所援引的豁免依据；`none` 表示不属于第四十二条任何情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure OvertimeFact where
  ground : Option Art42Ground
  dailyMinutes : Nat
  monthlyMinutes : Nat
  deriving DecidableEq, Repr

/-- 第四十一条的上限是否仍适用于该加班安排。 -/
@[legal_model]
def art41CapsApply (f : OvertimeFact) : Bool := f.ground.isNone

/-- 第四十二条的三类情形加上"不属于任何一类"，构成对全部加班事实的划分：
    不存在第四类豁免。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art42_grounds_partition (f : OvertimeFact) :
    f.ground = none ∨ f.ground = some .naturalDisasterOrAccident ∨
      f.ground = some .facilityBreakdown ∨ f.ground = some .otherStatutoryGround := by
  obtain ⟨g, d, m⟩ := f
  cases g with
  | none => exact Or.inl rfl
  | some gr =>
      cases gr with
      | naturalDisasterOrAccident => exact Or.inr (Or.inl rfl)
      | facilityBreakdown => exact Or.inr (Or.inr (Or.inl rfl))
      | otherStatutoryGround => exact Or.inr (Or.inr (Or.inr rfl))

/-- 援引任一第四十二条情形时，第四十一条的上限不再适用。 -/
theorem art42_suspends_caps (f : OvertimeFact) (g : Art42Ground) (h : f.ground = some g) :
    art41CapsApply f = false := by
  unfold art41CapsApply
  rw [h]
  rfl

/-- 不援引任何第四十二条情形时，第四十一条上限照常适用。 -/
theorem art41_caps_default (f : OvertimeFact) (h : f.ground = none) :
    art41CapsApply f = true := by
  unfold art41CapsApply
  rw [h]
  rfl

/-- 第四十二条只解除第四十一条的上限与协商限制，不改变上限数值本身：
    同一上限值仍由 `OvertimeHoursCap` 的月上限常量给出。 -/
theorem art42_does_not_change_monthly_cap :
    CnLaw.Semantics.OvertimeHoursCap.monthlyCapMinutes = 36 * minutesPerHour := by
  unfold CnLaw.Semantics.OvertimeHoursCap.monthlyCapMinutes minutesPerHour
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨36, 0⟩, "1"⟩
  quotation := "国家实行劳动者每日工作时间不超过八小时、平均每周工作时间不超过四十四小时的工时制度。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (alternativeWorkingTimeAllowed, art41CapsApply, atLeastOneRestDay, dailyCapMinutes, daysPerWeek, minutesPerHour, weeklyAverageWithinCap, weeklyCapMinutes)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 36、38、39、42 条核对标准工时、休息日与例外"
      scopeNote := "两个工时限量为并存上限，第 38 条休息日要求与第 42 条例外分别核对"
      assumptions := ["日工时与周平均工时分别计算，不互相折算"]
      externalFacts := ["每日实际工时、每周平均工时与休息日安排"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborWorkingTime
