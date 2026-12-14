import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Social.LaborContract.MaternityLeave

/-!
# CnLaw.Semantics.LaborLawWomenMinors — 《劳动法》第七章女职工和未成年工特殊保护

依据《中华人民共和国劳动法》（2018 年修正）语料 `corpus/labor_law.md` 第 283 行至第 301 行逐条核对：

- 第五十八条：国家对女职工和未成年工实行特殊劳动保护；未成年工指年满十六周岁未满十八周岁的劳动者。
- 第五十九条：禁止安排女职工从事矿山井下、国家规定的第四级体力劳动强度的劳动和其他禁忌从事的劳动（三类）。
- 第六十条：经期不得安排高处、低温、冷水作业和国家规定的第三级体力劳动强度的劳动（四类）。
- 第六十一条：孕期不得安排第三级体力劳动强度的劳动和孕期禁忌从事的劳动；怀孕七个月以上不得延长工作时间和夜班劳动。
- 第六十二条：女职工生育享受不少于九十天的产假。
- 第六十三条：哺乳未满一周岁婴儿期间不得安排第三级体力劳动强度的劳动和哺乳期禁忌从事的其他劳动，不得延长工作时间和夜班劳动。
- 第六十四条：未成年工不得从事矿山井下、有毒有害、国家规定的第四级体力劳动强度的劳动和其他禁忌从事的劳动（四类）。
- 第六十五条：用人单位应当对未成年工定期进行健康检查。

## 与既有模块的分工

- `MaternityLeave.lean` 建模《女职工劳动保护特别规定》第七条第一款：生育产假基准 98 天、难产加 15 天、
  多胞胎每多一名婴儿加 15 天。本模块第六十二条的「九十天」是**劳动法下限**，
  与九十八日基准相差 8 天。二者是实质差异而非重复：`ninety_days_gap` 显式证明
  九十天满足劳动法下限但不满足特别规定基准，任一口径不能替代另一口径的判断。
- `AbortionLeaveDays.lean` 建模第七条第二款流产产假（未满 4 个月 15 天、满 4 个月 42 天）。
  劳动法第七章无流产产假条款，本模块不涉及，亦不重复其分档算术。
- `BreastfeedingProtection.lean` 建模《特别规定》第九条：每日哺乳时间与两项排班禁令，
  周岁边界以「已满月龄 12」表示。本模块第六十三条复用同一周岁口径，但规范内容不同
  （第六十三条是禁止性劳动范围加两项排班禁令，不含每日哺乳时间），故不重复建模哺乳时间义务。
- `ChildLaborHiring.lean` 建模《禁止使用童工规定》与劳动法第十五条：未满十六周岁的招用禁止。
  本模块第五十八条第二款只界定「未成年工」年龄区间，二者边界互补：
  未满十六周岁者不是未成年工而是童工，由 `age_boundaries` 与 `minor_iff` 固定。
- `WomenWorkerPenalty.lean` 建模《特别规定》罚则与本模块无重叠：本模块不建模法律责任。

## 建模边界

1. 「国家规定的第四级体力劳动强度」「第三级体力劳动强度」「有毒有害」「禁忌从事的劳动」的具体目录
   属国家技术标准（体力劳动强度分级与各专项禁忌目录），本模块只以等级数 `intensity` 与布尔标记
   接收外部定级结果，不建模目录内容，也不判断具体岗位的定级。
2. 孕月数、婴儿月龄、是否处于经期属外部事实（医学认定），模型以 `Nat` 或 `Stage` 接收，不作推定；
   同一女职工同时处于孕期与哺乳期的情形不在本条文字射程内，本模块不合并建模。
3. 第六十五条的「定期」间隔由《未成年工特殊保护规定》等另行规定，劳动法未定数值，
   模型以外部给定的间隔天数 `interval` 为参数，不内置周期。
4. 不建模法律责任（第九十五条）与行政处罚幅度，不建模第五十九条至第六十四条各「其他禁忌」目录的兜底范围。
-/

namespace CnLaw.Semantics.LaborLawWomenMinors

open CnLaw

/-! ## 一、第五十八条：保护主体与未成年工年龄边界 -/

/-- 劳动者按第五十八条第二款划分的三类年龄区间。未满十六周岁者是童工（第十五条禁止招用），
不是本章的未成年工。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive WorkerClass where
  | child
  | minor
  | adult
  deriving DecidableEq, Repr

/-- 第五十八条第二款「年满十六周岁未满十八周岁」的区间判定：十六周岁含，十八周岁不含。 -/
@[legal_model]
def classify (age : Nat) : WorkerClass :=
  if age < 16 then .child else if age < 18 then .minor else .adult

/-- 年龄边界定理：十五周岁为童工，十六周岁与十七周岁为未成年工，十八周岁起为成年工。
若区间被写成「十六周岁以上十八周岁以下」（不含十六）或「未满十九周岁」，本定理即失败。 -/
theorem age_boundaries :
    classify 15 = .child ∧ classify 16 = .minor ∧ classify 17 = .minor ∧
      classify 18 = .adult := by decide

/-- 未成年工区间刻画：`classify` 判定为未成年工当且仅当年满十六周岁且未满十八周岁。
下界含、上界不含的写法在此固定，改动任一界都会使本定理失败。 -/
theorem minor_iff (age : Nat) : classify age = .minor ↔ 16 ≤ age ∧ age < 18 := by
  by_cases h16 : age < 16
  · have hc : classify age = .child := by simp [classify, h16]
    rw [hc]; simp; omega
  · by_cases h18 : age < 18
    · have hm : classify age = .minor := by simp [classify, h16, h18]
      rw [hm]; simp; omega
    · have ha : classify age = .adult := by simp [classify, h16, h18]
      rw [ha]; simp; omega

/-- 第五十八条第一款的主体范围：女职工，或经第二款界定的未成年工。 -/
@[legal_model]
def protectionApplies (female : Bool) (age : Nat) : Bool :=
  female || decide (classify age = .minor)

/-- 第一款主体范围刻画：特殊保护及于女职工或未成年工，二者为择一关系，
不要求同时具备。男性成年工不在范围内。 -/
theorem protection_iff (female : Bool) (age : Nat) :
    protectionApplies female age = true ↔ female = true ∨ (16 ≤ age ∧ age < 18) := by
  simp [protectionApplies, minor_iff]

/-- 男性成年工不在第五十八条的保护范围内：成年这一事实本身足以排除主体资格。 -/
theorem adult_male_not_protected (age : Nat) (h : 18 ≤ age) :
    protectionApplies false age = false := by
  have hnot : ¬ (16 ≤ age ∧ age < 18) := by omega
  simp [protectionApplies, minor_iff, hnot]

/-! ## 二、岗位事实与第五十九条至第六十四条的禁令 -/

/-- 岗位事实。体力劳动强度以国家标准分级数 `intensity` 表示（0 表示尚未定级）；
四项禁忌标记与两项排班事实均由外部核定，本模块不判断其成立与否。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Job where
  /-- 矿山井下作业 -/
  undergroundMine : Bool
  /-- 高处作业 -/
  highPlace : Bool
  /-- 低温作业 -/
  lowTemperature : Bool
  /-- 冷水作业 -/
  coldWater : Bool
  /-- 有毒有害作业 -/
  toxic : Bool
  /-- 体力劳动强度等级，按国家标准分 1 至 4 级，0 表示尚未定级 -/
  intensity : Nat
  /-- 孕期禁忌从事的劳动（目录属国家技术标准，外部核定） -/
  pregnancyTaboo : Bool
  /-- 哺乳期禁忌从事的其他劳动（目录属国家技术标准，外部核定） -/
  nursingTaboo : Bool
  /-- 其他禁忌从事的劳动（目录属国家技术标准，外部核定） -/
  otherTaboo : Bool
  /-- 该岗位需要延长工作时间 -/
  extendedHours : Bool
  /-- 该岗位属夜班劳动 -/
  nightShift : Bool
  deriving DecidableEq, Repr

/-- 只含体力劳动强度等级、其余事实一律为否的基准岗位，用于隔离等级边界。 -/
@[legal_model]
def baseline (intensity : Nat) : Job :=
  { undergroundMine := false, highPlace := false, lowTemperature := false, coldWater := false,
    toxic := false, intensity := intensity, pregnancyTaboo := false, nursingTaboo := false,
    otherTaboo := false, extendedHours := false, nightShift := false }

/-- 需延长工作时间且属夜班劳动、体力劳动强度一级的岗位。 -/
@[legal_model]
def nightJob : Job := { baseline 1 with extendedHours := true, nightShift := true }

/-- 仅属有毒有害作业、体力劳动强度一级的岗位。 -/
@[legal_model]
def toxicJob : Job := { baseline 1 with toxic := true }

/-- 第五十九条：女职工无条件禁止的三类劳动——矿山井下、第四级体力劳动强度、其他禁忌。 -/
@[legal_model]
def art59Bans (j : Job) : Bool :=
  j.undergroundMine || decide (4 ≤ j.intensity) || j.otherTaboo

/-- 第六十条：经期禁止的四类作业——高处、低温、冷水、第三级体力劳动强度。 -/
@[legal_model]
def art60Bans (j : Job) : Bool :=
  j.highPlace || j.lowTemperature || j.coldWater || decide (3 ≤ j.intensity)

/-- 第六十一条：孕期禁止第三级体力劳动强度与孕期禁忌劳动；怀孕七个月以上另禁延长工作时间和夜班。 -/
@[legal_model]
def art61Bans (months : Nat) (j : Job) : Bool :=
  decide (3 ≤ j.intensity) || j.pregnancyTaboo ||
    (decide (7 ≤ months) && (j.extendedHours || j.nightShift))

/-- 第六十三条：哺乳未满一周岁婴儿期间禁止第三级体力劳动强度、哺乳期禁忌劳动、延长工作时间和夜班。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def art63Bans (infantMonths : Nat) (j : Job) : Bool :=
  decide (infantMonths < 12) &&
    (decide (3 ≤ j.intensity) || j.nursingTaboo || j.extendedHours || j.nightShift)

/-- 第六十四条：未成年工禁止的四类劳动——矿山井下、有毒有害、第四级体力劳动强度、其他禁忌。 -/
@[legal_model]
def art64Bans (j : Job) : Bool :=
  j.undergroundMine || j.toxic || decide (4 ≤ j.intensity) || j.otherTaboo

/-- 女职工所处的生理阶段。孕月数与婴儿月龄是外部医学事实，模型不推定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Stage where
  /-- 不处于经期、孕期、哺乳期，仅受第五十九条约束 -/
  | ordinary
  /-- 经期 -/
  | menstruation
  /-- 孕期，`months` 为已怀孕月数 -/
  | pregnancy (months : Nat)
  /-- 哺乳期，`infantMonths` 为所哺乳婴儿已满月龄 -/
  | nursing (infantMonths : Nat)
  deriving DecidableEq, Repr

/-- 第六十条、第六十一条、第六十三条的阶段禁令：各条只在其对应阶段生效。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def stageBans : Stage → Job → Bool
  | .ordinary, _ => false
  | .menstruation, j => art60Bans j
  | .pregnancy m, j => art61Bans m j
  | .nursing k, j => art63Bans k j

/-- 女职工在某阶段的岗位是否被禁止：第五十九条的无条件禁令与阶段禁令并合。 -/
@[legal_model]
def femaleForbidden (s : Stage) (j : Job) : Bool := art59Bans j || stageBans s j

/-- 未成年工岗位是否被第六十四条禁止。第六十五条的定期健康检查是独立义务，不并入本判定。 -/
@[legal_model]
def minorForbidden (j : Job) : Bool := art64Bans j

/-! ## 三、第五十九条至第六十一条：劳动强度等级与阶段边界 -/

/-- 第五十九条的禁令不因生理阶段退出：一旦落入矿山井下、第四级或其他禁忌，
该女职工在任何阶段均不得被安排。这是第五十九条与第六十条、第六十一条、第六十三条的关键区别。 -/
theorem art59_independent_of_stage (s : Stage) (j : Job) (h : art59Bans j = true) :
    femaleForbidden s j = true := by
  simp [femaleForbidden, h]

/-- 劳动强度等级阶梯：二级在第五十九条与第六十条下均不禁止；三级只触发第六十条的经期禁令
（第五十九条仍不禁止）；四级同时触发两条。若门槛写成「三级以上即适用第五十九条」，
本定理的第三个合取项即失败。 -/
theorem intensity_ladder :
    art59Bans (baseline 2) = false ∧ art60Bans (baseline 2) = false ∧
      art59Bans (baseline 3) = false ∧ art60Bans (baseline 3) = true ∧
      art59Bans (baseline 4) = true ∧ art60Bans (baseline 4) = true := by decide

/-- 第六十条的禁令限于经期：同一岗位在经期之外（且不触发第五十九条）不被禁止。
若把经期禁令误当作常设禁令，本定理即失败。 -/
theorem menstruation_confined (j : Job) (hm : j.undergroundMine = false)
    (hi : j.intensity < 4) (ho : j.otherTaboo = false) :
    femaleForbidden .ordinary j = false := by
  have h59 : art59Bans j = false := by
    unfold art59Bans
    rw [hm, ho]
    simp [Nat.not_le.mpr hi]
  simp [femaleForbidden, stageBans, h59]

/-- 第三级体力劳动强度的孕期禁令自怀孕第一个月起即生效，与孕月数无关。
若把三级门槛误设为四级，或误加「七个月以上」的时限前提，本定理即失败。 -/
theorem pregnancy_intensity_three_any_month (m : Nat) : art61Bans m (baseline 3) = true := by
  simp [art61Bans, baseline]

/-- 孕月边界定理：怀孕六个月时，仅需延长工作时间与夜班劳动的岗位仍可安排；
怀孕七个月起同一岗位被禁止。七个月是第六十一条第二句的边界值。 -/
theorem late_pregnancy_boundary :
    femaleForbidden (.pregnancy 6) nightJob = false ∧
      femaleForbidden (.pregnancy 7) nightJob = true ∧
      femaleForbidden (.pregnancy 8) nightJob = true := by decide

/-- 怀孕未满七个月时，两项排班禁令不生效；此时只按第三级体力劳动强度与孕期禁忌判断。
若把七个月写成六个月或八个月，本定理或 `late_pregnancy_boundary` 即失败。 -/
theorem schedule_ban_before_seven_months (m : Nat) (j : Job) (hm : m < 7)
    (hi : j.intensity < 3) (hp : j.pregnancyTaboo = false) : art61Bans m j = false := by
  unfold art61Bans
  rw [hp]
  simp [Nat.not_le.mpr hm, Nat.not_le.mpr hi]

/-! ## 四、第六十二条：九十天产假下限与《特别规定》九十八日基准的差异 -/

/-- 第六十二条的产假下限：不少于九十天。 -/
@[legal_model]
def statutoryMaternityDays : Nat := 90

/-- 依第六十二条判断一份产假天数是否满足下限。 -/
@[legal_model]
def laborLawLeaveFloor (days : Nat) : Bool := decide (statutoryMaternityDays ≤ days)

/-- 《女职工劳动保护特别规定》第七条第一款的生育产假基准，取自 `MaternityLeave.totalDays`（单胎顺产）。 -/
@[legal_model]
def specialRegulationBaseDays : Nat :=
  (CnLaw.Semantics.MaternityLeave.totalDays 1 false).getD 0

/-- 依《特别规定》基准判断一份产假天数是否满足。 -/
@[legal_model]
def specialRegulationBase (days : Nat) : Bool := decide (specialRegulationBaseDays ≤ days)

/-- 劳动法第六十二条的九十天与特别规定第七条的九十八天分属两个规范层次：
劳动法第六十二条设定「不少于九十天」的法律下限，特别规定第七条的九十八天是行政法规在该下限
之上给出的基准，二者相差八天。九十天满足法律下限但不满足行政法规基准；八十九天两边都不满足；
九十八天两边都满足。

这不是立法漏洞：上位法设下限、下位法在其上提高标准是合法的规范关系，「产假 90 日」
与「产假 98 日」因此不是同一规则的不同表述，而是两个层次各自有效的两条标准。 -/
theorem ninety_days_gap :
    statutoryMaternityDays = 90 ∧ specialRegulationBaseDays = 98 ∧
      laborLawLeaveFloor 89 = false ∧ laborLawLeaveFloor 90 = true ∧
      specialRegulationBase 90 = false ∧ specialRegulationBase 98 = true ∧
      specialRegulationBaseDays - statutoryMaternityDays = 8 := by decide

/-- 第六十二条只设下限不设上限：任何不少于九十天的天数均满足本条，包括远超九十八天的约定。
下限性质由本定理固定，防止把九十天误建模为固定天数。 -/
theorem floor_is_lower_bound_only (days : Nat) (h : 90 ≤ days) :
    laborLawLeaveFloor days = true := by
  simp [laborLawLeaveFloor, statutoryMaternityDays, h]

/-! ## 五、第六十三条：哺乳未满一周岁的周岁边界 -/

/-- 周岁边界定理：婴儿十一个月时，需延长工作时间与夜班劳动的岗位被禁止；
满十二个月（到达第一个周岁生日）后同一岗位不再受第六十三条约束，
第三级体力劳动强度岗位同时解禁（此时仍受第五十九条约束，但三级不触发）。
若把「未满一周岁」写成「未满六个月」或「未满两周岁」，本定理即失败。 -/
theorem nursing_infant_boundary :
    femaleForbidden (.nursing 11) nightJob = true ∧
      femaleForbidden (.nursing 12) nightJob = false ∧
      femaleForbidden (.nursing 12) (baseline 3) = false := by decide

/-- 哺乳期内只要触及哺乳期禁忌劳动，无论体力劳动强度与排班事实如何合成，均被禁止。
本定理不依赖强度等级，与 `nursing_infant_boundary` 互补。 -/
theorem nursing_ban_until_first_birthday (k : Nat) (j : Job) (hk : k < 12)
    (h : j.nursingTaboo = true) : femaleForbidden (.nursing k) j = true := by
  have h63 : art63Bans k j = true := by
    unfold art63Bans
    rw [h]
    simp [hk]
  simp [femaleForbidden, stageBans, h63]

/-! ## 六、第六十四条：未成年工禁令与女职工禁令的列举差异 -/

/-- 第六十四条的禁令集合包含第五十九条的全部三类：矿山井下、第四级体力劳动强度、其他禁忌
对未成年工同样禁止。因此凡女职工被禁止的岗位，未成年工也被禁止。 -/
theorem art64_superset_art59 (j : Job) (h : art59Bans j = true) : art64Bans j = true := by
  unfold art59Bans at h
  unfold art64Bans
  grind

/-- 列举差异定理（第六十四条 vs 第五十九条）：仅属有毒有害、体力劳动强度一级的岗位，
对未成年工是禁止的，对女职工的第五十九条列举中却没有「有毒有害」一项。
这**只是条文字面列举的差异**，不能反推女职工可以从事有毒有害作业——该类作业仍可能被
「其他禁忌从事的劳动」目录覆盖，目录范围由外部核定，本模块不建模。 -/
theorem toxic_only_asymmetry :
    minorForbidden toxicJob = true ∧ art59Bans toxicJob = false := by decide

/-! ## 七、第六十五条：未成年工定期健康检查 -/

/-- 第六十五条的义务主体范围：定期健康检查义务只及于未成年工。
成年劳动者不在本条射程内（其健康检查由其他规范调整）。 -/
@[legal_model]
def healthCheckDutyApplies (age : Nat) : Bool := decide (classify age = .minor)

/-- 义务范围刻画：定期健康检查义务成立当且仅当劳动者年满十六周岁且未满十八周岁。
与第五十八条第二款的年龄区间严格一致。 -/
theorem health_check_duty_iff (age : Nat) :
    healthCheckDutyApplies age = true ↔ 16 ≤ age ∧ age < 18 := by
  simp [healthCheckDutyApplies, minor_iff]

/-- 第六十五条的到期判定：从未检查即到期；已检查则距上次检查的天数达到核定周期即到期。
周期数值由外部规定给定，本函数只做比较。 -/
@[legal_model]
def checkDue (intervalDays : Nat) (sinceLastCheck : Option Nat) : Bool :=
  match sinceLastCheck with
  | none => true
  | some d => decide (intervalDays ≤ d)

/-- 到期判定刻画：未检查过，或距上次检查的天数不少于核定周期，即为应当检查。
反向蕴含保证不会把周期内的检查误判为到期。 -/
theorem check_due_iff (interval : Nat) (since : Option Nat) :
    checkDue interval since = true ↔ since = none ∨ ∃ d, since = some d ∧ interval ≤ d := by
  cases since with
  | none => simp [checkDue]
  | some d =>
    constructor
    · intro h
      exact Or.inr ⟨d, rfl, of_decide_eq_true (by simpa [checkDue] using h)⟩
    · rintro (h | ⟨d', he, hle⟩)
      · exact absurd h (by simp)
      · cases he
        simpa [checkDue] using decide_eq_true hle

/-- 周期边界算例：核定周期 365 天时，从未检查与恰好满 365 天均到期，364 天未到期。
若把「定期」写成固定天数而不作比较，本定理即失败。 -/
theorem check_due_boundary :
    checkDue 365 none = true ∧ checkDue 365 (some 364) = false ∧
      checkDue 365 (some 365) = true := by
  decide

/-! ## 八、第七章结构覆盖 -/

/-- 第七章八条在生成骨架中的登记表。 -/
@[legal_model]
def chapterSeven : List Sec :=
  [CnLaw.Generated.LaborLaw.sec_58, CnLaw.Generated.LaborLaw.sec_59,
   CnLaw.Generated.LaborLaw.sec_60, CnLaw.Generated.LaborLaw.sec_61,
   CnLaw.Generated.LaborLaw.sec_62, CnLaw.Generated.LaborLaw.sec_63,
   CnLaw.Generated.LaborLaw.sec_64, CnLaw.Generated.LaborLaw.sec_65]

/-- 结构覆盖：第七章条号连续为 58 至 65，八条均为现行有效；其中只有第五十八条分两款
（第一款保护主体、第二款未成年工定义），其余七条各一款。骨架若增删条款或改变款数，本定理即失败。 -/
theorem chapter_seven_registered :
    chapterSeven.map (fun s => s.articleNo) = [58, 59, 60, 61, 62, 63, 64, 65] ∧
      chapterSeven.all (fun s => s.status == Status.inForce) = true ∧
      (chapterSeven.filter (fun s => s.subs.length == 2)).map (fun s => s.articleNo) =
        [58] := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨58, 0⟩, "1"⟩
  quotation := "国家对女职工和未成年工实行特殊劳动保护。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art59Bans, art60Bans, art61Bans, art64Bans, baseline, chapterSeven, checkDue, classify, femaleForbidden, healthCheckDutyApplies, laborLawLeaveFloor, minorForbidden, nightJob, protectionApplies, specialRegulationBase, specialRegulationBaseDays, statutoryMaternityDays, toxicJob)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 58 至 65 条核对女职工与未成年工的特殊保护"
      scopeNote := "第 58 条为总括条款，具体禁止性规定见第 59 至 65 条"
      assumptions := ["性别与年龄分支分别判定，不合并为同一门槛"]
      externalFacts := ["劳动者性别、年龄、所从事工种与劳动强度"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawWomenMinors
