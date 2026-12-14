import CnLaw.Generated.Social.LaborLaw
import CnLaw.Semantics.Social.LaborContract.OvertimeHoursCap
import CnLaw.Semantics.Social.LaborContract.LaborWorkingTime
import CnLaw.Semantics.Social.LaborContract.Overtime
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.LaborLawWorkingHoursSupplement — 《劳动法》第 37、40、43、45 条的补充建模与第 44 条桥接

依据《中华人民共和国劳动法》（1994 年 7 月 5 日通过，2009 年、2018 年两次修正）语料
`corpus/labor_law.md` 第四章「工作时间和休息休假」（第 191 行起）逐条核读：

- 第三十七条：对实行计件工作的劳动者，用人单位应当根据本法第三十六条规定的工时制度
  合理确定其劳动定额和计件报酬标准。
- 第四十条：用人单位在下列节日期间应当依法安排劳动者休假：（一）元旦；（二）春节；
  （三）国际劳动节；（四）国庆节；（五）法律、法规规定的其他休假节日。
- 第四十三条：用人单位不得违反本法规定延长劳动者的工作时间。
- 第四十五条：国家实行带薪年休假制度；劳动者连续工作一年以上的，享受带薪年休假，
  具体办法由国务院规定。

## 与三个既有模块的分工

| 模块 | 负责条款 | 本模块与之的关系 |
| --- | --- | --- |
| `LaborWorkingTime.lean` | 第 36 条（480 分钟日上限 / 2640 分钟平均周上限）、第 38 条（每周至少休息一日）、第 39 条（变通须经批准）、第 42 条（三情形豁免且穷尽） | 直接引用 `dailyCapMinutes`、`weeklyCapMinutes`、`Art42Ground`；第 37 条的「标准工时」与第 43 条的第 42 条豁免均以此为唯一口径，不重定义 |
| `OvertimeHoursCap.lean` | 第 41 条（1 小时 / 3 小时 / 36 小时上限、协商与健康要件、`assessOvertimeLegality` 三值判定） | 第 43 条整段复用 `OvertimeSchedule` 与 `assessOvertimeLegality` 的 `lawful` 结论作为「第 41 条要件已满足」的判据，不复制任何第 41 条常量或判定分支 |
| `Overtime.lean` | 第 44 条（150% / 200% / 300%，以 `rateTwice` 的「两倍倍数」承载，含补休分支为零） | 本模块不重写加班费规则，只新增桥接定理：本模块声明的百分比常量与 `rateTwice` 的倍数常量逐一相同，并在金额层对上 `minimumFen` |
| 本模块 | 第 37、40、43、45 条 | 第 37 条计件定额与标准工时的一致性算术；第 40 条节日列举的封闭 / 开放之分；第 43 条对第 41、42 条及第七章延长禁止的上位约束；第 45 条年休假门槛的边界 |

第 36、38、39、41、42、44 条的既有定义与定理一律不改写，本模块只做补充与桥接。

## 建模边界

- 第 37 条：只建「定额不得超过标准工时内可完成量」这一算术一致性。定额的「合理」、
  计件报酬标准的工资水平、按件折算的加班费属外部核定，不在本模块。
- 第 40 条：只建列举结构（前四项封闭、第五项开放）与两种读法可证的差别。具体放假日期、
  调休与连休安排由国务院办公厅逐年通知确定，不在本模块。
- 第 43 条：只建「延长工时须有第 41 条要件、或第 42 条豁免、或第 39 条批准的变通办法」
  这一上位约束，以及第 61 条第 2 款 / 第 63 条对特定劳动者的延长禁止；个案事实认定
  （是否存在生产经营需要、是否确属紧急情形）不听证。
- 第 45 条：只建「连续工作满一年」的门槛及其边界（365 日满足、364 日不满足）。
  年休假天数由《职工带薪年休假条例》规定，不在本法，也不在本模块（该条例的档位与折算
  另见 `AnnualLeave.lean` 等国务院法规模块）。「连续」是否限于同一用人单位，条文未作
  规定，该口径由部门规范性文件与个案认定确定；本仓库语料未收录该文件，故本模块不建
  口径、也不主张条文存在缺陷。
-/

namespace CnLaw.Semantics.LaborLawWorkingHoursSupplement

/-! ## 一、第 37 条：计件定额与第三十六条标准工时的一致性 -/

/-- 第三十六条的标准日工时（分钟）。与 `LaborWorkingTime.dailyCapMinutes` 同口径。 -/
@[legal_model]
def standardDailyMinutes : Nat := 480

/-- 第三十六条的平均周工时上限（分钟）。与 `LaborWorkingTime.weeklyCapMinutes` 同口径。 -/
@[legal_model]
def standardWeeklyMinutes : Nat := 2640

/-- 口径核验：本模块的日上限等于 `LaborWorkingTime` 依第三十六条算出的 `dailyCapMinutes`，
    第 37 条的「标准工时」不是另立的数字。 -/
theorem standard_daily_matches_art36 :
    standardDailyMinutes = CnLaw.Semantics.LaborWorkingTime.dailyCapMinutes := by
  decide

/-- 口径核验：本模块的周上限等于 `LaborWorkingTime` 依第三十六条算出的 `weeklyCapMinutes`。 -/
theorem standard_weekly_matches_art36 :
    standardWeeklyMinutes = CnLaw.Semantics.LaborWorkingTime.weeklyCapMinutes := by
  decide

/-- 第 37 条的计件事实：单位时间产量（件 / 分钟）与用人单位核定的日定额（件）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PieceQuota where
  /-- 该劳动者单位分钟可完成的件数。 -/
  unitsPerMinute : Nat
  /-- 用人单位核定的日劳动定额（件）。 -/
  dailyQuota : Nat
  deriving DecidableEq, Repr

/-- 标准工时内可完成的件数——第 37 条「根据第三十六条规定的工时制度合理确定」的算术基准。 -/
@[legal_model]
def standardDayCapacity (q : PieceQuota) : Nat := q.unitsPerMinute * standardDailyMinutes

/-- 第 37 条的一致性判据：日定额不超过标准工时内可完成量。 -/
@[legal_model]
def quotaConsistentWithStandardHours (q : PieceQuota) : Prop :=
  q.dailyQuota ≤ standardDayCapacity q

/-- 第 37 条边界（一）：日产量 2 件 / 分钟时标准日可完成 960 件，定额取 960 件与第三十六条
    的工时制度一致，取 961 件即超出标准工时内可完成量。 -/
theorem art37_quota_boundary_concrete :
    quotaConsistentWithStandardHours ⟨2, 960⟩ ∧
      ¬ quotaConsistentWithStandardHours ⟨2, 961⟩ := by
  simp only [quotaConsistentWithStandardHours, standardDayCapacity, standardDailyMinutes]
  decide

/-- 第 37 条边界（二）：同一日定额 1920 件，按 4 件 / 分钟核定恰为 480 分钟满负荷、与标准工时
    一致；按 2 件 / 分钟核定则需 960 分钟。定额若按高产出者核定，会把低产出者逼进第 41 条
    的延长工时口径。 -/
theorem art37_uniform_quota_conflict :
    quotaConsistentWithStandardHours ⟨4, 1920⟩ ∧
      ¬ quotaConsistentWithStandardHours ⟨2, 1920⟩ := by
  simp only [quotaConsistentWithStandardHours, standardDayCapacity, standardDailyMinutes]
  decide

/-- 第 37 条：定额在标准工时内可完成时，提高单位时间产量仍可完成；即一致性对产出率单调，
    举证「定额超标」不能靠假定劳动者的产出率过高来免责。 -/
theorem art37_consistency_monotone_in_rate (q : PieceQuota) (r : Nat)
    (hr : q.unitsPerMinute ≤ r) (h : quotaConsistentWithStandardHours q) :
    quotaConsistentWithStandardHours ⟨r, q.dailyQuota⟩ := by
  have hq : q.dailyQuota ≤ q.unitsPerMinute * 480 := h
  have hcap : q.unitsPerMinute * 480 ≤ r * 480 := Nat.mul_le_mul_right 480 hr
  exact Nat.le_trans hq hcap

/-- 第 37 条与第三十六条周上限的衔接：每个标准日都排满定额时，一周内可排满而不越过 44 小时
    平均周上限的天数恰为 5 日（5 × 480 = 2400 ≤ 2640，而 6 × 480 = 2880 > 2640）。 -/
theorem art37_full_capacity_days_within_weekly_cap (n : Nat) :
    n * standardDailyMinutes ≤ standardWeeklyMinutes ↔ n ≤ 5 := by
  simp only [standardDailyMinutes, standardWeeklyMinutes]
  constructor <;> intro h <;> omega

/-- 第 37 条的一致性与第三十六条周平均之间的约束关系：只要日产量为正，连续 6 个排满标准日的
    定额必然越过 2640 分钟周上限，故计件定额必须与第 38、41 条的排班一并核对。

    这不是立法漏洞——第 37 条原文即要求「**根据本法第三十六条规定的工时制度**合理确定
    其劳动定额」，第三十六条同时含日上限与平均周上限，故定额本就须同时满足两者；本定理说明
    的是该双重约束不可省，而不是条文自相矛盾。 -/
theorem art37_six_full_days_breach_weekly_cap (q : PieceQuota) (hpos : 0 < q.unitsPerMinute) :
    standardWeeklyMinutes < 6 * standardDayCapacity q := by
  have hone : 1 ≤ q.unitsPerMinute := by omega
  have hcap : standardDailyMinutes ≤ standardDayCapacity q := by
    simp only [standardDayCapacity, standardDailyMinutes]
    calc 480 = 1 * 480 := by omega
      _ ≤ q.unitsPerMinute * 480 := Nat.mul_le_mul_right 480 hone
  have h6 : 6 * standardDailyMinutes ≤ 6 * standardDayCapacity q := Nat.mul_le_mul_left 6 hcap
  simp only [standardDailyMinutes, standardWeeklyMinutes] at h6 ⊢
  omega

/-! ## 二、第 40 条：节日列举——前四项封闭、第五项开放 -/

/-- 第 40 条列举的休假节日。前四项为条文明列，第（五）项「法律、法规规定的其他休假节日」
    以认定该节日的法律法规编号承载：它不是条文封闭列举的第四项之后的终止符，而是把列举
    向条文之外的法律、法规打开。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive StatutoryHoliday where
  /-- 第（一）项：元旦。 -/
  | newYearsDay
  /-- 第（二）项：春节。 -/
  | springFestival
  /-- 第（三）项：国际劳动节。 -/
  | internationalLabourDay
  /-- 第（四）项：国庆节。 -/
  | nationalDay
  /-- 第（五）项：法律、法规规定的其他休假节日，`instrumentNo` 为认定该节日的法律法规编号。 -/
  | otherAsPrescribed (instrumentNo : Nat)
  deriving DecidableEq, Repr

/-- 第 40 条前四项的封闭读法：只有条文列明的四个节日。 -/
@[legal_model]
def closedFourItemHoliday : StatutoryHoliday → Prop
  | .newYearsDay => True
  | .springFestival => True
  | .internationalLabourDay => True
  | .nationalDay => True
  | .otherAsPrescribed _ => False

/-- 第 40 条含第（五）项的开放读法：四项加上法律、法规规定的其他休假节日。 -/
@[legal_model]
def openItemHoliday (h : StatutoryHoliday) : Prop :=
  closedFourItemHoliday h ∨ ∃ instrumentNo, h = .otherAsPrescribed instrumentNo

/-- 第 40 条：第（五）项认定的节日不可能等同于前四项中的任一项，开放项不是前四项的别名。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art40_other_distinct_from_closed (instrumentNo : Nat) :
    ¬ ((.otherAsPrescribed instrumentNo : StatutoryHoliday) = .newYearsDay ∨
        (.otherAsPrescribed instrumentNo : StatutoryHoliday) = .springFestival ∨
        (.otherAsPrescribed instrumentNo : StatutoryHoliday) = .internationalLabourDay ∨
        (.otherAsPrescribed instrumentNo : StatutoryHoliday) = .nationalDay) := by
  intro h
  rcases h with h | h | h | h <;> cases h

/-- 第 40 条前四项恰是四项的列举：任何被封闭读法承认的节日都落在这四项之内，
    满足封闭读法即满足列举，反之亦然。 -/
theorem art40_closed_four_enumerated (h : StatutoryHoliday) :
    closedFourItemHoliday h ↔
      h = .newYearsDay ∨ h = .springFestival ∨
        h = .internationalLabourDay ∨ h = .nationalDay := by
  cases h with
  | newYearsDay => simp [closedFourItemHoliday]
  | springFestival => simp [closedFourItemHoliday]
  | internationalLabourDay => simp [closedFourItemHoliday]
  | nationalDay => simp [closedFourItemHoliday]
  | otherAsPrescribed n =>
      constructor
      · intro hf
        exact hf.elim
      · intro hd
        exact absurd hd (art40_other_distinct_from_closed n)

/-- 第 40 条前四项两两不同：封闭部分是恰好四项的列举，不因重复项虚增计数。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art40_closed_four_pairwise_distinct :
    ([StatutoryHoliday.newYearsDay, StatutoryHoliday.springFestival,
        StatutoryHoliday.internationalLabourDay, StatutoryHoliday.nationalDay]).eraseDups.length
      = 4 := by
  decide

/-- 第 40 条第（五）项是真正的开放项：它承认的节日既属于开放读法，又不在前四项之内；
    这正是「封闭列举」与「等字开放列举」的差别所在。 -/
theorem art40_open_item_outside_closed_four (instrumentNo : Nat) :
    openItemHoliday (.otherAsPrescribed instrumentNo) ∧
      ¬ closedFourItemHoliday (.otherAsPrescribed instrumentNo) := by
  refine ⟨Or.inr ⟨instrumentNo, rfl⟩, ?_⟩
  simp [closedFourItemHoliday]

/-- 第 40 条不能读成封闭四项列举：存在依第（五）项成立的休假节日被封闭读法排除，
    故封闭读法不完备（漏项），开放读法才与条文一致。 -/
theorem art40_closed_reading_incomplete :
    ¬ (∀ h : StatutoryHoliday, openItemHoliday h → closedFourItemHoliday h) := by
  intro hcomplete
  have hclosed := hcomplete (.otherAsPrescribed 0) (Or.inr ⟨0, rfl⟩)
  simp [closedFourItemHoliday] at hclosed

/-- 第 40 条第（五）项可认定的节日彼此可区分：法律法规编号不同即节日不同，
    因此开放项可以逐个对应到条文之外的具体规范，不会塌缩成单一「其他」。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art40_open_item_injective (m n : Nat) :
    ((.otherAsPrescribed m : StatutoryHoliday) = .otherAsPrescribed n) ↔ m = n := by
  constructor
  · intro h
    exact (StatutoryHoliday.otherAsPrescribed.injEq m n).mp h
  · intro h
    rw [h]

/-! ## 三、第 43 条：对第 41、42 条与第七章延长禁止的上位约束 -/

/-- 第 43 条的判定输入：第 41 条的事实（程序要件、事由、健康保障、日 / 月延长分钟数）、
    第 42 条援引的豁免情形、第 39 条的变通批准，以及是否属于第 61 条第 2 款 / 第 63 条
    禁止延长工作时间的特定劳动者。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art43Case where
  /-- 第 41 条的延长工时事实，直接复用 `OvertimeHoursCap.OvertimeSchedule`。 -/
  schedule : CnLaw.Semantics.OvertimeHoursCap.OvertimeSchedule
  /-- 援引的第 42 条豁免情形；`none` 表示未援引任何一类。 -/
  ground : Option CnLaw.Semantics.LaborWorkingTime.Art42Ground
  /-- 是否经劳动行政部门批准实行其他工作和休息办法（第 39 条）。 -/
  art39Approved : Bool
  /-- 是否属于第 61 条第 2 款（怀孕七个月以上）与第 63 条（哺乳未满一周岁婴儿）禁止延长工时的劳动者。 -/
  extensionProtected : Bool
  deriving DecidableEq, Repr

/-- 第 43 条的判定结论：合规、违法、延长时长未核定待核。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art43Verdict where
  | compliant
  | unlawful
  | pendingVerification
  deriving DecidableEq, Repr

/-- 第 41 条要件是否满足：直接读 `OvertimeHoursCap.assessOvertimeLegality` 的结论，
    只有判为 `lawful` 才算满足；判为违法或未核定均不算。 -/
@[legal_model]
def art41PrerequisitesMet (c : Art43Case) : Bool :=
  match CnLaw.Semantics.OvertimeHoursCap.assessOvertimeLegality c.schedule with
  | .lawful => true
  | .unlawful => false
  | .pendingVerification => false

/-- 第 43 条：延长工时是否有法定依据——第 42 条豁免、第 39 条批准、第 41 条要件三者之一。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def art43HasStatutoryGround (c : Art43Case) : Bool :=
  c.ground.isSome || c.art39Approved || art41PrerequisitesMet c

/-- 第 43 条判定：未核定延长时长时待核（不静默归零）；延长 0 分钟不发生「延长」故不进入
    本条的违法判断；发生延长时，属于特别保护劳动者的一律违法，否则须有第 42 条豁免、
    第 39 条批准或第 41 条要件，三者皆无则违法。 -/
@[legal_model]
def assessArt43 (c : Art43Case) : Art43Verdict :=
  match c.schedule.dailyOvertimeMinutes with
  | none => .pendingVerification
  | some 0 => .compliant
  | some (_ + 1) =>
      if c.extensionProtected then .unlawful
      else if art43HasStatutoryGround c then .compliant
      else .unlawful

/-- 第 43 条：既无第 41 条要件、又未援引第 42 条豁免、也未经第 39 条批准的延长工时一律违法
    ——本条是把第 41、42 条的要件抬成「延长」行为的普遍合法性前提。 -/
theorem art43_no_ground_extension_unlawful (c : Art43Case) (d : Nat)
    (hd : c.schedule.dailyOvertimeMinutes = some (d + 1))
    (h39 : c.art39Approved = false) (hg : c.ground = none)
    (h41 : CnLaw.Semantics.OvertimeHoursCap.assessOvertimeLegality c.schedule = .unlawful)
    (hprot : c.extensionProtected = false) :
    assessArt43 c = .unlawful := by
  have hsome : c.ground.isSome = false := by rw [hg]; rfl
  have hmet : art41PrerequisitesMet c = false := by simp [art41PrerequisitesMet, h41]
  simp [assessArt43, art43HasStatutoryGround, hd, hprot, hsome, h39, hmet]

/-- 第 43 条只约束「延长」行为本身：当日延长 0 分钟时，即使第 41 条程序未走、未援引第 42 条，
    也不产生本条项下的违法——避免把「未加班」误判为违法。 -/
theorem art43_zero_extension_compliant (c : Art43Case)
    (hz : c.schedule.dailyOvertimeMinutes = some 0) : assessArt43 c = .compliant := by
  simp [assessArt43, hz]

/-- 第 43 条：延长时长未核定（`none`）时只能待核，不得推定为合规——举证不利归用人单位。 -/
theorem art43_pending_not_presumed_compliant (c : Art43Case)
    (hn : c.schedule.dailyOvertimeMinutes = none) :
    assessArt43 c = .pendingVerification ∧ assessArt43 c ≠ .compliant := by
  have h : assessArt43 c = .pendingVerification := by simp [assessArt43, hn]
  refine ⟨h, ?_⟩
  rw [h]
  intro hc
  cases hc

/-- 第 43 条：援引第 42 条任一豁免情形时，即使第 41 条判为违法，延长工时在本条项下仍属合规
    ——第 42 条的豁免经第 43 条完整传递，本条不是对第 42 条的额外收紧。 -/
theorem art43_art42_ground_compliant (c : Art43Case) (d : Nat)
    (g : CnLaw.Semantics.LaborWorkingTime.Art42Ground)
    (hd : c.schedule.dailyOvertimeMinutes = some (d + 1)) (hg : c.ground = some g)
    (hprot : c.extensionProtected = false) : assessArt43 c = .compliant := by
  have hsome : c.ground.isSome = true := by rw [hg]; rfl
  simp [assessArt43, art43HasStatutoryGround, hd, hprot, hsome]

/-- 第 43 条的上位性覆盖第七章的延长禁止：属于第 61 条第 2 款 / 第 63 条禁止延长工时的劳动者，
    即使第 41 条要件齐备并援引第 42 条豁免，延长工时仍一律违法——「不得违反本法规定」不止
    限于第四章内部。 -/
theorem art43_special_protection_blocks_extension (c : Art43Case) (d : Nat)
    (hd : c.schedule.dailyOvertimeMinutes = some (d + 1)) (hprot : c.extensionProtected = true) :
    assessArt43 c = .unlawful := by
  simp [assessArt43, hd, hprot]

/-- 第 43 条：经第 39 条批准实行其他工作和休息办法的，延长工时在本条项下合规
    ——第三十六、三十八条已被批准变通，不能据此认定「违反本法」。 -/
theorem art43_art39_approved_compliant (c : Art43Case) (d : Nat)
    (hd : c.schedule.dailyOvertimeMinutes = some (d + 1)) (h39 : c.art39Approved = true)
    (hprot : c.extensionProtected = false) : assessArt43 c = .compliant := by
  simp [assessArt43, art43HasStatutoryGround, hd, hprot, h39]

/-- 第 43 条全称充要条件：发生延长工时且不属特别保护劳动者时，延长工时本条项下合规当且仅当
    援引第 42 条豁免、或经第 39 条批准、或第 41 条要件满足；三者之外没有第四条依据。 -/
theorem art43_compliant_iff (c : Art43Case) (d : Nat)
    (hd : c.schedule.dailyOvertimeMinutes = some (d + 1)) (hprot : c.extensionProtected = false) :
    assessArt43 c = .compliant ↔
      (c.ground.isSome = true ∨ c.art39Approved = true ∨ art41PrerequisitesMet c = true) := by
  have hstep : assessArt43 c =
      (if art43HasStatutoryGround c then Art43Verdict.compliant else Art43Verdict.unlawful) := by
    simp [assessArt43, hd, hprot]
  rw [hstep]
  split
  · next hpos =>
      have hdisj :
          c.ground.isSome = true ∨ c.art39Approved = true ∨ art41PrerequisitesMet c = true := by
        simpa [art43HasStatutoryGround, Bool.or_eq_true, or_assoc] using hpos
      exact ⟨fun _ => hdisj, fun _ => rfl⟩
  · next hneg =>
      have hnot :
          ¬ (c.ground.isSome = true ∨ c.art39Approved = true ∨ art41PrerequisitesMet c = true) := by
        intro hdisj
        exact hneg (by simpa [art43HasStatutoryGround, Bool.or_eq_true, or_assoc] using hdisj)
      exact ⟨fun hc => absurd hc (by intro h; cases h), fun hdisj => absurd hdisj hnot⟩

/-- 第 43 条具体算例：一般情形延长 1 小时且程序齐备（第 41 条判为合法）→ 合规；
    同一延长但未与劳动者协商（第 41 条判为违法）、无第 42 条豁免、无第 39 条批准 → 违法；
    同一合法安排若出自禁止延长工时的特定劳动者 → 仍违法。 -/
theorem art43_concrete_valid_and_invalid :
    assessArt43
        { schedule :=
            { businessNeed := true, unionConsulted := true, workerConsulted := true
            , reason := .general, healthSafeguarded := true
            , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := some 600 }
        , ground := none, art39Approved := false, extensionProtected := false } = .compliant ∧
      assessArt43
        { schedule :=
            { businessNeed := true, unionConsulted := true, workerConsulted := false
            , reason := .general, healthSafeguarded := true
            , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := some 600 }
        , ground := none, art39Approved := false, extensionProtected := false } = .unlawful ∧
      assessArt43
        { schedule :=
            { businessNeed := true, unionConsulted := true, workerConsulted := true
            , reason := .general, healthSafeguarded := true
            , dailyOvertimeMinutes := some 60, monthlyOvertimeMinutes := some 600 }
        , ground := some .naturalDisasterOrAccident, art39Approved := false
        , extensionProtected := true } = .unlawful := by
  decide

/-! ## 四、第 45 条：带薪年休假的连续工龄门槛 -/

/-- 第 45 条第 2 款的「连续工作一年」按 365 日折算；闰年折算不在本法，见模块建模边界。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def annualLeaveContinuousServiceThresholdDays : Nat := 365

/-- 第 45 条第 2 款：连续工作满一年以上的劳动者享受带薪年休假。 -/
@[legal_model]
def entitledToAnnualLeave (consecutiveServiceDays : Nat) : Prop :=
  annualLeaveContinuousServiceThresholdDays ≤ consecutiveServiceDays

/-- 第 45 条门槛的边界对：连续工作 364 日不满足「一年以上」，365 日满足（「以上」含本数）
    ——门槛是恰好一年，提前一日即不成立。 -/
theorem art45_threshold_boundary :
    ¬ entitledToAnnualLeave 364 ∧ entitledToAnnualLeave 365 := by
  refine ⟨?_, ?_⟩ <;>
    simp [entitledToAnnualLeave, annualLeaveContinuousServiceThresholdDays]

/-- 第 45 条门槛对连续工龄单调：连续工龄更长者不因门槛措辞而丧失资格。 -/
theorem art45_entitlement_monotone (a b : Nat) (h : a ≤ b) (ha : entitledToAnnualLeave a) :
    entitledToAnnualLeave b := by
  simp only [entitledToAnnualLeave, annualLeaveContinuousServiceThresholdDays] at ha ⊢
  omega

/-- 第 45 条：连续工龄 366 日（含闰日的一年）当然满足门槛，由 365 日满足与单调性推得，
    故闰年不因多一日而另立一个门槛。 -/
theorem art45_leap_year_year_also_entitled : entitledToAnnualLeave 366 :=
  art45_entitlement_monotone 365 366 (by omega) art45_threshold_boundary.2

/-- 第 45 条门槛的单点：连续 200 日未达 365 日门槛。

    本定理只是 `art45_threshold_boundary` 的一个代入实例（`max 200 200 = 200`），用于说明
    门槛对较短工龄一律不成立，不承载「间断重置」的建模——本模块没有对「两段工龄」构造任何
    类型，因此不声称刻画了口径。 -/
theorem art45_two_hundred_days_below_threshold : ¬ entitledToAnnualLeave 200 := by
  simp [entitledToAnnualLeave, annualLeaveContinuousServiceThresholdDays]

/-! ## 五、第 44 条桥接：与 `Overtime.lean` 的倍数常量一致 -/

/-- 第 44 条第（一）项：安排延长工作时间的，报酬不低于工资的 150%。 -/
@[legal_model]
def art44ExtendedWorkdayPercent : Nat := 150

/-- 第 44 条第（二）项：休息日工作又不能安排补休的，报酬不低于工资的 200%。 -/
@[legal_model]
def art44RestDayPercent : Nat := 200

/-- 第 44 条第（三）项：法定休假日安排工作的，报酬不低于工资的 300%。 -/
@[legal_model]
def art44StatutoryHolidayPercent : Nat := 300

/-- 第 44 条第（一）项折成 `Overtime.lean` 的「两倍倍数」：150% → 3。 -/
@[legal_model]
def art44ExtendedWorkdayDoubledRate : Nat := 3

/-- 第 44 条第（二）项折成「两倍倍数」：200% → 4。 -/
@[legal_model]
def art44RestDayDoubledRate : Nat := 4

/-- 第 44 条第（三）项折成「两倍倍数」：300% → 6。 -/
@[legal_model]
def art44StatutoryHolidayDoubledRate : Nat := 6

/-- 百分比与「两倍倍数」的精确对应（交叉相乘，不用除法，避免舍入）：
    2 × 150 = 3 × 100、2 × 200 = 4 × 100、2 × 300 = 6 × 100。 -/
theorem art44_percent_doubled_rate_cross_check :
    2 * art44ExtendedWorkdayPercent = art44ExtendedWorkdayDoubledRate * 100 ∧
      2 * art44RestDayPercent = art44RestDayDoubledRate * 100 ∧
      2 * art44StatutoryHolidayPercent = art44StatutoryHolidayDoubledRate * 100 := by
  decide

/-- 桥接定理：本模块声明的第 44 条倍数常量与 `Overtime.lean` 的 `rateTwice` 逐一相同，
    两张表不会各自漂移（延长工时 3、休息日不能补休 4、法定休假日 6）。 -/
theorem art44_rates_match_overtime_module :
    CnLaw.Semantics.LaborOvertime.rateTwice .extendedWorkday .qualifying =
        some art44ExtendedWorkdayDoubledRate ∧
      CnLaw.Semantics.LaborOvertime.rateTwice .restDay .cannotArrange =
        some art44RestDayDoubledRate ∧
      CnLaw.Semantics.LaborOvertime.rateTwice .statutoryHoliday .qualifying =
        some art44StatutoryHolidayDoubledRate := by
  decide

/-- 桥接定理（金额层）：`Overtime.minimumFen` 的分子恰为「基数 × 分钟数 × 本模块声明的倍数」，
    即三档报酬率在加班费金额计算处也取同一组常量，百分比表与金额表不会脱钩。 -/
theorem art44_minimum_amounts_use_declared_rates (base minutes : Nat) (hb : 0 < base) :
    (CnLaw.Semantics.LaborOvertime.minimumFen base minutes .extendedWorkday .qualifying).map
        (·.num) = some (base * minutes * art44ExtendedWorkdayDoubledRate) ∧
      (CnLaw.Semantics.LaborOvertime.minimumFen base minutes .restDay .cannotArrange).map
        (·.num) = some (base * minutes * art44RestDayDoubledRate) ∧
      (CnLaw.Semantics.LaborOvertime.minimumFen base minutes .statutoryHoliday .qualifying).map
        (·.num) = some (base * minutes * art44StatutoryHolidayDoubledRate) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CnLaw.Semantics.LaborOvertime.minimum_extended base minutes .qualifying hb]
    rfl
  · rw [CnLaw.Semantics.LaborOvertime.minimum_rest_without_comp base minutes hb]
    rfl
  · rw [CnLaw.Semantics.LaborOvertime.minimum_holiday base minutes .qualifying hb]
    rfl

/-- 第 44 条第（二）项的补休分支为零，不是百分比折算：休息日已安排补休时 `rateTwice` 取 0，
    而本模块声明的 200% 倍数为 4，二者不可混同（「不低于 200%」只作用于不能补休的情形）。 -/
theorem art44_compensatory_rest_branch_is_zero :
    CnLaw.Semantics.LaborOvertime.rateTwice .restDay .qualifying = some 0 ∧
      art44RestDayDoubledRate ≠ 0 := by
  decide

/-- 第 44 条三档报酬率严格递增，且法定休假日恰为延长工时档的两倍（300% = 2 × 150%，6 = 2 × 3），
    比例关系在百分比层与倍数层同时成立。 -/
theorem art44_rate_ordering_and_ratio :
    art44ExtendedWorkdayDoubledRate < art44RestDayDoubledRate ∧
      art44RestDayDoubledRate < art44StatutoryHolidayDoubledRate ∧
      art44StatutoryHolidayDoubledRate = 2 * art44ExtendedWorkdayDoubledRate ∧
      art44StatutoryHolidayPercent = 2 * art44ExtendedWorkdayPercent := by
  decide

/-- 口径核验：`Overtime.lean` 的标准日工时 8 小时与本模块第 36 条的 480 分钟同口径，
    加班费的「日」与工时的「日」不是两个不同的日。 -/
theorem art44_standard_daily_hours_consistent :
    CnLaw.Semantics.LaborOvertime.standardDailyHours * 60 = standardDailyMinutes := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨41, 0⟩, "1"⟩
  quotation := "用人单位由于生产经营需要，经与工会和劳动者协商后可以延长工作时间，一般每日不得超过一小时；因特殊原因需要延长工作时间的，在保障劳动者身体健康的条件下延长工作时间每日不得超过三小时，但是每月不得超过三十六小时。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art41PrerequisitesMet, art44ExtendedWorkdayDoubledRate, art44ExtendedWorkdayPercent, art44RestDayDoubledRate, art44RestDayPercent, art44StatutoryHolidayDoubledRate, art44StatutoryHolidayPercent, assessArt43, closedFourItemHoliday, entitledToAnnualLeave, openItemHoliday, quotaConsistentWithStandardHours, standardDailyMinutes, standardDayCapacity, standardWeeklyMinutes)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 37、40、41、43、45 条核对延长工时的条件、上限与补偿"
      scopeNote := "第 41 条的三项上限分别成立，其余各条的条件不互相替代"
      assumptions := ["延长时长以分钟计，每日与每月上限分别核定"]
      externalFacts := ["生产经营需要、协商程序、身体健康保障与延长时长"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawWorkingHoursSupplement
