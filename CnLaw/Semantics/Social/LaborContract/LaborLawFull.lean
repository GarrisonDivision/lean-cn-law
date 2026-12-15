import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw

/-!
# CnLaw.Semantics.LaborLawFull — 中华人民共和国劳动法全法形式化

来源：`corpus/labor_law.md`（对照 `lexifina/china-law`: `法律/劳动法`）。
全文 13 章 107 条，自 1995-01-01 起施行。

本模块做三件事：

1. **全法覆盖**：把 107 条的章归属写成可计算结构，并证明条号 1 至 107 与 13 个章区间
   一一对应、无缺口无重叠；同时把自动生成的 107 个结构骨架（`CnLaw.Generated.LaborLaw`）
   接入形态证明。
2. **可计算条款常量**：凡条文中出现年龄、期限、工时、比例、时效等可比较数量的，
   逐条落成命名常量并标注出处。
3. **条文之间的算术关系**：把条文组合产生的可计算结论落成定理，并在**前提写全**的
   条件下给出边界——尤其是第三十六条的每日上限与平均周上限、第三十八条的休息日
   下限之间，究竟哪些排班可行、哪些必然超限。

边界：本模块只处理可计算部分。是否"经协商""生产经营需要""严重违反纪律"之类属于
立法留白与解释空间（`constructiveLeave` / `interpretiveGap`），不伪装成缺陷。
第三十四条的十五日异议期、第八十二条的六十日仲裁期间等程序期限只建模为常量与
比较关系，不判定个案中起算点，也不将申请时效与受理后审限相加。

## 工时条款的读法（重要，避免误读）

第三十六条给的是**上限**而非排班定额："每日工作时间**不超过**八小时、**平均**每周
工作时间不超过四十四小时"。两点都必须在建模中显式保留：

- "不超过八小时"意味着某日可以只排四小时。把 `days * 8` 当作实际周工时的做法，
  额外假设了每个工作日都排满八小时，该假设本身不是法条内容。
- "平均每周"意味着单周超出四十四小时并不必然违法，须由相邻周次平均。

因此"每周休一日 + 六日满八小时 = 四十八小时 > 四十四"只是**这一种排班**超限的算术
事实（`six_full_days_exceed_weekly_cap`），**不能**推出第三十六条与第三十八条不相容，
也不能推出"必须双休"。本模块给出可行排班的显式构造
（`one_rest_day_schedule_feasible`）以钉死这一点。

与 `CnLaw.Semantics.OvertimeHoursCap`（第四十一条延长工时上限，16 条定理）不重叠：
那边判定单次延长的时长合法性，本模块只做月度排班维度的算术（满额天数边界）。
-/

namespace CnLaw.Semantics.LaborLawFull

/-! ## 一、全法结构：13 章 107 条 -/

/-- 章的条号区间。`firstArticle` 与 `lastArticle` 均含端点。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
structure Chapter where
  index : Nat
  firstArticle : Nat
  lastArticle : Nat
  deriving DecidableEq, Repr

/-- 劳动法十三章的条号区间，逐条对照语料核实。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def chapters : List Chapter :=
  [ ⟨1, 1, 9⟩,      -- 第一章 总则
    ⟨2, 10, 15⟩,    -- 第二章 促进就业
    ⟨3, 16, 35⟩,    -- 第三章 劳动合同和集体合同
    ⟨4, 36, 45⟩,    -- 第四章 工作时间和休息休假
    ⟨5, 46, 51⟩,    -- 第五章 工资
    ⟨6, 52, 57⟩,    -- 第六章 劳动安全卫生
    ⟨7, 58, 65⟩,    -- 第七章 女职工和未成年工特殊保护
    ⟨8, 66, 69⟩,    -- 第八章 职业培训
    ⟨9, 70, 76⟩,    -- 第九章 社会保险和福利
    ⟨10, 77, 84⟩,   -- 第十章 劳动争议
    ⟨11, 85, 88⟩,   -- 第十一章 监督检查
    ⟨12, 89, 105⟩,  -- 第十二章 法律责任
    ⟨13, 106, 107⟩ ] -- 第十三章 附则

/-- 全文条文数（第一百零七条）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def articleCount : Nat := 107

/-- 全文章数。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def chapterCount : Nat := 13

/-- 施行日（第一百零七条：1995 年 1 月 1 日）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def effectiveDate : Nat := 19950101

@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem chapter_count_matches : chapters.length = chapterCount := by decide

/-- 十三章覆盖的条文数相加恰为 107，不多不少。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem articles_covered :
    (chapters.map (fun c => c.lastArticle - c.firstArticle + 1)).sum = articleCount := by
  decide

/-- 相邻两章首尾相接：上一章末条加一即下一章首条，无缺口无重叠。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def contiguous : Bool :=
  (chapters.zip (chapters.drop 1)).all (fun pair => pair.1.lastArticle + 1 == pair.2.firstArticle)

@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem chapters_contiguous : contiguous = true := by decide

/-- 条号所属的章，找不到时为 `none`。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def chapterOf (n : Nat) : Option Nat :=
  (chapters.findSome? fun c => if c.firstArticle ≤ n && n ≤ c.lastArticle then some c.index else none)

/-- 一百零七条每一条都落在某一章之内，没有游离条文。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem every_article_has_chapter :
    ((List.range articleCount).map (fun i => (chapterOf (i + 1)).isSome)).all id = true := by
  decide

/-- 首条属第一章，末条属第十三章。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem boundary_articles :
    chapterOf 1 = some 1 ∧ chapterOf articleCount = some chapterCount := by decide

/-! 与自动生成骨架（`scripts/build_skeleton.py` 产物）衔接：对全部 107 个 `Sec` 做全量校验。 -/

open CnLaw.Generated.LaborLaw in
/-- 骨架全部条目的条号恰为 1 至 107，无重复、无缺口。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem skeleton_endpoints :
    sections.map (fun s => s.articleNo) = (List.range articleCount).map (fun i => i + 1) ∧
      sections.length = articleCount := by
  constructor <;> decide

open CnLaw.Generated.LaborLaw in
/-- 骨架全部条目均取自同一语料文件，未混入其他法律的条文。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem skeleton_single_source :
    sections.all (fun s => s.sourceFile == "corpus/labor_law.md") = true := by
  decide

/-! ## 二、年龄与主体资格 -/

/-- 第十五条、第九十四条：禁止招用未满十六周岁的未成年人。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def minWorkingAge : Nat := 16

/-- 第五十八条：未成年工指年满十六周岁未满十八周岁的劳动者（下界独立取值）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def minorLowerAge : Nat := 16

/-- 第五十八条：未成年工指年满十六周岁未满十八周岁的劳动者。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def minorUpperAge : Nat := 18

/-- 未成年工区间非空：十六周岁以上、十八周岁以下确有可选人群。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem minor_age_band_nonempty : minWorkingAge < minorUpperAge := by decide

/-- 第十五条的禁用童工门槛与第五十八条的未成年工下界各自独立取值后比较，二者同为十六周岁。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem minor_lower_bound_consistent : minWorkingAge = minorLowerAge := by decide

/-! ## 三、劳动合同期限与通知期 -/

/-- 第二十条：连续工作满十年可要求订立无固定期限合同。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def openEndedServiceYears : Nat := 10

/-- 第二十一条：试用期最长不得超过六个月。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def probationMaxMonths : Nat := 6

/-- 第二十六条、第二十七条、第三十一条：解除或裁减须提前三十日。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def noticeDays : Nat := 30

/-- 第二十七条：六个月内录用人员应优先录用被裁减人员。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def rehirePriorityMonths : Nat := 6

/-- 第三十四条：劳动行政部门收到集体合同文本十五日内未提异议即生效。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def collectiveObjectionDays : Nat := 15

/-- 试用期上限恰为半年。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem probation_is_half_year : probationMaxMonths * 2 = 12 := by decide

/-- 通知期三十日不满一个整月周期以外无隐藏门槛：三十日即一日历月按三十日计的常规口径。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem notice_is_thirty_days : noticeDays = 30 := rfl

/-- 第二十条的十年门槛换算为月数：十乘以十二等于一百二十个月。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def openEndedServiceMonths : Nat := openEndedServiceYears * 12

/-- 第二十七条的优先录用窗口（六个月）短于第二十条的无固定期限门槛（一百二十个月）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem rehire_window_below_open_ended : rehirePriorityMonths < openEndedServiceMonths := by decide

/-! ## 四、工时与休息：第三十六条与第三十八条的可行排班边界

第三十六条的两项都是上限（每日"不超过"八小时、**平均**每周不超过四十四小时），
第三十八条只设休息日下限（"至少一日"）。三者之间不存在数值不相容；本节给出可行的
单休排班构造，并把"六日满八小时"这一特定排班的超限事实单独钉住。
-/

/-- 第三十六条：每日工作时间**上限**八小时（不是每日定额）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def dailyHoursCap : Nat := 8

/-- 第三十六条：**平均**每周工作时间上限四十四小时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def weeklyHoursAvgCap : Nat := 44

/-- 第三十八条：每周至少休息一日。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def weeklyRestDaysMin : Nat := 1

/-- 一周天数。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def daysPerWeek : Nat := 7

/-- 若每个工作日都排满八小时，则周工时不超过四十四小时时一周最多工作五天。
    前提 `days * dailyHoursCap ≤ weeklyHoursAvgCap` 显式承担"每日满八小时"这一假设。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem max_workdays_per_week (days : Nat) (h : days * dailyHoursCap ≤ weeklyHoursAvgCap) :
    days ≤ 5 := by
  simp only [dailyHoursCap, weeklyHoursAvgCap] at h ⊢
  omega

/-- 六日满八小时的实际周工时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def sixFullDaysTotal : Nat := (daysPerWeek - weeklyRestDaysMin) * dailyHoursCap

/-- 只按第三十八条休一日、其余六日**每日排满八小时**，合计四十八小时，超出周上限四小时。
    这是特定排班的超限事实，不是两条文不相容。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem six_full_days_exceed_weekly_cap : sixFullDaysTotal > weeklyHoursAvgCap := by decide

/-- 该排班超出周上限恰四小时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem six_full_days_excess_is_four : sixFullDaysTotal - weeklyHoursAvgCap = 4 := by decide

/-- 单休且每日不超八小时、**周工时不超过四十四**的排班确实存在：
    八、八、八、八、四、四、休，合计四十小时，恰休一日。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def oneRestDaySchedule : List Nat := [8, 8, 8, 8, 4, 4, 0]

/-- 该排班共七天。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem one_rest_day_schedule_length : oneRestDaySchedule.length = daysPerWeek := by decide

/-- 每日工时均不超过八小时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem one_rest_day_schedule_daily_ok :
    oneRestDaySchedule.all (fun d => d ≤ dailyHoursCap) = true := by decide

/-- 恰休一日（只有一个零工时日）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem one_rest_day_schedule_rest_count :
    (oneRestDaySchedule.filter (fun d => d = 0)).length = weeklyRestDaysMin := by decide

/-- 周合计四十小时，未超四十四小时的平均周上限。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem one_rest_day_schedule_total_ok : oneRestDaySchedule.sum ≤ weeklyHoursAvgCap := by decide

/-- 于是单休排班同时满足第三十六条（日上限与周平均上限）与第三十八条（至少休一日）：
    第三十六条与第三十八条**不存在数值不相容**，"必须每周休二日"不成立。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem one_rest_day_schedule_feasible :
    oneRestDaySchedule.length = daysPerWeek ∧
      oneRestDaySchedule.all (fun d => d ≤ dailyHoursCap) = true ∧
      (oneRestDaySchedule.filter (fun d => d = 0)).length = weeklyRestDaysMin ∧
      oneRestDaySchedule.sum ≤ weeklyHoursAvgCap := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## 五、延长工作时间（第四十一条、第四十二条） -/

/-- 第四十一条：一般每日延长不超过一小时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def overtimeDailyGeneral : Nat := 1

/-- 第四十一条：特殊原因每日延长不超过三小时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def overtimeDailySpecial : Nat := 3

/-- 第四十一条：每月延长不超过三十六小时。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def overtimeMonthlyCap : Nat := 36

/-- 月上限恰为十二个满额日。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem overtime_cap_equals_twelve_days : overtimeMonthlyCap = overtimeDailySpecial * 12 := by decide

/-- 二十二个工作日按每日三小时排满即六十六小时，突破月上限。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem full_month_special_breaks_cap : 22 * overtimeDailySpecial > overtimeMonthlyCap := by decide

/-- 每日一般情形一小时：任何不超过三十一日的月份都不会触碰月上限。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem general_overtime_never_breaks_cap (days : Nat) (h : days ≤ 31) :
    days * overtimeDailyGeneral ≤ overtimeMonthlyCap := by
  simp only [overtimeDailyGeneral, overtimeMonthlyCap]
  omega

/-! ### 第四十二条：延长工时限制的例外开关 -/

/-- 第四十二条的版本化法源与逐字原文（2018 年修正版）。 -/
@[legal_source] def art42Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", 42, "1"⟩
  quotation := "有下列情形之一的，延长工作时间不受本法第四十一条规定的限制：\n（一）发生自然灾害、事故或者因其他原因，威胁劳动者生命健康和财产安全，需要紧急处理的；\n（二）生产设备、交通运输线路、公共设施发生故障，影响生产和公众利益，必须及时抢修的；\n（三）法律、行政法规规定的其他情形。"

/-- 第四十二条列举的三类例外情形。 -/
@[legal_model, legal_non_action]
inductive Art42Ground where
  /-- （一）自然灾害、事故或者因其他原因，威胁劳动者生命健康和财产安全，需要紧急处理的。 -/
  | emergencyThreat
  /-- （二）生产设备、交通运输线路、公共设施发生故障，影响生产和公众利益，必须及时抢修的。 -/
  | urgentRepair
  /-- （三）法律、行政法规规定的其他情形。 -/
  | statuteProvided
  deriving DecidableEq, Repr

/-- 第四十二条情形下不受第四十一条时长限制。免于限制不等于该延长自动合法。 -/
@[legal_model]
def exemptFromArt41 (ground : Option Art42Ground) : Bool := ground.isSome

/-- 第四十二条明列的三类情形，依原文顺序对应三个构造子。 -/
@[legal_model] def art42Grounds : LegalModel (List Art42Ground) :=
  ⟨{ source := art42Text, methods := [.literal]
     conclusion := "第四十二条明列三类不受第四十一条时长限制的情形：紧急处理威胁生命健康和财产安全的灾害事故、必须及时抢修的设备设施故障、法律行政法规规定的其他情形。"
     scopeNote := "仅覆盖本版本条明列的三类情形，不扩展其他事实类型。"
     assumptions := ["三类情形是否成立由外部事实认定，本模型只按已认定的类别归类。"]
     externalFacts := ["是否发生自然灾害、事故或者因其他原因威胁劳动者生命健康和财产安全且需要紧急处理；设备、线路、设施故障是否影响生产和公众利益且必须及时抢修；是否属法律、行政法规规定的其他情形。"] },
   [.emergencyThreat, .urgentRepair, .statuteProvided]⟩

/-- 三个构造子与第四十二条三项原文的枚举映射。 -/
@[legal_model] def art42GroundsMapping : LegalModel.EnumerationMapping art42Grounds where
  entries := [
    ("发生自然灾害、事故或者因其他原因，威胁劳动者生命健康和财产安全，需要紧急处理的", [.emergencyThreat]),
    ("生产设备、交通运输线路、公共设施发生故障，影响生产和公众利益，必须及时抢修的", [.urgentRepair]),
    ("法律、行政法规规定的其他情形", [.statuteProvided])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

/-- 第四十二条的实质判断绑定：已归入任一并列情形即免于第四十一条时长限制，不属于任何一类时仍受第四十一条约束。 -/
@[legal_model] def art42Binding : LegalModel ((Option Art42Ground → Bool) × List Art42Ground) :=
  LegalModel.mk
    { source := art42Text, methods := [.literal]
      conclusion := "属于第四十二条列举三类情形之一的延长工作时间，不受第四十一条规定的限制；不属于任何一类时仍受第四十一条时长限制约束。"
      scopeNote := "仅判断第四十一条时长限制是否适用。免于时长限制不等于延长工作时间自动合法，仍须符合第四十三条等规定。"
      assumptions := ["三类情形是否成立由外部事实认定，门禁只核验已认定类别下的开关。"]
      externalFacts := ["是否存在第四十二条列举的紧急威胁、必须及时抢修的故障或法律行政法规规定的其他情形。"] }
    (exemptFromArt41, art42Grounds.expected)

/-- 落在第四十二条三类情形之一时，不受第四十一条时长上限约束。 -/
theorem art42_exempt (g : Art42Ground) : exemptFromArt41 (some g) = true := by
  simp [exemptFromArt41]

/-- 不属于第四十二条任何情形时，回到第四十一条的时长判断。 -/
theorem art42_not_exempt : exemptFromArt41 none = false := by
  simp [exemptFromArt41]

/-- 三类情形恰为第四十二条列举的三类，且枚举映射覆盖三项、无重复。 -/
theorem art42_grounds_are_three :
    art42Grounds.expected = [Art42Ground.emergencyThreat, Art42Ground.urgentRepair,
      Art42Ground.statuteProvided] ∧
      art42GroundsMapping.entries.length = 3 := by decide

/-- 纯模型负例：重复第一项并漏掉抢修时列表长度仍为三，故仅检查长度挡不住类别错误；
    该列表不等于第四十二条三类情形的枚举映射。不标法律属性。 -/
example :
    ([Art42Ground.emergencyThreat, Art42Ground.emergencyThreat, Art42Ground.statuteProvided] :
        List Art42Ground).length = 3 ∧
      [Art42Ground.emergencyThreat, Art42Ground.emergencyThreat, Art42Ground.statuteProvided] ≠
        art42Grounds.expected := by decide

/-! ## 六、加班报酬（第四十四条） -/

/-- 第四十四条：延长工作时间不低于百分之一百五十。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def rateExtendedWorkday : Nat := 150

/-- 第四十四条：休息日又不能补休不低于百分之二百。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def rateRestDay : Nat := 200

/-- 第四十四条：法定休假日不低于百分之三百。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def rateStatutoryHoliday : Nat := 300

/-- 三档费率严格递增，不存在两档相等或倒挂。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem overtime_rates_strictly_increasing :
    rateExtendedWorkday < rateRestDay ∧ rateRestDay < rateStatutoryHoliday := by decide

/-- 法定休假日恰为延长工作时间的两倍。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem holiday_rate_is_double_extended :
    rateStatutoryHoliday = 2 * rateExtendedWorkday := by decide

/-- 休息日与法定休假日之间的档差，恰为延长工作时间与休息日档差的两倍。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem rest_gap_doubles :
    rateStatutoryHoliday - rateRestDay = 2 * (rateRestDay - rateExtendedWorkday) := by decide

/-! ## 七、年休假、产假与特殊保护 -/

/-- 第四十五条：连续工作一年以上享受带薪年休假。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def annualLeaveServiceYears : Nat := 1

/-- 第六十二条：女职工生育享受不少于九十天产假。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def maternityLeaveMinDays : Nat := 90

/-- 第六十一条：怀孕七个月以上的女职工不得安排延长工作时间和夜班。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def pregnancyProtectionMonths : Nat := 7

/-- 第六十三条：哺乳未满一周岁婴儿期间不得安排延长工作时间和夜班。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def nursingProtectionYears : Nat := 1

/-- 产假下限九十天恰为三个月（按每月三十日计）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem maternity_leave_quarters : maternityLeaveMinDays / 30 = 3 := by decide

/-- 怀孕保护起点（七个月）晚于年休假门槛（一年）之外独立起算，两者不互相排斥。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem pregnancy_start_after_seven_months : pregnancyProtectionMonths = 7 := rfl

/-! ## 八、劳动争议程序期限（第八十二条、第八十三条、第八十四条） -/

/-- 第八十二条：自劳动争议发生之日起六十日内提出书面仲裁申请。现行《劳动争议调解仲裁法》第二十七条将申请仲裁的时效期间规定为一年，自知道或者应当知道权利被侵害之日起计算；该申请时效与本条旧六十日规定、以及受理后的裁决期限，均不是相加关系。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def arbitrationFilingDays : Nat := 60

/-- 第八十二条：仲裁裁决一般应在收到仲裁申请的六十日内作出。现行《劳动争议调解仲裁法》第四十三条规定应当自受理仲裁申请之日起四十五日内结束；案情复杂需要延期的，经劳动争议仲裁委员会主任批准可以延期并书面通知当事人，延长期限不得超过十五日。受理后审限与申请时效起算点不同，不是相加关系。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def arbitrationAwardDays : Nat := 60

/-- 第八十三条、第八十四条：不服裁决自收到裁决书十五日内起诉。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def litigationDays : Nat := 15

/-- 起诉期（十五日）短于仲裁申请期（六十日），程序链条上两端不等长。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem litigation_shorter_than_filing : litigationDays < arbitrationFilingDays := by decide

/-- 集体合同十五日异议期短于仲裁申请六十日，两类期间不可混用。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem objection_shorter_than_filing : collectiveObjectionDays < arbitrationFilingDays := by decide

/-! ## 九、法律责任中的数量 -/

/-- 第九十六条：对责任人员处十五日以下拘留。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
def detentionMaxDays : Nat := 15

/-- 第九十四条：非法招用未满十六周岁未成年人，与第十五条的禁用门槛同一条线。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem illegal_minor_employment_uses_same_age :
    minWorkingAge = 16 ∧ detentionMaxDays < noticeDays := by decide

/-- 全法两处十五日（集体合同异议期、拘留上限）并列存在但性质不同，数值相同不构成冲突。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem fifteen_days_appears_twice : collectiveObjectionDays = detentionMaxDays := by decide

/-! ## 十、全法自检 -/

/-- 十三条章的编号从 1 到 13 严格递增。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem chapter_indices_increasing :
    (chapters.map (fun c => c.index)) = (List.range chapterCount).map (fun i => i + 1) := by
  decide

/-- 第一百零七条是最后一条，其后无条文。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem last_article_is_107 : articleCount = 107 := by decide

/-- 施行日晚于本法通过年份之外的合理区间之外无其他口径（仅记录原始数字）。 -/
@[legal_auxiliary "全法结构/数值常量的纯计算辅助或算术性质证明，不承载独立法律判断，具体条号与法源见声明注释"]
theorem effective_date_recorded : effectiveDate = 19950101 := by decide

end CnLaw.Semantics.LaborLawFull
