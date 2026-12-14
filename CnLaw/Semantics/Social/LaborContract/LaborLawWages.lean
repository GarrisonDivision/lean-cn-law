import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw

/-!
# CnLaw.Semantics.LaborLawWages — 《中华人民共和国劳动法》第五章「工资」（第 46 至 51 条）

依据语料 `corpus/labor_law.md`：第五章标题在第 237 行，正文第 239 至 263 行。条文要点
（逐字对照语料）：

- 第四十六条第一款：「工资分配应当遵循按劳分配原则，实行同工同酬。」
- 第四十六条第二款：「工资水平在经济发展的基础上逐步提高。国家对工资总量实行宏观调控。」
- 第四十七条：「用人单位根据本单位的生产经营特点和经济效益，依法自主确定本单位的工资分配
  方式和工资水平。」
- 第四十八条第一款：「国家实行最低工资保障制度。最低工资的具体标准由省、自治区、直辖市人民
  政府规定，报国务院备案。」第二款：「用人单位支付劳动者的工资不得低于当地最低工资标准。」
- 第四十九条：「确定和调整最低工资标准应当综合参考下列因素：（一）劳动者本人及平均赡养人口
  的最低生活费用；（二）社会平均工资水平；（三）劳动生产率；（四）就业状况；（五）地区之间
  经济发展水平的差异。」
- 第五十条：「工资应当以货币形式按月支付给劳动者本人。不得克扣或者无故拖欠劳动者的工资。」
- 第五十一条：「劳动者在法定休假日和婚丧假期间以及依法参加社会活动期间，用人单位应当依法
  支付工资。」

## 建模边界

1. 金额一律以「分」为单位的整数 `Nat` 表达，不使用浮点；日数以整数表达。第 50 条的「按月」
   落在公历月日数上，闰年只影响二月。
2. 最低工资的具体标准由省级人民政府规定（第 48 条第一款），本模块**不建模任何具体数值**，
   只把当地标准作为参数 `standardFen`，并证明实付工资与其构成的偏序关系与 1 分边界。
3. 「克扣」「无故拖欠」的认定属外部事实：是否存在法定或约定依据、迟延是否「无故」，本模块
   以外部给定的 `justified : Bool` 承载，不核定该事实本身，也不计算赔偿或行政责任。
4. 第 46 条第二、三款的「逐步提高」「宏观调控」是政策目标，不产生个体给付请求权。本模块只把
   「逐步提高」建模为年度水平的非降方向约束，并显性证明它不是逐年严格递增要求，也在
   `level_rise_does_not_imply_individual_floor` 中证明它不能替代第 48 条第二款的个体下限。
5. 「同工」只以岗位与工作量两项刻画；同工同酬是逐对比较，不是人均或总额比较
   （`equal_mean_still_violates`）。
6. 第 47 条的「依法」限定使自主权不含第 46 条同工同酬与第 48 条下限的违反；本条不设工资上限。

## 与既有模块的分工

- 试用期工资下限（《劳动合同法》第 20 条与《实施条例》第 15 条的 80% 口径、本单位相同岗位
  最低档）已在 `CnLaw/Semantics/Social/LaborContract/Basic.lean` 建模。本模块不重复定义该下限的
  计算，只在 `two_floors_take_higher` 中给出该下限与第 48 条第二款当地标准「就高」的组合偏序。
- 跨地区（履行地与注册地不一致）时最低工资标准的选择见
  `CnLaw/Semantics/Social/LaborContract/CrossLocalMinimumWage.lean`（《实施条例》第 14 条）。
  本模块不重复该选择函数，只处理标准已确定后的偏序合规判断。
- 加班工资倍数（第 44 条）见 `CnLaw/Semantics/Social/LaborContract/Overtime.lean`。本模块第 51 条
  只处理「未提供劳动仍应付工资」的三类情形，与加班费基数与倍数不重叠。
- 拖欠工资的行政责任与监察程序见
  `CnLaw/Generated/Social/LaborInspectionRegulationArticle20.lean` 及相关监察模块；本模块只判
  给付义务与合规状态是否成立，不论罚则。
-/

namespace CnLaw.Semantics.LaborLawWages

/-! ## 零、条文锚点（只引用生成骨架，不重复条文结构） -/

/-- 第四十六条骨架条目（语料第 239 行，两款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article46 : Sec := Generated.LaborLaw.sec_46

/-- 第四十七条骨架条目（语料第 243 行，一款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article47 : Sec := Generated.LaborLaw.sec_47

/-- 第四十八条骨架条目（语料第 245 行，两款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article48 : Sec := Generated.LaborLaw.sec_48

/-- 第四十九条骨架条目（语料第 249 行，一款五项）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article49 : Sec := Generated.LaborLaw.sec_49

/-- 第五十条骨架条目（语料第 261 行，一款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article50 : Sec := Generated.LaborLaw.sec_50

/-- 第五十一条骨架条目（语料第 263 行，一款）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def article51 : Sec := Generated.LaborLaw.sec_51

/-! ## 一、第四十六条第一款：按劳分配与同工同酬 -/

/-- 一条计酬记录：岗位编号 `post`、工作量 `workload`（以件或分钟计的整数）、实付报酬
`payFen`（分）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PayRecord where
  post : Nat
  workload : Nat
  payFen : Nat
  deriving DecidableEq, Repr

/-- 第 46 条第一款意义上的「同工」：同一岗位且同一工作量。两项都相同才构成同工。 -/
@[legal_model]
def SameWork (a b : PayRecord) : Prop := a.post = b.post ∧ a.workload = b.workload

/-- 一组计酬记录满足「同工同酬」：任意两条同工记录的报酬严格相等。注意这是逐对约束，
不涉及平均值或总额。 -/
@[legal_model]
def EqualPayForEqualWork (rs : List PayRecord) : Prop :=
  ∀ a, a ∈ rs → ∀ b, b ∈ rs → SameWork a b → a.payFen = b.payFen

/-- 一分钱之差即违反同工同酬：同岗位同工作量的两条记录只要报酬相差 1 分，该组即不合第 46 条
第一款。定理对任意岗位、工作量与基数成立，不依赖具体数额。 -/
theorem one_fen_difference_breaks (post workload payFen : Nat) :
    ¬ EqualPayForEqualWork [⟨post, workload, payFen⟩, ⟨post, workload, payFen + 1⟩] := by
  intro h
  have h₁ : payFen = payFen + 1 := h ⟨post, workload, payFen⟩ (by simp)
    ⟨post, workload, payFen + 1⟩ (by simp) ⟨rfl, rfl⟩
  omega

/-- 反例方向：不同岗位的两条记录报酬相差悬殊，仍不违反第 46 条第一款——「同工同酬」以同工为
前提，跨岗位的报酬差异不在本条射程内（其正当性由第 47 条的岗位评价与按劳分配处理）。 -/
theorem different_post_not_covered :
    EqualPayForEqualWork [⟨7, 160, 500000⟩, ⟨8, 160, 900000⟩] := by
  intro a ha b hb hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd hs.1 (by decide)
  · exact absurd hs.1.symm (by decide)
  · rfl

/-- 同岗位但工作量不同不属「同工」：报酬差异不被第 46 条第一款禁止，这是按劳分配原则留下的
量化空间。 -/
theorem different_workload_not_covered :
    EqualPayForEqualWork [⟨7, 120, 300000⟩, ⟨7, 160, 400000⟩] := by
  intro a ha b hb hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd hs.2 (by decide)
  · exact absurd hs.2.symm (by decide)
  · rfl

/-- 只要一组记录中出现一对同工不同酬，该组即违反同工同酬：违规判定按「对」进行，与名单长度、
其他记录是否一致无关。 -/
theorem one_pair_breaks_group (rs : List PayRecord) (a b : PayRecord)
    (ha : a ∈ rs) (hb : b ∈ rs) (hs : SameWork a b) (hne : a.payFen ≠ b.payFen) :
    ¬ EqualPayForEqualWork rs := by
  intro h
  exact hne (h a ha b hb hs)

/-- 人均持平的名单仍可违反同工同酬：三人报酬总额恰为 3 × 300000（人均一致），但同岗位同工作量
的两人相差 1 分，仍不合第 46 条第一款。故同工同酬不能以人均或总额口径校验。 -/
theorem equal_mean_still_violates :
    (¬ EqualPayForEqualWork
        [⟨7, 160, 300000⟩, ⟨7, 160, 300001⟩, ⟨9, 160, 299999⟩]) ∧
      (300000 + 300001 + 299999 = 3 * 300000) := by
  refine ⟨?_, by decide⟩
  intro h
  have h₁ : 300000 = 300001 := h ⟨7, 160, 300000⟩ (by simp)
    ⟨7, 160, 300001⟩ (by simp) ⟨rfl, rfl⟩
  omega

/-! ## 二、第四十六条第二、三款：工资水平与工资总量 -/

/-- 相邻两个年度的工资水平（分/年）与该年度经济是否增长（外部认定的布尔事实）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure WageTrend where
  prevLevelFen : Nat
  currLevelFen : Nat
  economyGrew : Bool
  deriving DecidableEq, Repr

/-- 「工资水平在经济发展的基础上逐步提高」：经济指标上升的年度，工资水平不得下降。 -/
@[legal_model]
def StepsUp (t : WageTrend) : Prop := t.economyGrew = true → t.prevLevelFen ≤ t.currLevelFen

/-- 经济上升年份工资水平下降，违反第 46 条第二款。 -/
theorem decline_in_growth_year_breaks (prev curr : Nat) (h : curr < prev) :
    ¬ StepsUp ⟨prev, curr, true⟩ := by
  intro hs
  have h' : prev ≤ curr := hs rfl
  omega

/-- 工资水平持平不违反「逐步提高」：本款是方向性约束，不是逐年严格递增要求。 -/
theorem flat_year_not_a_breach (level : Nat) : StepsUp ⟨level, level, true⟩ := by
  intro _
  exact Nat.le_refl level

/-- 经济未增长的年度不落入本款「在经济发展的基础上」的前提：水平下降不受第 46 条第二款约束
（是否另有集体合同或工资总额管理约束不在本条）。 -/
theorem decline_without_growth_not_covered : StepsUp ⟨100, 99, false⟩ := by
  intro h
  exact absurd h (by decide)

/-! ## 三、第四十七条：用人单位自主确定工资分配方式与水平 -/

/-- 用人单位行使第 47 条自主权时的事实：拟定的工资水平（分）、当地最低工资标准（分）、
拟定方案是否保持同工同酬。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure AutonomyExercise where
  proposedLevelFen : Nat
  localStandardFen : Nat
  respectsEqualPay : Bool
  deriving DecidableEq, Repr

/-- 第 47 条「依法自主确定」的合法域：不得低于第 48 条第二款当地标准，且不得违反第 46 条
同工同酬。 -/
@[legal_model]
def AutonomyLawful (a : AutonomyExercise) : Prop :=
  a.localStandardFen ≤ a.proposedLevelFen ∧ a.respectsEqualPay = true

/-- 自主权不含低于下限的自主：拟定水平低于当地标准时，「自主确定」不能使方案合法。 -/
theorem autonomy_cannot_go_below_floor (a : AutonomyExercise)
    (h : a.proposedLevelFen < a.localStandardFen) : ¬ AutonomyLawful a := by
  intro hl
  have := hl.1
  omega

/-- 自主权不含违反同工同酬的分配方式：即使水平高于下限，方案内部若同工不同酬仍不合法，
「自主确定分配方式」不能突破第 46 条第一款。 -/
theorem autonomy_cannot_breach_equal_pay (a : AutonomyExercise)
    (h : a.respectsEqualPay = false) : ¬ AutonomyLawful a := by
  intro hl
  unfold AutonomyLawful at hl
  rw [h] at hl
  exact absurd hl.2 (by decide)

/-- 自主权的两端边界：恰等于当地标准仍在自主范围内（第 47 条只要求「依法」，不要求高于下限）；
同时本条不设工资上限，任意高的水平只要守住下限与同工同酬即为合法自主。故第 46 条第三款的
工资总量调控不构成本条意义上的个体上限。 -/
theorem autonomy_range (s k : Nat) :
    AutonomyLawful ⟨s, s, true⟩ ∧ AutonomyLawful ⟨s + k, s, true⟩ :=
  ⟨⟨Nat.le_refl s, rfl⟩, ⟨Nat.le_add_right s k, rfl⟩⟩

/-! ## 四、第四十八条：最低工资保障与偏序下限 -/

/-- 第 48 条第二款的比较对象：实付工资（分/月）与当地最低工资标准（分/月，由省级人民政府
规定，本模块不建模其数值）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure WageFloor where
  paidFen : Nat
  standardFen : Nat
  deriving DecidableEq, Repr

/-- 第 48 条第二款：实付工资不得低于当地最低工资标准。 -/
@[legal_model]
def MeetsLocalFloor (w : WageFloor) : Prop := w.standardFen ≤ w.paidFen

/-- 下限的差额刻画：合规当且仅当存在非负差额。第 48 条第二款是偏序下界，不是等式，也不是
「按标准支付」的同义反复。 -/
theorem floor_iff_exists_surplus (w : WageFloor) :
    MeetsLocalFloor w ↔ ∃ d, w.paidFen = w.standardFen + d := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Nat.le.dest h
    exact ⟨d, hd.symm⟩
  · rintro ⟨d, hd⟩
    unfold MeetsLocalFloor
    rw [hd]
    exact Nat.le_add_right w.standardFen d

/-- 1 分钱边界：标准为正时，实付恰等于标准合规，少 1 分即不合第 48 条第二款——本条没有
「四舍五入」或容忍度空间。 -/
theorem floor_boundary_one_fen (s : Nat) (hs : 0 < s) :
    MeetsLocalFloor ⟨s, s⟩ ∧ ¬ MeetsLocalFloor ⟨s - 1, s⟩ := by
  refine ⟨Nat.le_refl s, ?_⟩
  intro h
  have h' : s ≤ s - 1 := h
  omega

/-- 标准上调可使原本合规的给付转为不合规：最低工资调整对已定工资具有向下硬约束的方向性，
合规状态不是对工资数额的单调不变性质。 -/
theorem raising_standard_breaks (paid s' : Nat) (hlt : paid < s') :
    ¬ MeetsLocalFloor ⟨paid, s'⟩ := by
  intro h
  have h' : s' ≤ paid := h
  omega

/-- 实付提高不会破坏合规：第 48 条第二款对给付方向单调（提高支付永远不使合规转为不合规）。 -/
theorem raising_pay_preserves (w : WageFloor) (h : MeetsLocalFloor w) (k : Nat) :
    MeetsLocalFloor ⟨w.paidFen + k, w.standardFen⟩ := by
  have h' : w.standardFen ≤ w.paidFen := h
  show w.standardFen ≤ w.paidFen + k
  omega

/-- 双重下限「就高」：当同一工资同时受《劳动合同法》第 20 条口径的试用期下限 `p`（该口径的
计算见 `CnLaw/Semantics/Social/LaborContract/Basic.lean`，本模块不重复定义）与第 48 条第二款
当地标准 `s` 约束时，合规等价于实付不低于两者较大值。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem two_floors_take_higher (paid p s : Nat) :
    (p ≤ paid ∧ s ≤ paid) ↔ max p s ≤ paid := by
  constructor
  · rintro ⟨hp, hs⟩
    omega
  · intro h
    exact ⟨Nat.le_trans (Nat.le_max_left p s) h,
      Nat.le_trans (Nat.le_max_right p s) h⟩

/-! ## 五、第四十九条：五项参考因素的封闭清单 -/

/-- 第 49 条列举的五项参考因素，顺序与语料一致。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive MinWageFactor where
  /-- （一）劳动者本人及平均赡养人口的最低生活费用。 -/
  | livingCost
  /-- （二）社会平均工资水平。 -/
  | averageWage
  /-- （三）劳动生产率。 -/
  | productivity
  /-- （四）就业状况。 -/
  | employment
  /-- （五）地区之间经济发展水平的差异。 -/
  | regionalGap
  deriving DecidableEq, Repr

/-- 第 49 条的完整因素清单。 -/
@[legal_model]
def allFactors : List MinWageFactor :=
  [.livingCost, .averageWage, .productivity, .employment, .regionalGap]

/-- 「应当综合参考」：参考因素集合必须覆盖第 49 条五项。 -/
@[legal_model]
def CoversAllFactors (l : List MinWageFactor) : Prop := ∀ f, f ∈ allFactors → f ∈ l

/-- 清单的规模与纯度：五项，无重复，且任何第 49 条意义上的因素都在这五项之内——本条的列举
没有「等」字兜底，是封闭清单。 -/
theorem five_factors_enumerated :
    allFactors.length = 5 ∧ allFactors.Nodup ∧ (∀ f : MinWageFactor, f ∈ allFactors) := by
  refine ⟨rfl, by decide, ?_⟩
  intro f
  cases f <;> decide

/-- 漏项即不合「综合参考」：任一被遗漏的因素都使参考集合不覆盖第 49 条，与该集合其余部分是否
合规无关。 -/
theorem missing_factor_breaks (l : List MinWageFactor) (f : MinWageFactor)
    (hmem : f ∈ allFactors) (hnot : f ∉ l) : ¬ CoversAllFactors l := by
  intro hc
  exact hnot (hc f hmem)

/-- 只参考前四项（漏「地区之间经济发展水平的差异」）不合第 49 条：列举五项为封闭清单，
不得以其余四项已参考为由认定「综合参考」成立。 -/
theorem four_factors_insufficient :
    ¬ CoversAllFactors [.livingCost, .averageWage, .productivity, .employment] :=
  missing_factor_breaks _ .regionalGap (by decide) (by decide)

/-! ## 六、第五十条：货币形式、支付对象与按月支付 -/

/-- 支付形式：现金与银行转账属货币形式，实物与购物卡等属非货币形式。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PayForm where
  | currency
  | bankTransfer
  | inKind
  deriving DecidableEq, Repr

/-- 第 50 条第一款「以货币形式」：只承认货币形态的给付，不区分现金与转账。 -/
@[legal_model]
def MonetaryForm (f : PayForm) : Prop := f = .currency ∨ f = .bankTransfer

/-- 实物折抵工资不合「以货币形式」：以实物、购物卡等替代货币给付不满足第 50 条第一款。 -/
theorem in_kind_not_monetary : ¬ MonetaryForm .inKind := by
  intro h
  rcases h with h | h <;> exact absurd h (by decide)

/-- 受领对象：是否支付给劳动者本人，或是否经劳动者授权由他人代领（授权存在与否属外部事实）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PaymentTarget where
  paidToWorker : Bool
  authorizedAgent : Bool
  deriving DecidableEq, Repr

/-- 第 50 条第一款「支付给劳动者本人」：本人受领，或经其授权代领。 -/
@[legal_model]
def TargetsWorker (t : PaymentTarget) : Prop := t.paidToWorker = true ∨ t.authorizedAgent = true

/-- 既非本人受领又无授权的支付不合「支付给劳动者本人」。 -/
theorem payment_to_third_party_fails : ¬ TargetsWorker ⟨false, false⟩ := by
  intro h
  rcases h with h | h <;> exact absurd h (by decide)

/-- 公历月份。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Month where
  | jan | feb | mar | apr | may | jun | jul | aug | sep | oct | nov | dec
  deriving DecidableEq, Repr

/-- 某月的日数；`leap` 只影响二月（平年 28 日、闰年 29 日）。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def daysInMonth (m : Month) (leap : Bool) : Nat :=
  match m with
  | .feb => if leap then 29 else 28
  | .apr | .jun | .sep | .nov => 30
  | _ => 31

/-- 「按月支付」的间隔上限：两次支付之间的间隔不得超过该自然月的日数。 -/
@[legal_model]
def MonthlyCadence (m : Month) (leap : Bool) (intervalDays : Nat) : Prop :=
  intervalDays ≤ daysInMonth m leap

/-- 日历边界：31 日间隔在一月合规、在四月（30 日）不合规；二月平年 28 日合规而 29 日不合规，
闰年 29 日合规而 30 日不合规。故「按月」的合规判断依赖具体月份，不存在脱离月历的单一常数。 -/
theorem monthly_calendar_boundaries :
    MonthlyCadence .jan false 31 ∧ ¬ MonthlyCadence .apr false 31 ∧
      MonthlyCadence .feb false 28 ∧ ¬ MonthlyCadence .feb false 29 ∧
      MonthlyCadence .feb true 29 ∧ ¬ MonthlyCadence .feb true 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold MonthlyCadence; decide)

/-- 全月统一上界：某间隔对所有月份（含闰年）都合规，当且仅当它不超过 28 日——与月份无关的
统一阈值是最短月（平年二月），31 日只是最长月的单独阈值。故「按月」不存在一个可以脱离具体
月份适用的单一日数常数。 -/
theorem monthly_cadence_uniform_bound (n : Nat) :
    (∀ (m : Month) (l : Bool), MonthlyCadence m l n) ↔ n ≤ 28 := by
  constructor
  · intro h
    have h₁ : MonthlyCadence .feb false n := h .feb false
    simpa [MonthlyCadence, daysInMonth] using h₁
  · intro h m l
    have h₁ : n ≤ 28 := h
    cases m <;> cases l <;> simp [MonthlyCadence, daysInMonth] <;> omega

/-- 更短间隔永远合规：按日、按周、按半月支付均满足「按月」的上限要求，故本条是间隔上限，
不是「必须恰好每月一次」的频率义务。 -/
theorem shorter_interval_ok (m : Month) (l : Bool) (n : Nat) (h : n ≤ 28) :
    MonthlyCadence m l n := by
  cases m <;> cases l <;> simp [MonthlyCadence, daysInMonth] <;> omega

/-- 一笔扣减：金额（分）与是否有法定或约定依据（外部认定）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Deduction where
  amountFen : Nat
  justified : Bool
  deriving DecidableEq, Repr

/-- 第 50 条第二款的扣减合法性：以存在法定或约定依据为前提。 -/
@[legal_model]
def DeductionLawful (d : Deduction) : Prop := d.justified = true

/-- 一笔迟延：迟延日数与是否有正当理由（外部认定）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Arrears where
  delayDays : Nat
  justified : Bool
  deriving DecidableEq, Repr

/-- 第 50 条第二款的拖欠合法性：以存在正当理由为前提。 -/
@[legal_model]
def ArrearsLawful (a : Arrears) : Prop := a.justified = true

/-- 扣减的合法性不可能由金额推出：同样 5000 分的两笔扣减，一笔有依据、一笔没有，前者不构成
「克扣」、后者构成。故第 50 条第二款的判断必须引入金额之外的外部事实。 -/
theorem deduction_legality_not_from_amount :
    ∃ d₁ d₂ : Deduction,
      d₁.amountFen = d₂.amountFen ∧ DeductionLawful d₁ ∧ ¬ DeductionLawful d₂ :=
  ⟨⟨5000, true⟩, ⟨5000, false⟩, rfl, by unfold DeductionLawful; rfl, by
    unfold DeductionLawful; decide⟩

/-- 迟延 1 日且无正当理由即落入「无故拖欠」：第 50 条第二款不设宽限期，迟延的轻重只影响责任
承担，不影响义务是否被违反。 -/
theorem one_day_arrears_breaks : ¬ ArrearsLawful ⟨1, false⟩ := by
  intro h
  unfold ArrearsLawful at h
  exact absurd h (by decide)

/-- 第 50 条第一款的复合事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PaymentDuty where
  form : PayForm
  target : PaymentTarget
  month : Month
  leap : Bool
  intervalDays : Nat
  deriving DecidableEq, Repr

/-- 第 50 条第一款合规：货币形式、支付给本人、按月支付，三要件并列。 -/
@[legal_model]
def Art50Compliant (d : PaymentDuty) : Prop :=
  MonetaryForm d.form ∧ TargetsWorker d.target ∧ MonthlyCadence d.month d.leap d.intervalDays

/-- 三要件相互独立、缺一即违反：实物支付、付给第三人、间隔超月各破一个要件，同时满足三要件的
实例才合规。第 50 条第一款不是「择一」条款，任一要件缺失都不能由另外两要件补齐。 -/
theorem art50_three_elements_independent :
    ¬ Art50Compliant ⟨.inKind, ⟨true, false⟩, .jan, false, 31⟩ ∧
      ¬ Art50Compliant ⟨.currency, ⟨false, false⟩, .jan, false, 31⟩ ∧
      ¬ Art50Compliant ⟨.currency, ⟨true, false⟩, .apr, false, 31⟩ ∧
      Art50Compliant ⟨.bankTransfer, ⟨true, false⟩, .jan, false, 31⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    unfold Art50Compliant at h
    exact in_kind_not_monetary h.1
  · intro h
    unfold Art50Compliant at h
    exact payment_to_third_party_fails h.2.1
  · intro h
    unfold Art50Compliant at h
    have h₃ : MonthlyCadence .apr false 31 := h.2.2
    exact absurd h₃ (by unfold MonthlyCadence; decide)
  · unfold Art50Compliant
    exact ⟨Or.inr rfl, Or.inl rfl, by unfold MonthlyCadence; decide⟩

/-! ## 七、第五十一条：视为提供正常劳动的三类情形 -/

/-- 第 51 条列举的三类情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PayOccasion where
  /-- 法定休假日。 -/
  | statutoryHoliday
  /-- 婚丧假期间。 -/
  | marriageOrFuneralLeave
  /-- 依法参加社会活动期间。 -/
  | publicActivity
  deriving DecidableEq, Repr

/-- 第 51 条的三类情形清单。 -/
@[legal_model]
def allOccasions : List PayOccasion :=
  [.statutoryHoliday, .marriageOrFuneralLeave, .publicActivity]

/-- 计薪周期的工资事实：应出勤日数、其中属第 51 条情形的日数、其他缺勤日数、日工资（分）、
单位实际扣减日数。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure PayPeriod where
  scheduledDays : Nat
  occasionDays : Nat
  otherAbsenceDays : Nat
  dailyFen : Nat
  deductedDays : Nat
  deriving DecidableEq, Repr

/-- 依法应付：日工资乘「应出勤日数扣除其他缺勤日数」。第 51 条情形的日数不出现在扣减项中，
即视为提供正常劳动。 -/
@[legal_model]
def dueFen (p : PayPeriod) : Nat := p.dailyFen * (p.scheduledDays - p.otherAbsenceDays)

/-- 单位实付：日工资乘「应出勤日数扣除实际扣减日数」。 -/
@[legal_model]
def paidFen (p : PayPeriod) : Nat := p.dailyFen * (p.scheduledDays - p.deductedDays)

/-- 第 51 条合规：实际扣减日数不得超过非本条情形的缺勤日数。 -/
@[legal_model]
def Art51Compliant (p : PayPeriod) : Prop := p.deductedDays ≤ p.otherAbsenceDays

/-- 情形穷尽性：第 51 条的三类情形构成封闭清单，任何情形都在其中，不存在第四类「视为提供
正常劳动」的情形（其他假期或休息日的工资效果须另有法定依据）。 -/
theorem occasions_exhaustive (o : PayOccasion) : o ∈ allOccasions := by
  cases o <;> decide

/-- 把第 51 条情形计入扣减即违规：单位扣减日数超过其他缺勤日数，即把法定休假日、婚丧假或
社会活动日当作缺勤扣款，不合第 51 条。 -/
theorem deducting_occasion_days_fails (p : PayPeriod) (h : p.otherAbsenceDays < p.deductedDays) :
    ¬ Art51Compliant p := by
  intro hc
  have h' : p.deductedDays ≤ p.otherAbsenceDays := hc
  omega

/-- 少付的判定式：日工资为正、扣减不超过应出勤日数时，实付低于应付当且仅当扣减日数超过其他
缺勤日数——即多扣的日数正是第 51 条情形日数。此式给出「视为提供正常劳动」的可计算边界。 -/
theorem shortfall_iff_deducted_occasion_days (p : PayPeriod) (hd : 0 < p.dailyFen)
    (ho : p.otherAbsenceDays ≤ p.scheduledDays) (hdd : p.deductedDays ≤ p.scheduledDays) :
    paidFen p < dueFen p ↔ p.otherAbsenceDays < p.deductedDays := by
  unfold paidFen dueFen
  rw [Nat.mul_lt_mul_left hd]
  omega

/-- 情形日数与一般缺勤的差别：应出勤日数与日工资相同的前提下，其他缺勤日数增加会减少应付
工资，而第 51 条情形日数不进入扣减项，故不产生同样的减付效果。本定理给出缺勤类型导致的
严格少付（不是等号）。 -/
theorem occasion_days_not_deductible_other_absence_is (p q : PayPeriod)
    (hpos : 0 < p.dailyFen) (hs : p.scheduledDays = q.scheduledDays)
    (hd : p.dailyFen = q.dailyFen) (ho : p.otherAbsenceDays < q.otherAbsenceDays)
    (hle : q.otherAbsenceDays ≤ q.scheduledDays) :
    dueFen q < dueFen p := by
  unfold dueFen
  rw [hs, hd]
  rw [hd] at hpos
  rw [Nat.mul_lt_mul_left hpos]
  omega

/-! ## 八、跨条组合：第 46 条第二款与第 48 条第二款的规范层次 -/

/-- 宏观「工资水平逐步提高」（第 46 条第二款）成立不推出个体给付达到当地最低工资标准
（第 48 条第二款）：单位平均工资从 `s` 升到 `s + 1` 满足逐步提高，而个体实付 `s` 仍低于
`s + 1000` 的标准。集合层面的水平上升与个体层面的下限是不同规范层次，前者不能替代后者。 -/
theorem level_rise_does_not_imply_individual_floor (s : Nat) :
    StepsUp ⟨s, s + 1, true⟩ ∧ ¬ MeetsLocalFloor ⟨s, s + 1000⟩ := by
  refine ⟨?_, ?_⟩
  · intro _
    have h' : s ≤ s + 1 := Nat.le_add_right s 1
    exact h'
  · intro h
    have h' : s + 1000 ≤ s := h
    omega

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨46, 0⟩, "1"⟩
  quotation := "工资分配应当遵循按劳分配原则，实行同工同酬。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (ArrearsLawful, Art50Compliant, Art51Compliant, AutonomyLawful, CoversAllFactors, DeductionLawful, EqualPayForEqualWork, MeetsLocalFloor, MonetaryForm, MonthlyCadence, SameWork, StepsUp, TargetsWorker, allFactors, allOccasions, dueFen, paidFen)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 46 至 51 条核对工资分配原则、最低工资与支付要求"
      scopeNote := "第 46 条的同工同酬为原则性要求，具体数额须援引最低工资标准等外部参数"
      assumptions := ["工资以货币形式按月支付，同工同酬比较的对象须同一"]
      externalFacts := ["工资数额、支付周期、同工同酬的比较对象与最低工资标准"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawWages
