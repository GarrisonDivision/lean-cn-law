import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 劳动法第十一章「监督检查」的职权、级别与程序要件

《中华人民共和国劳动法》（1994-07-05 通过，2018-12-29 修正）第八十五条至第八十八条。
语料：`corpus/labor_law.md` 第 383 至 393 行（章标题在第 381 行）。骨架：`sec_85` 至 `sec_88`。

本章把四类监督检查主体的权限分层建模：

1. 第八十五条：县级以上各级人民政府劳动行政部门对遵守劳动法律法规的情况监督检查，
   对违法行为有权制止，并责令改正；
2. 第八十六条第一款：监督检查人员执行公务有权进入用人单位、查阅必要资料、检查劳动场所；
   第二款：执行公务必须出示证件、秉公执法并遵守有关规定；
3. 第八十七条：县级以上各级人民政府有关部门在各自职责范围内监督；
4. 第八十八条第一款：各级工会监督；第二款：任何组织和个人有权检举和控告。

三条限定条件在模型中是分开的，不能互相顶替：

- **级别**：只约束政府主体（第八十五、八十七条的「县级以上」）。第八十八条写的是
  「各级工会」，故工会不受该门槛限制（`levelRequired`、`union_ignores_level`）；
- **职权**：制止权与责令改正权只授予劳动行政部门，有关部门与工会只有监督权
  （`enforcement_exclusive`、`union_monitor_only`、`department_monitor_only`）；
- **程序**：现场三项权力以第八十六条第二款的三项义务同时具备为要件，缺一即为程序违法
  （`onsite_requires_process`、`procedural_defect_iff`）。

建模边界：

- 「依法」所指的实体依据、「秉公执法」的具体判断标准由外部规范核定，本模块只把它们
  当作调用方给定的布尔事实；本模块不判断某个具体行为是否实际违反劳动法律法规；
- 第八十七条「各自职责范围内」以调用方核定的 `Context.inOwnScope` 表示，本模块不判断
  某项事务是否属于某部门的职责范围（属机构编制与职权划分问题）；
- 第八十八条与《工会法》第二十三条至第二十五条的跨法对比已由
  `CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean` 记录，本模块只建劳动法一侧，
  不重复跨法结论；
- 本章不含处罚种类与幅度，罚则见 `LaborLawLiability.lean`；监督检查的具体程序期限
  （立案、调查、结案）见《劳动保障监察条例》语义模块
  `CnLaw/Semantics/Social/LaborInspection/`。
-/

namespace CnLaw.Semantics.LaborLawInspection

open CnLaw.Generated.LaborLaw

/-! ## 一、主体、级别与权力类型 -/

/-- 政府主体的级别。第八十五、八十六条限定「县级以上」；第八十八条的工会不在其中。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive GovLevel where
  /-- 乡、民族乡、镇（低于县级）。 -/
  | township
  /-- 县级（含县、不设区的市、市辖区）。 -/
  | county
  /-- 设区的市级。 -/
  | prefecture
  /-- 省级。 -/
  | provincial
  deriving DecidableEq, Repr

/-- 「县级以上」的判定。 -/
@[legal_model]
def atOrAboveCounty : GovLevel → Bool
  | .township => false
  | .county => true
  | .prefecture => true
  | .provincial => true

/-- 第八十五至八十八条出现的主体。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Subject where
  /-- 县级以上各级人民政府劳动行政部门（第八十五、八十六条）。 -/
  | laborAdministration
  /-- 县级以上各级人民政府有关部门（第八十七条）。 -/
  | otherDepartment
  /-- 各级工会（第八十八条第一款）。 -/
  | tradeUnion
  /-- 第八十八条第二款的「组织」。 -/
  | organization
  /-- 第八十八条第二款的「个人」。 -/
  | individual
  deriving DecidableEq, Repr

/-- 受「县级以上」门槛约束的主体只有两类政府主体；工会为「各级工会」。 -/
@[legal_model]
def levelRequired : Subject → Bool
  | .laborAdministration => true
  | .otherDepartment => true
  | .tradeUnion => false
  | .organization => false
  | .individual => false

/-- 本章授予的行为类型。`report` 是权利而非职权，见 `report_not_competence`。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Power where
  /-- 监督（第八十五、八十七、八十八条）。 -/
  | monitor
  /-- 制止违法行为（第八十五条）。 -/
  | stop
  /-- 责令改正（第八十五条）。 -/
  | orderCorrection
  /-- 进入用人单位了解情况（第八十六条第一款）。 -/
  | enter
  /-- 查阅必要的资料（第八十六条第一款）。 -/
  | reviewMaterials
  /-- 对劳动场所进行检查（第八十六条第一款）。 -/
  | inspectWorkplace
  /-- 检举和控告（第八十八条第二款）。 -/
  | report
  deriving DecidableEq, Repr

/-- 职权表。只有劳动行政部门有制止权与责令改正权；有关部门与工会只有监督权。 -/
@[legal_model]
def competence (s : Subject) (p : Power) : Bool :=
  match s, p with
  | .laborAdministration, .monitor => true
  | .laborAdministration, .stop => true
  | .laborAdministration, .orderCorrection => true
  | .laborAdministration, .enter => true
  | .laborAdministration, .reviewMaterials => true
  | .laborAdministration, .inspectWorkplace => true
  | .otherDepartment, .monitor => true
  | .tradeUnion, .monitor => true
  | _, _ => false

/-- 第八十六条第一款的三项现场权力。 -/
@[legal_model]
def onSite : Power → Bool
  | .enter => true
  | .reviewMaterials => true
  | .inspectWorkplace => true
  | _ => false

/-- 第八十五条的制止权与责令改正权。 -/
@[legal_model]
def enforcement : Power → Bool
  | .stop => true
  | .orderCorrection => true
  | _ => false

/-- 第八十六条第二款的三项程序义务。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Process where
  /-- 出示证件。 -/
  credentialsShown : Bool
  /-- 秉公执法。 -/
  impartial : Bool
  /-- 遵守有关规定。 -/
  followsRules : Bool
  deriving DecidableEq, Repr

/-- 三项程序义务须同时具备。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def Process.complete (q : Process) : Bool :=
  q.credentialsShown && q.impartial && q.followsRules

/-- 级别与「各自职责范围内」两项外部事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Context where
  level : GovLevel
  /-- 第八十七条的「各自职责范围内」。只对有关部门产生限制，见 `scope_binds_only_department`。 -/
  inOwnScope : Bool
  deriving DecidableEq, Repr

/-- 级别门槛：只对政府主体生效。 -/
@[legal_model]
def levelGate (c : Context) (s : Subject) : Bool :=
  if levelRequired s then atOrAboveCounty c.level else true

/-- 在职权表之上叠加第八十七条的职责范围限制。 -/
@[legal_model]
def withinScope (c : Context) (s : Subject) (p : Power) : Bool :=
  if s = .otherDepartment then c.inOwnScope && competence s p else competence s p

/-- 监督检查行为的合法性判定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Legality where
  /-- 主体、级别与程序均无欠缺。 -/
  | authorized
  /-- 主体无该项职权，或政府主体低于县级。 -/
  | outsideCompetence
  /-- 有职权但未同时履行第八十六条第二款的三项义务。 -/
  | proceduralDefect
  deriving DecidableEq, Repr

/-- 第八十八条第二款的检举控告权不设主体、级别与程序限制，故单列一支。 -/
@[legal_model]
def assess (c : Context) (s : Subject) (q : Process) (p : Power) : Legality :=
  if p = .report then .authorized
  else if levelGate c s then
    if withinScope c s p then
      if onSite p then
        (if q.complete then .authorized else .proceduralDefect)
      else .authorized
    else .outsideCompetence
  else .outsideCompetence

/-! ## 二、合法性的完整刻画 -/

/-- 合法性判定与三项条件等价。检举控告不受任何限制；其余权力的成立同时要求级别门槛
通过（对政府主体）、职权具备，且现场权力还要求三项程序义务齐备。 -/
theorem authorized_iff (c : Context) (s : Subject) (q : Process) (p : Power) :
    assess c s q p = .authorized ↔
      p = .report ∨
        (levelGate c s = true ∧ withinScope c s p = true ∧
          (onSite p = true → q.complete = true)) := by
  unfold assess
  by_cases hp : p = .report
  · simp [hp]
  · by_cases hl : levelGate c s = true
    · by_cases hw : withinScope c s p = true
      · by_cases ho : onSite p = true
        · by_cases hq : q.complete = true
          · simp [hp, hl, hw, ho, hq]
          · simp [hp, hl, hw, ho, hq]
        · simp [hp, hl, hw, ho]
      · simp [hp, hl, hw]
    · simp [hp, hl]

/-- 程序违法的完整刻画：级别门槛通过、职权具备、属现场权力，且三项义务未同时具备。 -/
theorem procedural_defect_iff (c : Context) (s : Subject) (q : Process) (p : Power) :
    assess c s q p = .proceduralDefect ↔
      p ≠ .report ∧ levelGate c s = true ∧ withinScope c s p = true ∧
        onSite p = true ∧ q.complete = false := by
  unfold assess
  by_cases hp : p = .report
  · simp [hp]
  · by_cases hl : levelGate c s = true
    · by_cases hw : withinScope c s p = true
      · by_cases ho : onSite p = true
        · by_cases hq : q.complete = true
          · simp [hp, hl, hw, ho, hq]
          · simp [hp, hl, hw, ho, hq]
        · simp [hp, hl, hw, ho]
      · simp [hp, hl, hw]
    · simp [hp, hl]

/-! ## 三、级别门槛只及于政府主体 -/

/-- 政府主体低于县级时不享有任何监督检查职权，检举控告除外。 -/
theorem below_county_government_no_power (c : Context) (s : Subject) (q : Process) (p : Power)
    (hl : c.level = .township) (hs : levelRequired s = true) :
    assess c s q p = .outsideCompetence ↔ p ≠ .report := by
  unfold assess
  by_cases hp : p = .report
  · simp [hp]
  · simp [hp, levelGate, hs, hl, atOrAboveCounty]

/-- 第八十八条的「各级工会」不受「县级以上」门槛限制：无论政府主体的级别如何，
工会的监督权都成立。 -/
theorem union_ignores_level (c : Context) (q : Process) :
    assess c .tradeUnion q .monitor = .authorized := by
  simp [assess, levelGate, levelRequired, withinScope, competence, onSite]

/-- 任何组织和个人都有检举控告权，不受级别、职权与程序限制。 -/
theorem report_always_authorized (c : Context) (s : Subject) (q : Process) :
    assess c s q .report = .authorized := by
  simp [assess]

/-- 检举控告不列入职权表：它是第八十八条第二款的权利，不是行政职权，故对所有主体
一律为 `false`，其可行使性由 `assess` 单独给出。 -/
theorem report_not_competence (s : Subject) : competence s .report = false := by
  cases s <;> rfl

/-! ## 四、职权排他性 -/

/-- 制止权与责令改正权只属于劳动行政部门。 -/
theorem enforcement_exclusive (s : Subject) (p : Power) (hp : enforcement p = true)
    (hc : competence s p = true) : s = .laborAdministration := by
  cases s <;> cases p <;> simp [competence, enforcement] at hp hc ⊢

/-- 工会只有监督权：不具有制止、责令改正与任何现场检查权。 -/
theorem union_monitor_only (p : Power) : competence .tradeUnion p = true ↔ p = .monitor := by
  cases p <;> simp [competence]

/-- 有关部门只有监督权。其职权与劳动行政部门相同之处仅此一项。 -/
theorem department_monitor_only (p : Power) :
    competence .otherDepartment p = true ↔ p = .monitor := by
  cases p <;> simp [competence]

/-- 劳动行政部门的职权恰好是监督、制止、责令改正与三项现场权力。 -/
theorem labor_administration_powers (p : Power) :
    competence .laborAdministration p = true ↔
      p = .monitor ∨ p = .stop ∨ p = .orderCorrection ∨ p = .enter ∨
        p = .reviewMaterials ∨ p = .inspectWorkplace := by
  cases p <;> simp [competence]

/-- 监督权由劳动行政部门、有关部门与工会三方共享，其他主体不享有。 -/
theorem monitor_holders (s : Subject) :
    competence s .monitor = true ↔
      s = .laborAdministration ∨ s = .otherDepartment ∨ s = .tradeUnion := by
  cases s <;> simp [competence]

/-! ## 五、第八十六条第二款的程序要件 -/

/-- 现场权力成立的必要条件：三项程序义务必须同时具备。 -/
theorem onsite_requires_process (c : Context) (s : Subject) (q : Process) (p : Power)
    (ha : assess c s q p = .authorized) (ho : onSite p = true) : q.complete = true := by
  rcases (authorized_iff c s q p).mp ha with hp | ⟨_, _, h⟩
  · rw [hp] at ho
    simp [onSite] at ho
  · exact h ho

/-- 三项义务缺一即构成程序违法，且不因职权具备而治愈。 -/
theorem missing_credential_blocks_onsite (c : Context) (s : Subject) (q : Process) (p : Power)
    (hl : levelGate c s = true) (hw : withinScope c s p = true)
    (ho : onSite p = true) (hq : q.credentialsShown = false) :
    assess c s q p = .proceduralDefect := by
  have hne : p ≠ .report := by
    rintro rfl
    simp [onSite] at ho
  have hc : q.complete = false := by simp [Process.complete, hq]
  exact (procedural_defect_iff c s q p).mpr ⟨hne, hl, hw, ho, hc⟩

/-- 非现场权力（监督、制止、责令改正）不以第八十六条第二款的程序为要件。 -/
theorem non_onsite_no_process (c : Context) (s : Subject) (q : Process) (p : Power)
    (hl : levelGate c s = true) (hw : withinScope c s p = true)
    (ho : onSite p = false) : assess c s q p = .authorized :=
  (authorized_iff c s q p).mpr (Or.inr ⟨hl, hw, by simp [ho]⟩)

/-! ## 六、第八十七条的职责范围限制 -/

/-- 职责范围限制只作用于有关部门，其他主体的职权判定不受影响。 -/
theorem scope_binds_only_department (c : Context) (s : Subject) (p : Power)
    (hs : s ≠ .otherDepartment) : withinScope c s p = competence s p := by
  simp [withinScope, hs]

/-- 有关部门越出本部门职责范围即无监督权，即使级别达标。 -/
theorem department_out_of_scope (c : Context) (q : Process) (p : Power)
    (hl : atOrAboveCounty c.level = true) (hsc : c.inOwnScope = false) :
    assess c .otherDepartment q p = .outsideCompetence ∨ p = .report := by
  by_cases hp : p = .report
  · exact Or.inr hp
  · left
    simp [assess, hp, levelGate, levelRequired, hl, withinScope, competence, hsc]

/-! ## 七、与生成骨架的一致性核对 -/

/-- 本章四条在骨架中的条号与款数，确认建模范围与语料一致。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem scope_check :
    sec_85.articleNo = 85 ∧ sec_85.subs.length = 1 ∧
    sec_86.articleNo = 86 ∧ sec_86.subs.length = 2 ∧
    sec_87.articleNo = 87 ∧ sec_87.subs.length = 1 ∧
    sec_88.articleNo = 88 ∧ sec_88.subs.length = 2 := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨86, 0⟩, "1"⟩
  quotation := "县级以上各级人民政府劳动行政部门监督检查人员执行公务，有权进入用人单位了解执行劳动法律、法规的情况，查阅必要的资料，并对劳动场所进行检查。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (assess, atOrAboveCounty, competence, enforcement, levelGate, levelRequired, onSite, withinScope)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 85 至 88 条核对劳动监督检查的职权与程序"
      scopeNote := "第 86 条授予的是检查职权，处罚权见第 89 条以下"
      assumptions := ["检查主体层级与职权范围按条文列举确定"]
      externalFacts := ["检查主体层级、是否出示证件与检查范围"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawInspection
