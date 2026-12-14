import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.SocialInsuranceLaw

/-!
# CnLaw.Semantics.LaborLawSocialInsuranceRegistration — 第 72 条与社保法第 57、58 条

《劳动法》第 72 条第 2 款只规定实体义务（必须参加社会保险、缴纳社会保险费）；
《社会保险法》第 57、58 条在此之上加了两层**程序**义务（单位登记、职工参保登记）与
一个**兜底**机制（未登记时由经办机构核定应缴数额）。

## 原文

**《劳动法》第 72 条**：「社会保险基金按照保险类型确定资金来源，逐步实行社会统筹。
**用人单位和劳动者必须依法参加社会保险，缴纳社会保险费**。」

**《社会保险法》第 57 条第 1 款**：「用人单位应当**自成立之日起三十日内**凭营业执照、
登记证书或者单位印章，向当地社会保险经办机构申请办理社会保险登记。社会保险经办机构
应当自收到申请之日起十五日内予以审核，发给社会保险登记证件。」

**《社会保险法》第 58 条**：
第 1 款：「用人单位应当**自用工之日起三十日内**为其职工向社会保险经办机构申请办理
社会保险登记。**未办理社会保险登记的，由社会保险经办机构核定其应当缴纳的社会保险费**。」
第 2 款：「**自愿**参加社会保险的无雇工的个体工商户、未在用人单位参加社会保险的非全日制
从业人员以及其他灵活就业人员，应当向社会保险经办机构申请办理社会保险登记。」
第 3 款：「国家建立全国统一的个人社会保障号码。个人社会保障号码为公民身份号码。」

## 本模块要固定的三件事

**一、三层义务是三类不同的义务**：实体缴费义务（第 72 条）、单位主体登记义务
（第 57 条）、职工参保登记义务（第 58 条）。三者的主体、起算点、期限各自独立。

**二、未登记不免除缴费义务**。这是第 58 条第 1 款后半那个兜底核定的规范意义：登记
是程序，缴费是实体，程序没走不产生「不必缴」的后果，只改变数额的确定方式（已登记按
申报、未登记按核定）。本模块把这一点证成全称结论。

**三、两个「三十日」的起算点不同**：单位是「成立之日」，职工是「用工之日」。二者可以
相差任意长时间，因此两个登记义务的到期日不必相同。

建模边界：不核定「成立之日」「用工之日」的具体日期（属事实认定）；不判断两条登记义务
之间是否存在实务上的先后操作（**条文未规定前者为后者的条件，本模块不推定这种依赖**）；
不建模登记违法行为的罚则（第 84 条另属罚则体系）；不建模个人社会保障号码的编码规则，
第 58 条第 3 款只作规范提及。
-/

namespace CnLaw.Semantics.LaborLawSocialInsuranceRegistration

/-! ## 一、三层义务：实体与程序分离 -/

/-- 社会保险领域由三部条文分别设定的三层义务。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DutyLayer where
  /-- 实体层：参加社会保险、缴纳社会保险费（劳动法第 72 条第 2 款）。 -/
  | contribution
  /-- 程序层之一：用人单位主体登记（社保法第 57 条第 1 款）。 -/
  | entityRegistration
  /-- 程序层之二：为职工办理参保登记（社保法第 58 条第 1 款）。 -/
  | employeeRegistration
  deriving DecidableEq, Repr

/-- 三层义务的来源条文。 -/
@[legal_model]
def dutySource : DutyLayer → String
  | .contribution => "劳动法第72条第2款"
  | .entityRegistration => "社会保险法第57条第1款"
  | .employeeRegistration => "社会保险法第58条第1款"

/-- 三层各有独立来源，不是同一条文的三种表述。 -/
theorem three_layers_have_distinct_sources :
    dutySource .contribution ≠ dutySource .entityRegistration ∧
      dutySource .entityRegistration ≠ dutySource .employeeRegistration ∧
      dutySource .contribution ≠ dutySource .employeeRegistration := by
  unfold dutySource
  decide

/-- 义务的性质：实体或程序。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DutyNature where
  | substantive
  | procedural
  deriving DecidableEq, Repr

/-- 只有缴费义务是实体义务，两项登记都是程序义务。 -/
@[legal_model]
def dutyNatureOf : DutyLayer → DutyNature
  | .contribution => .substantive
  | .entityRegistration => .procedural
  | .employeeRegistration => .procedural

/-- 实体与程序的二分恰把三层分成 1 与 2。 -/
theorem one_substantive_two_procedural :
    dutyNatureOf .contribution = .substantive ∧
      dutyNatureOf .entityRegistration = .procedural ∧
      dutyNatureOf .employeeRegistration = .procedural := by
  decide

/-! ## 二、两个「三十日」：起算点不同 -/

/-- 单位登记的期限：三十日，照录第 57 条第 1 款。 -/
@[legal_model]
def registrationWindowDays : Nat := 30

/-- 单位登记的到期日：成立之日起三十日。 -/
@[legal_model]
def entityRegistrationDeadline (establishedDay : Nat) : Nat :=
  establishedDay + registrationWindowDays

/-- 职工参保登记的到期日：用工之日起三十日。 -/
@[legal_model]
def employeeRegistrationDeadline (firstWorkDay : Nat) : Nat :=
  firstWorkDay + registrationWindowDays

/-- 两个期限长度相同：都是三十日。 -/
theorem same_window_length :
    entityRegistrationDeadline 0 = employeeRegistrationDeadline 0 := by
  unfold entityRegistrationDeadline employeeRegistrationDeadline registrationWindowDays
  decide

/-- 但到期日由各自的起算点决定：用工晚于成立时，职工登记义务的到期日相应后移。 -/
theorem employee_deadline_follows_first_work_day (e f : Nat) (h : e < f) :
    entityRegistrationDeadline e < employeeRegistrationDeadline f := by
  unfold entityRegistrationDeadline employeeRegistrationDeadline registrationWindowDays
  exact Nat.add_lt_add_right h 30

/-- 反过来，用工早于成立不可能发生，故不存在职工登记到期日早于单位登记到期日的自然情形
    之外的情况——本定理只固定「到期日随起算点平移」这一算术事实，不对两起算点的先后作
    事实断言。 -/
theorem deadline_shifts_with_the_start_point (a b : Nat) (h : a = b) :
    entityRegistrationDeadline a = employeeRegistrationDeadline b := by
  unfold entityRegistrationDeadline employeeRegistrationDeadline registrationWindowDays
  rw [h]

/-- 期限非零：三十日是实数，不是零窗口。 -/
theorem window_is_positive : 0 < registrationWindowDays := by
  unfold registrationWindowDays
  decide

/-! ## 三、未登记不免除缴费义务（核心） -/

/-- 职工参保登记的状态。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive RegistrationState where
  /-- 已办理登记。 -/
  | registered
  /-- 未办理登记。 -/
  | notRegistered
  deriving DecidableEq, Repr

/-- 缴费义务是否成立：**只看是否存在用工，不看登记状态**。
    这是第 72 条第 2 款「必须……缴纳」与第 58 条第 1 款「为其职工」共同给出的判据。 -/
@[legal_model]
def contributionDutyHolds (hasEmployment : Bool) (_state : RegistrationState) : Prop :=
  hasEmployment = true

/-- **核心定理**：同一用工事实下，无论登记与否，缴费义务都成立。
    这正是第 58 条第 1 款后半「未办理社会保险登记的，由社会保险经办机构核定其应当缴纳的
    社会保险费」的规范意义——登记是程序，缴费是实体，程序未走不产生「不必缴」。 -/
theorem non_registration_does_not_excuse_contribution :
    contributionDutyHolds true .notRegistered ∧
      contributionDutyHolds true .registered :=
  ⟨rfl, rfl⟩

/-- 反向：没有用工就没有缴费义务。故缴费义务的成立条件是「用工」，不是「登记」。 -/
theorem no_employment_no_contribution :
    ¬ contributionDutyHolds false .registered := by
  simp [contributionDutyHolds]

/-- 登记状态不是缴费义务成立的必要条件：存在用工时，未登记仍成立。 -/
theorem registration_is_not_necessary :
    ∃ s : RegistrationState, contributionDutyHolds true s ∧ s = .notRegistered :=
  ⟨.notRegistered, rfl, rfl⟩

/-- 登记状态也不是充分条件：登记了但没有用工，仍无缴费义务。 -/
theorem registration_is_not_sufficient :
    ∃ s : RegistrationState, s = .registered ∧ ¬ contributionDutyHolds false s :=
  ⟨.registered, rfl, no_employment_no_contribution⟩

/-! ## 四、兜底核定：改变数额的确定方式，不改变义务本身 -/

/-- 应缴数额的确定方式。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive AmountDetermination where
  /-- 已登记：按用人单位申报确定。 -/
  | byDeclaration
  /-- 未登记：由社会保险经办机构核定。 -/
  | byAssessment
  deriving DecidableEq, Repr

/-- 各登记状态对应的确定方式，照录第 58 条第 1 款。 -/
@[legal_model]
def amountDetermination : RegistrationState → AmountDetermination
  | .registered => .byDeclaration
  | .notRegistered => .byAssessment

/-- 核定机制只在未登记时启动。 -/
theorem assessment_only_when_unregistered :
    amountDetermination .notRegistered = .byAssessment ∧
      amountDetermination .registered = .byDeclaration := by
  decide

/-- **两种状态都产生应缴数额**：已登记按申报、未登记按核定，都不产生「不必缴」的结论。
    这是把「程序状态」与「实体义务」分开的形式表述。 -/
theorem both_states_yield_an_amount (s : RegistrationState) :
    amountDetermination s = .byDeclaration ∨ amountDetermination s = .byAssessment := by
  cases s <;> simp [amountDetermination]

/-- 两种确定方式互不相同，故「未登记」不是「已登记」的空操作，它确有规范后果——只是后果
    落在数额如何确定上，不落在义务是否成立上。 -/
theorem determination_differs :
    amountDetermination .registered ≠ amountDetermination .notRegistered := by
  decide

/-- 数额确定与义务成立是两件事：把两者放在一起，四组组合中义务恒成立、只有确定方式变化。 -/
theorem duty_and_determination_are_independent :
    (contributionDutyHolds true .registered ∧
        amountDetermination .registered = .byDeclaration) ∧
      (contributionDutyHolds true .notRegistered ∧
        amountDetermination .notRegistered = .byAssessment) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ## 五、强制与自愿：两类主体的射程不同 -/

/-- 第 58 条涉及的参保主体类别。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ParticipantClass where
  /-- 用人单位的职工（第 58 条第 1 款，强制）。 -/
  | employee
  /-- 无雇工的个体工商户（第 58 条第 2 款，自愿）。 -/
  | selfEmployedWithoutEmployees
  /-- 未在用人单位参加社会保险的非全日制从业人员（第 58 条第 2 款，自愿）。 -/
  | partTimeNotCovered
  /-- 其他灵活就业人员（第 58 条第 2 款，自愿）。 -/
  | otherFlexible
  deriving DecidableEq, Repr

/-- 各类主体的参保是否强制。 -/
@[legal_model]
def participationIsMandatory : ParticipantClass → Bool
  | .employee => true
  | .selfEmployedWithoutEmployees => false
  | .partTimeNotCovered => false
  | .otherFlexible => false

/-- **强制只及于职工**，其余三类为自愿。 -/
theorem mandatory_only_for_employees :
    participationIsMandatory .employee = true ∧
      participationIsMandatory .selfEmployedWithoutEmployees = false ∧
      participationIsMandatory .partTimeNotCovered = false ∧
      participationIsMandatory .otherFlexible = false := by
  decide

/-- 第 72 条的「必须」与第 58 条第 2 款的「自愿」不构成冲突：前者主体是用人单位与劳动者，
    后者主体是无雇工个体户、非全日制从业人员与其他灵活就业人员。强制类的成员恰为职工。 -/
theorem mandatory_class_is_singleton :
    ∀ c : ParticipantClass, participationIsMandatory c = true → c = .employee := by
  intro c h
  cases c <;> simp [participationIsMandatory] at h ⊢

/-- 自愿类恰有三类，互不相同。 -/
theorem voluntary_classes_count :
    ([ParticipantClass.employee, .selfEmployedWithoutEmployees, .partTimeNotCovered,
        .otherFlexible].filter (fun c => !participationIsMandatory c)).length = 3 := by
  decide

/-! ## 六、两条登记义务的独立性：条文未规定先后依赖

第 57 条与第 58 条第 1 款各自设定登记义务，**条文没有规定单位登记是职工登记的前提条件**。
实务上单位通常先取得登记证件再为职工办理，但那是操作顺序，不是规范依赖；本模块不推定
条文未写的依赖关系。 -/

/-- 条文是否写明了「单位登记先于职工登记」这一依赖。第 57、58 条均无此表述。 -/
@[legal_model]
def articlesStipulatePrecedence : Bool := false

/-- 两条登记义务各自由独立条文设定，条文未写先后依赖。 -/
theorem no_stipulated_precedence : articlesStipulatePrecedence = false := rfl

/-- 两条义务的成立条件各自独立：单位登记的触发是「成立」，职工登记的触发是「用工」，
    两者是不同的法律事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive RegistrationTrigger where
  /-- 单位成立的日期（第 57 条第 1 款）。 -/
  | establishmentDay
  /-- 用工之日（第 58 条第 1 款）。 -/
  | firstWorkDay
  deriving DecidableEq, Repr

/-- 各层登记义务的触发事实。 -/
@[legal_model]
def triggerOf : DutyLayer → Option RegistrationTrigger
  | .entityRegistration => some .establishmentDay
  | .employeeRegistration => some .firstWorkDay
  | .contribution => none

/-- 两项登记的触发事实不同。 -/
theorem registration_triggers_differ :
    triggerOf .entityRegistration ≠ triggerOf .employeeRegistration := by
  decide

/-- 触发事实不同，故不能把两个三十日窗口合并计算：它们的起点是不同的事件。 -/
theorem windows_cannot_be_merged :
    triggerOf .entityRegistration = some .establishmentDay ∧
      triggerOf .employeeRegistration = some .firstWorkDay ∧
      RegistrationTrigger.establishmentDay ≠ RegistrationTrigger.firstWorkDay := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-! ## 七、三层义务的整体结构 -/

/-- 三层义务的完整刻画：实体层一项、程序层两项，各自触发事实与期限独立。 -/
theorem three_layer_structure :
    dutyNatureOf .contribution = .substantive ∧
      dutyNatureOf .entityRegistration = .procedural ∧
      dutyNatureOf .employeeRegistration = .procedural ∧
      triggerOf .entityRegistration = some .establishmentDay ∧
      triggerOf .employeeRegistration = some .firstWorkDay ∧
      articlesStipulatePrecedence = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨72, 0⟩, "1"⟩
  quotation := "社会保险基金按照保险类型确定资金来源，逐步实行社会统筹。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (amountDetermination, articlesStipulatePrecedence, contributionDutyHolds, dutyNatureOf, dutySource, employeeRegistrationDeadline, entityRegistrationDeadline, participationIsMandatory, registrationWindowDays, triggerOf)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对第 72 条与《社会保险法》第 57、58 条的登记口径衔接"
      scopeNote := "第 72 条不规定登记程序，登记义务由后法第 57、58 条设定"
      assumptions := ["登记时限按日计，自成立或用工之日起算"]
      externalFacts := ["登记主体、登记时限、登记事项与成立之日"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawSocialInsuranceRegistration
