import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.TradeUnionLaw
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《工会法》与《劳动法》的联动核验

《劳动法》（1994-07-05 通过，2018-12-29 修正）全文 107 条，其中提及工会的共 8 条：
第七条、第二十七条、第三十条、第三十三条、第四十一条、第八十条、第八十一条、第八十八条。
本模块把这 8 条与《工会法》（2021 修正）的对应条款逐条比对，只记录可由原文直接核实的
差异，不预设解释结论。

比对结果分四类：

1. **主体范围**：劳动法第七条的主体是"劳动者"，工会法第三条加了"以工资收入为主要生活
   来源"限定，故工会法的适格主体是劳动法主体的真子集（`union_scope_within_labor`、
   `union_scope_is_strict`）。
2. **意见权覆盖**：劳动法第三十条对"解除劳动合同"给工会意见权，工会法第二十二条第一款
   对"处分职工"给意见权、第二款对"单方解除"另设通知与答复义务。工会法第二十二条的两款
   合起来覆盖全部情形，即使"解除是否属于处分"这一解释选择取任一侧都不留缺口
   （`union_articles_cover_all`）。
3. **答复义务强度**：工会法第二十二条第二款要求用人单位"研究工会的意见，并将处理结果
   书面通知工会"，劳动法第三十条只写"有权要求重新处理"，未设答复义务
   （`reply_duty_only_in_union_law`）。
4. **程序义务归属**：裁员说明与听取意见（劳动法第二十七条）、延长工作时间协商
   （劳动法第四十一条）都是事前程序，工会法未设对应条款；工会法第二十三条给的是针对
   已发生侵权的交涉权，属事后救济（`procedures_are_labor_only`、
   `union_remedy_is_after_the_fact`）。

另有两处工会法未覆盖、需回落到劳动法：未建立工会时集体合同的签订主体
（劳动法第三十三条第二款）、劳动争议调解委员会的组成与主任（劳动法第八十条，
工会法第二十九条第一款只写"参加"）。
-/

namespace CnLaw.Semantics.UnionLaborLawCross

/-! ## 一、适格主体：工会法第三条是劳动法第七条的限缩 -/

/-- 劳动法第七条与工会法第三条各自的适格判断所依据的两项事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Subject where
  /-- 是否为使劳动法第七条意义上的劳动者。 -/
  isWorker : Bool
  /-- 是否以工资收入为主要生活来源（工会法第三条的限定）。 -/
  mainIncomeIsWage : Bool
  deriving DecidableEq, Repr

/-- 劳动法第七条的适格主体。 -/
@[legal_model]
def laborScope (s : Subject) : Prop := s.isWorker = true

/-- 工会法第三条的适格主体：既须是劳动者，又须以工资收入为主要生活来源。 -/
@[legal_model]
def unionScope (s : Subject) : Prop := s.isWorker = true ∧ s.mainIncomeIsWage = true

/-- 工会法的适格主体必是劳动法的适格主体。 -/
theorem union_scope_within_labor (s : Subject) : unionScope s → laborScope s :=
  fun h => h.1

/-- 反向不成立：存在使劳动法第七条适格、却不符合工会法第三条限定的主体。 -/
theorem union_scope_is_strict :
    ∃ s : Subject, laborScope s ∧ ¬ unionScope s :=
  ⟨⟨true, false⟩, rfl, by simp [unionScope]⟩

/-! ## 二、意见权覆盖：工会法第二十二条两款合起来不留缺口 -/

/-- 用人单位对职工采取的处置类型。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Measure where
  /-- 不解除劳动合同的处分（如记过、警告）。 -/
  | reprimand
  /-- 单方解除劳动合同。 -/
  | termination
  deriving DecidableEq, Repr

/-- 解释选择：单方解除是否算工会法第二十二条第一款所称的"处分"。
    原文未明确，故作为参数而非硬编码。 -/
@[legal_model]
def terminationIsSanction : Bool := false

/-- 劳动法第三十条的工会意见权：只覆盖解除劳动合同。 -/
@[legal_model]
def laborAdviceRight : Measure → Bool
  | .reprimand => false
  | .termination => true

/-- 工会法第二十二条第一款的意见权：覆盖处分（是否包含解除取决于解释选择）。 -/
@[legal_model]
def unionAdviceRight (sanctionIncludesTermination : Bool) : Measure → Bool
  | .reprimand => true
  | .termination => sanctionIncludesTermination

/-- 工会法第二十二条第二款对单方解除另设的通知与要求重新研究处理权：独立于上述解释。 -/
@[legal_model]
def unionNoticeRight : Measure → Bool
  | .reprimand => false
  | .termination => true

/-- 无论"解除是否属于处分"取哪一侧，工会法第二十二条的两款合起来都覆盖全部处置类型。 -/
theorem union_articles_cover_all (b : Bool) (m : Measure) :
    unionAdviceRight b m = true ∨ unionNoticeRight m = true := by
  cases m <;> simp [unionAdviceRight, unionNoticeRight]

/-- 劳动法第三十条的意见权被工会法第二十二条覆盖，不会出现劳动法有、工会法无的情形。 -/
theorem union_covers_labor (b : Bool) (m : Measure) :
    laborAdviceRight m = true → unionAdviceRight b m = true ∨ unionNoticeRight m = true := by
  cases m <;> simp [laborAdviceRight, unionAdviceRight, unionNoticeRight]

/-- 工会法在"不解除合同的处分"上严格宽于劳动法第三十条。 -/
theorem union_strictly_wider :
    laborAdviceRight .reprimand = false ∧
      unionAdviceRight terminationIsSanction .reprimand = true := by
  simp [laborAdviceRight, unionAdviceRight]

/-- 只保留第一款（意见权）、且把解除排除在"处分"之外时，单方解除就没有意见权依据。 -/
theorem advice_clause_alone_leaves_termination_open :
    unionAdviceRight false .termination = false := rfl

/-- 只保留第二款（通知义务）时，不解除合同的处分没有依据。 -/
theorem notice_clause_alone_leaves_reprimand_open :
    unionNoticeRight .reprimand = false := rfl

/-- 用人单位是否须在解除之前主动把理由通知工会。 -/
@[legal_model]
def laborPriorNotice : Bool := false

@[legal_model]
def unionPriorNotice : Bool := true

/-- 事前通知义务只见于工会法第二十二条第二款；劳动法第三十条只给事后意见权。 -/
theorem prior_notice_is_union_only :
    unionPriorNotice = true ∧ laborPriorNotice = false := ⟨rfl, rfl⟩

/-! ## 三、答复义务：只在工会法一方 -/

/-- 用人单位被要求重新研究后，是否负有"研究并书面通知"的答复义务。 -/
@[legal_model]
def laborReplyDuty : Measure → Bool
  | .reprimand => false
  | .termination => false

@[legal_model]
def unionReplyDuty : Measure → Bool
  | .reprimand => false
  | .termination => true

/-- 单方解除时，答复义务只见于工会法第二十二条第二款，劳动法第三十条未设该义务。 -/
theorem reply_duty_only_in_union_law :
    unionReplyDuty .termination = true ∧ laborReplyDuty .termination = false := by
  simp [unionReplyDuty, laborReplyDuty]

/-! ## 四、程序义务：事前协商在劳动法，事后交涉在工会法 -/

/-- 义务发生时点相对于侵权行为的先后。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Timing where
  /-- 行为实施之前（事前程序）。 -/
  | beforeAct
  /-- 行为实施之后（事后救济）。 -/
  | afterAct
  deriving DecidableEq, Repr

/-- 需工会参与的典型事项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Matter where
  /-- 裁减人员（劳动法第二十七条）。 -/
  | layoff
  /-- 延长工作时间（劳动法第四十一条）。 -/
  | overtime
  deriving DecidableEq, Repr

/-- 劳动法为这两类事项规定的都是事前程序。 -/
@[legal_model]
def laborProcedureTiming : Matter → Timing
  | .layoff => .beforeAct
  | .overtime => .beforeAct

/-- 工会法第二十三条的介入时点：条文前提是"违反劳动法律法规规定，有下列侵犯职工劳动
    权益情形"，即以侵权已发生为条件，属事后交涉。 -/
@[legal_model]
def unionRemedyTiming : Timing := .afterAct

/-- 裁员与延长工时的程序义务只见于劳动法，且都是事前程序。 -/
theorem procedures_are_labor_only (m : Matter) :
    laborProcedureTiming m = .beforeAct ∧ unionRemedyTiming = .afterAct := by
  cases m <;> simp [laborProcedureTiming, unionRemedyTiming]

/-- 工会法第二十三条的介入以侵权行为已经发生为前提，与劳动法的事前程序不重叠。 -/
theorem union_remedy_is_after_the_fact : unionRemedyTiming = .afterAct := rfl

/-! ## 五、需回落到劳动法的两处工会法空白 -/

/-- 集体合同签订主体所依据的事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure BargainFacts where
  /-- 用人单位是否已建立工会。 -/
  unionEstablished : Bool
  deriving DecidableEq, Repr

/-- 劳动法第三十三条第二款：集体合同由工会代表职工签订；未建会时由职工推举的代表签订。
    两种情形都有签订主体。 -/
@[legal_model]
def laborHasBargainParty (_ : BargainFacts) : Bool := true

/-- 工会法第二十一条第二款只规定"工会代表职工"签订，未设未建会时的兜底主体。 -/
@[legal_model]
def unionHasBargainParty (f : BargainFacts) : Bool := f.unionEstablished

/-- 未建立工会时，工会法没有签订主体条款，须回落适用劳动法第三十三条第二款。 -/
theorem no_union_falls_back_to_labor (f : BargainFacts) (h : f.unionEstablished = false) :
    unionHasBargainParty f = false ∧ laborHasBargainParty f = true := by
  simp [unionHasBargainParty, laborHasBargainParty, h]

/-- 劳动争议调解委员会的组成由劳动法第八十条规定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure MediationCommittee where
  /-- 是否含职工代表。 -/
  workerRep : Bool
  /-- 是否含用人单位代表。 -/
  employerRep : Bool
  /-- 是否含工会代表。 -/
  unionRep : Bool
  /-- 主任是否由工会代表担任。 -/
  chairIsUnionRep : Bool
  deriving DecidableEq, Repr

/-- 劳动法第八十条的法定组成：三方代表齐备且主任由工会代表担任。 -/
@[legal_model]
def laborCommitteeLawful (c : MediationCommittee) : Prop :=
  c.workerRep = true ∧ c.employerRep = true ∧ c.unionRep = true ∧ c.chairIsUnionRep = true

/-- 工会法第二十九条第一款只规定工会"参加"调解工作，不规定组成与主任。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def unionCommitteeClauseCovers : Bool := false

/-- 只满足工会法第二十九条第一款而缺少劳动法第八十条三方组成的调解委员会，不合劳动法。 -/
theorem union_clause_alone_insufficient :
    ∃ c : MediationCommittee, c.unionRep = true ∧ ¬ laborCommitteeLawful c :=
  ⟨⟨false, false, true, false⟩, rfl, by simp [laborCommitteeLawful]⟩

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_006", "2021-12-24", 22, "1"⟩
  quotation := "企业、事业单位、社会组织处分职工，工会认为不适当的，有权提出意见。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (laborAdviceRight, laborCommitteeLawful, laborHasBargainParty, laborPriorNotice, laborProcedureTiming, laborReplyDuty, laborScope, terminationIsSanction, unionAdviceRight, unionHasBargainParty, unionNoticeRight, unionPriorNotice, unionRemedyTiming, unionReplyDuty, unionScope)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按《工会法》第 3、22、23、29 条与《劳动法》相关条文核对跨法衔接"
      scopeNote := "第 23 条列举企业、事业单位、社会组织为交涉对象；本模块只纠正条文定位，不据此认定立法缺陷"
      assumptions := ["两法的同一制度按各自射程比较，不合并为一个集合"]
      externalFacts := ["用人单位类型、处分或解除事实与工会介入环节"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.UnionLaborLawCross
