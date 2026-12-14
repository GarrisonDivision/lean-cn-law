import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.TextPosition
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.LaborLawContractTermination — 《劳动法》第三章后半（第 28 至 35 条）

依据 `corpus/labor_law.md` 第 87 行起的第三章正文逐条建模（《中华人民共和国劳动法》
1994-07-05 通过，2018-12-29 修正）：

| 条 | 语料行 | 规范内容 | 本模块的处理 |
| --- | --- | --- | --- |
| 28 | 159 | 依第 24、26、27 条解除的，应依国家有关规定给予经济补偿 | 建「解除类型 → 补偿义务」映射，只判应否给，不算金额 |
| 29 | 161 | 四类保护情形下用人单位不得依第 26、27 条解除 | 建「解除事由 × 保护状态」的许可判定 |
| 30 | 171 | 工会的意见权、要求重新处理权、支持帮助义务 | 只建劳动法侧；跨法对比见下 |
| 31 | 173 | 劳动者解除应提前三十日以书面形式通知 | 建通知形式与期限的合规判定 |
| 32 | 175 | 三类情形下劳动者可随时通知解除 | 建三项封闭列举与两路解除的穷尽互斥 |
| 33 | 183 | 集体合同的协商事项、草案通过、签订主体 | 「等」字开放式列举不可被有限清单封闭 |
| 34 | 187 | 报送后十五日内无异议即生效 | 可计算的期间判定与两种起算法的后果对照 |
| 35 | 189 | 集体合同约束力；个人合同标准不得低于集体合同 | 建逐项偏序（自反、传递、反对称、非全序） |

## 与《劳动合同法》既有模型的分工

本模块不重复既有工作，只在劳动法侧建模，遇到已被覆盖的条文时改为写差异定理：

- `CnLaw/Semantics/Social/LaborContract/Basic.lean`：已完整建模《劳动合同法》第 47 条
  经济补偿金（含双封顶非单调悬崖）、第 87 条违法解除赔偿金、代通知金基数。**本模块不
  重算任何金额**，第 28 条只判「补偿义务是否发生」，金额计算直接对应该文件的
  `severanceFen`。
- `CnLaw/Semantics/Social/LaborContract/ProbationOverrun.lean`：已建模《劳动合同法》
  第 19、83 条试用期超期的赔偿。本模块只处理《劳动法》第 32 条第（一）项的通知期效果。
- `CnLaw/Semantics/Social/LaborContract/EconomicLayoff.lean`：已建模《劳动合同法》第 41
  条裁员的实体与程序要件。本模块第 28 条只把第 27 条裁员列为补偿事由之一。
- `CnLaw/Semantics/Social/LaborContract/UnionNoticeCure.lean`：已建模《劳动合同法》第
  39、40、43 条与《工会法》第 22 条第 2 款的事前通知义务及其赔偿后果。本模块第 30 条
  不涉及通知义务。
- `CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean`：已完成《劳动法》第 30 条
  与《工会法》第 22 条的逐条对比（意见权覆盖、答复义务强度、程序义务归属）。**本模块
  不重复任何跨法结论**，第 30 条只建劳动法侧的三档权能结构。
- `CnLaw/Semantics/Social/LaborContract/CollectiveContractVote.lean`：已核验《集体合同
  规定》第 36 条第 2 款的表决人数。本模块第 33 条只建通过主体的选择结构，不核人数。

## 建模边界

**条文校正**：语料第 29 条为「用人单位不得依据第二十六条、第二十七条解除」的四项保护
情形，第 31 条才是「提前三十日以书面形式通知」。本模块按语料原文建模。

**属外部核定（本模块只接受布尔事实，不推断）**：
1. 第 28 条「依照国家有关规定」中的补偿标准与年限折算（《劳动合同法》第 47 条及其实
   施条例已细化，见 `Basic.lean`）；
2. 第 29 条第（一）项「被确认丧失或者部分丧失劳动能力」、第（二）项「规定的医疗期」；
3. 第 30 条「认为不适当」与「违反法律、法规或者劳动合同」的实体判断；
4. 第 32 条第（二）项「暴力、威胁或者非法限制人身自由」、第（三）项「未按照劳动合同约
   定支付劳动报酬或者提供劳动条件」的认定；
5. 第 34 条「提出异议」这一事实本身及其日期。

**属裁量或解释选择（模型并列或显式参数化，不单方决定）**：
1. 第 34 条「自收到之日起十五日内」的起算是否包含收到当日（见 `CountingConvention`）；
2. 第 33 条「等事项」的开放范围（见 `CollectiveSubject.other`）；
3. 第 30 条「工会认为不适当」的判断余地。

**属立法留白（`constructiveLeave`，本模块不填补也不当作缺陷）**：
1. 第 30 条对工会意见未被采纳时的法律后果未作规定；
2. 第 33 条对不经草案通过或由不适格主体签订的集体合同的效力未作规定；
3. 第 34 条对十五日内提出异议后的处理程序未作规定；
4. 第 35 条对个人合同标准低于集体合同时该条款的效力（无效抑或按集体标准补足）未作规定。

**不建模的时间细节**：第 34 条的十五日是否因法定休假日顺延，条文未写，属期间计算的一
般规则（《民法典》总则编），本模块按日历日直接计数，不顺延。
-/

namespace CnLaw.Semantics.LaborLawContractTermination

/-! ## 一、语料定位锚点

把骨架条款绑定到 `corpus/labor_law.md` 的摘要，确保本模块建模的条文就是语料里那一条。 -/

/-- 把某条某结构路径绑定到语料摘要，得到可核验的文本位置。 -/
@[legal_model]
def sourceOf (s : Sec) (path : StructuralPath) : Option TextPosition :=
  TextPosition.ofPath? CnLaw.Generated.corpusDigest? s path

/-- 第 28 至 35 条的主款（第一款）位置在现行语料中全部可解析。
    对应法条：第三章「劳动合同和集体合同」自第二十八条至第三十五条的八个条文。 -/
theorem clause_sources_resolve :
    (sourceOf Generated.LaborLaw.sec_28 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_29 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_30 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_31 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_32 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_33 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_34 [1]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_35 [1]).isSome = true := by
  decide

/-- 第 29 条按四项编号、第 32 条按三项编号，且两处最深分项均可解析。
    对应法条：第 29 条「（一）…（四）法律、行政法规规定的其他情形」与
    第 32 条「（一）…（三）用人单位未按照劳动合同约定支付劳动报酬或者提供劳动条件」。
    结构差异是后文「第 29 条开放、第 32 条封闭」两项定理的事实基础。 -/
theorem item_paths_resolve :
    Generated.LaborLaw.sec_29.childPaths.length = 4 ∧
    Generated.LaborLaw.sec_32.childPaths.length = 3 ∧
    (sourceOf Generated.LaborLaw.sec_29 [1, 4]).isSome = true ∧
    (sourceOf Generated.LaborLaw.sec_32 [1, 3]).isSome = true := by
  decide

/-! ## 二、第 28 条：经济补偿义务与解除类型的对应

条文：「用人单位依据本法第二十四条、第二十六条、第二十七条的规定解除劳动合同的，应当
依照国家有关规定给予经济补偿。」

本条只把三类解除列入补偿事由，因此「用人单位解除」与「应当补偿」并不等延。金额与年限
折算见 `CnLaw/Semantics/Social/LaborContract/Basic.lean` 的 `severanceFen`。 -/

/-- 劳动合同解除或终止的事实类型，按《劳动法》条文编号划分。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Ground where
  /-- 第 23 条：合同期满或者约定的终止条件出现。 -/
  | expiryArt23
  /-- 第 24 条：经当事人协商一致解除。 -/
  | mutualAgreementArt24
  /-- 第 25 条：劳动者有四项过错情形，用人单位解除。 -/
  | faultArt25
  /-- 第 26 条：用人单位提前三十日书面通知后解除。 -/
  | noticeArt26
  /-- 第 27 条：经济性裁员。 -/
  | layoffArt27
  /-- 第 31 条：劳动者提前三十日书面通知解除。 -/
  | resignArt31
  /-- 第 32 条：劳动者随时通知解除。 -/
  | summaryResignArt32
  deriving DecidableEq, Repr

/-- 提出协商解除的一方。第 24 条本身不区分提议方，此类型用于与《劳动合同法》对照。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Proposer where
  | employer
  | worker
  deriving DecidableEq, Repr

/-- 第 28 条的补偿义务判定：仅第 24、26、27 条三类解除为 `true`。 -/
@[legal_model]
def severanceOwed : Ground → Bool
  | .mutualAgreementArt24 => true
  | .noticeArt26 => true
  | .layoffArt27 => true
  | _ => false

/-- 用人单位单方解除（不以劳动者同意为要件）的三类事实。 -/
@[legal_model]
def employerUnilateral : Ground → Bool
  | .faultArt25 => true
  | .noticeArt26 => true
  | .layoffArt27 => true
  | _ => false

/-- 第 28 条的补偿事由就是且仅是第 24、26、27 条三类。
    对应法条：「依据本法第二十四条、第二十六条、第二十七条的规定解除劳动合同的」。 -/
theorem art28_owed_iff (g : Ground) :
    severanceOwed g = true ↔
      (g = .mutualAgreementArt24 ∨ g = .noticeArt26 ∨ g = .layoffArt27) := by
  cases g <;> simp [severanceOwed]

/-- 第 25 条过错解除、第 31 条劳动者辞职、第 32 条随时解除、第 23 条期满终止，四者都
    不在第 28 条的补偿事由内。对应法条：第 28 条只列第 24、26、27 条三个条号。 -/
theorem art28_excluded_grounds :
    severanceOwed .faultArt25 = false ∧
    severanceOwed .resignArt31 = false ∧
    severanceOwed .summaryResignArt32 = false ∧
    severanceOwed .expiryArt23 = false := by
  decide

/-- 第 28 条不含第 25 条过失性解除：劳动者有过失时用人单位单方解除，不给经济补偿。
    这不是立法漏洞，是立法本意——《劳动合同法》第 39 条同样把过失性解除列为无补偿情形，
    该法第 46 条列举补偿事由时亦不含第 39 条，两法一致。故「用人单位单方解除」与
    「应当补偿」本来就不周延，第 28 条按事由而非按解除主体划定补偿范围。 -/
theorem art28_fault_dismissal_excluded :
    ∃ g : Ground, employerUnilateral g = true ∧ severanceOwed g = false :=
  ⟨.faultArt25, rfl, rfl⟩

/-- 仅用于差异对照的一个维度：第 28 条文本对第 24 条协商解除不区分提议方。 -/
@[legal_model]
def laborLawAgreementOwed (_p : Proposer) : Bool := true

/-- 仅用于差异对照的一个维度：《劳动合同法》第 46 条第 2 项只把「用人单位提出」的协商
    解除列入补偿事由。此处不构成第 46 条的完整模型。 -/
@[legal_model]
def lclAgreementOwed : Proposer → Bool
  | .employer => true
  | .worker => false

/-- 差异定理（协商解除的提议方）：劳动者提出协商解除时，《劳动法》第 28 条文本
    （不区分提议方）与《劳动合同法》第 46 条第 2 项的结论相反。
    对应法条：第 28 条「经劳动合同当事人协商一致，劳动合同可以解除」（第 24 条）
    与第 28 条本身的补偿事由表述；劳动合同法侧见上述 `lclAgreementOwed` 注释。 -/
theorem art28_vs_lcl_agreement_divergence :
    ∃ p : Proposer, laborLawAgreementOwed p ≠ lclAgreementOwed p :=
  ⟨.worker, by decide⟩

/-- 差异定理（劳动者被迫解除）：第 32 条三类随时解除未被第 28 条列入补偿事由，故在
    《劳动法》本条文本内不产生补偿义务；《劳动合同法》第 38 条与第 46 条第 1 项已另外
    规定该类解除的补偿，金额口径见 `Basic.lean`。
    对应法条：第 32 条三项与第 28 条的三个条号列举。 -/
theorem art28_vs_lcl_summary_resignation :
    severanceOwed .summaryResignArt32 = false ∧
    ¬ severanceOwed .summaryResignArt32 = true := by
  decide

/-! ## 三、第 29 条：四类保护情形下不得依第 26、27 条解除

条文：「劳动者有下列情形之一的，用人单位不得依据本法第二十六条、第二十七条的规定解除
劳动合同：（一）患职业病或者因工负伤并被确认丧失或者部分丧失劳动能力的；（二）患病或
者负伤，在规定的医疗期内的；（三）女职工在孕期、产期、哺乳期内的；（四）法律、行政法规
规定的其他情形。」

本条只封堵第 26、27 两条解除权，不封堵第 25 条过错解除，这一点是本节的中心。 -/

/-- 第 29 条的四类保护情形。第四项是开放的兜底项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ProtectedStatus where
  /-- 第（一）项：患职业病或者因工负伤并被确认丧失或者部分丧失劳动能力。 -/
  | occupationalInjury
  /-- 第（二）项：患病或者负伤，在规定的医疗期内。 -/
  | medicalPeriod
  /-- 第（三）项：女职工在孕期、产期、哺乳期内。 -/
  | femaleThreePeriods
  /-- 第（四）项：法律、行政法规规定的其他情形。 -/
  | otherStatutory
  deriving DecidableEq, Repr

/-- 用人单位一侧的解除事由，只取第 29 条点名的第 26、27 条与被排除在外的第 25 条。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DismissalBasis where
  | faultArt25
  | noticeArt26
  | layoffArt27
  deriving DecidableEq, Repr

/-- 解除是否被允许：保护情形存在时，第 26、27 条两条解除权均被封堵，第 25 条不受影响。 -/
@[legal_model]
def dismissalPermitted (b : DismissalBasis) (protection : Option ProtectedStatus) : Bool :=
  match b, protection with
  | .faultArt25, _ => true
  | .noticeArt26, none => true
  | .noticeArt26, some _ => false
  | .layoffArt27, none => true
  | .layoffArt27, some _ => false

/-- 任一保护情形都同时封堵第 26 条与第 27 条两条解除权。
    对应法条：「用人单位不得依据本法第二十六条、第二十七条的规定解除劳动合同」。 -/
theorem art29_bars_both_notice_and_layoff (s : ProtectedStatus) :
    dismissalPermitted .noticeArt26 (some s) = false ∧
    dismissalPermitted .layoffArt27 (some s) = false := by
  cases s <;> decide

/-- 保护情形不封堵第 25 条过错解除。
    对应法条：第 29 条只点名第二十六条、第二十七条，未列第二十五条。 -/
theorem art29_does_not_bar_fault_dismissal (s : ProtectedStatus) :
    dismissalPermitted .faultArt25 (some s) = true := by
  cases s <;> decide

/-- 无保护情形时第 26、27 条两条解除权均不被封堵（边界）。
    对应法条：第 29 条以「有下列情形之一」为封堵前提。 -/
theorem art29_no_bar_without_protection :
    dismissalPermitted .noticeArt26 none = true ∧
    dismissalPermitted .layoffArt27 none = true := by
  decide

/-- 若把第 29 条读成「前三项封闭列举」，就会漏掉第（四）项的兜底情形。
    对应法条：「（四）法律、行政法规规定的其他情形」。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art29_closed_three_item_reading_drops_one :
    ∃ s : ProtectedStatus, (match s with
      | .otherStatutory => false
      | _ => true) = false :=
  ⟨.otherStatutory, rfl⟩

/-! ## 四、第 30 条：工会的意见权、要求重新处理权与支持帮助义务

条文：「用人单位解除劳动合同，工会认为不适当的，有权提出意见。如果用人单位违反法律、
法规或者劳动合同，工会有权要求重新处理；劳动者申请仲裁或者提起诉讼的，工会应当依法
给予支持和帮助。」

本条是劳动法侧的三档权能：意见权（不以违法为前提）、要求重新处理权（以违法或违约为前
提）、支持帮助义务（以劳动者启动程序为前提）。与《工会法》第 22 条的逐条对比已由
`CnLaw/Semantics/Social/TradeUnions/UnionLaborLawCross.lean` 完成，本节不重复。 -/

/-- 第 30 条所依据的三项事实，均属外部核定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure UnionFacts where
  /-- 工会认为解除不适当（第 30 条第一句）。 -/
  inappropriate : Bool
  /-- 用人单位违反法律、法规（第 30 条第二句）。 -/
  lawViolation : Bool
  /-- 用人单位违反劳动合同（第 30 条第二句）。 -/
  contractBreach : Bool
  /-- 劳动者已申请仲裁或者提起诉讼（第 30 条第三句）。 -/
  workerFiled : Bool

/-- 第 30 条第二句「违反法律、法规或者劳动合同」是择一要件。 -/
@[legal_model]
abbrev mayDemandRehandle (f : UnionFacts) : Prop :=
  f.lawViolation = true ∨ f.contractBreach = true

/-- 第 30 条第三句的「应当依法给予支持和帮助」是义务，触发条件是劳动者启动程序。 -/
@[legal_model]
abbrev owedSupport (f : UnionFacts) : Prop :=
  f.workerFiled = true

/-- 意见权不以违法或违约为前提：存在工会认为不适当、但既未违法也未违约的情形。
    对应法条：「工会认为不适当的，有权提出意见」——本句独立于第二句的违法要件。 -/
theorem art30_opinion_without_violation :
    ∃ f : UnionFacts, f.inappropriate = true ∧ ¬ mayDemandRehandle f :=
  ⟨⟨true, false, false, false⟩, rfl, by decide⟩

/-- 违法与违约都不存在时，工会没有要求重新处理的权利（必要条件）。
    对应法条：「如果用人单位违反法律、法规或者劳动合同，工会有权要求重新处理」。 -/
theorem art30_demand_absent_without_breach (f : UnionFacts)
    (h₁ : f.lawViolation = false) (h₂ : f.contractBreach = false) :
    ¬ mayDemandRehandle f := by
  simp [mayDemandRehandle, h₁, h₂]

/-- 「违反法律、法规或者劳动合同」中的「或者」两侧各自独立触发：仅违法（未违约）与仅
    违约（未违法）都足以产生要求重新处理的权利。
    对应法条：第二句的析取表述。 -/
theorem art30_demand_disjunctive_triggers :
    (∃ f : UnionFacts,
        f.lawViolation = true ∧ f.contractBreach = false ∧ mayDemandRehandle f) ∧
    (∃ f : UnionFacts,
        f.lawViolation = false ∧ f.contractBreach = true ∧ mayDemandRehandle f) :=
  ⟨⟨⟨false, true, false, false⟩, rfl, rfl, by decide⟩,
   ⟨⟨false, false, true, false⟩, rfl, rfl, by decide⟩⟩

/-- 支持帮助义务不以工会已提意见或已认定违法为前提：存在劳动者已启动程序、而违法与违约
    均不成立的情形，工会仍应给予支持和帮助。
    对应法条：第三句以「劳动者申请仲裁或者提起诉讼」为唯一触发条件。 -/
theorem art30_support_independent_of_opinion :
    ∃ f : UnionFacts, owedSupport f ∧ ¬ mayDemandRehandle f :=
  ⟨⟨false, false, false, true⟩, rfl, by decide⟩

/-! ## 五、第 31、32 条：劳动者解除的通知期

第 31 条：「劳动者解除劳动合同，应当提前三十日以书面形式通知用人单位。」

第 32 条：「有下列情形之一的，劳动者可以随时通知用人单位解除劳动合同：（一）在试用期
内的；（二）用人单位以暴力、威胁或者非法限制人身自由的手段强迫劳动的；（三）用人单位
未按照劳动合同约定支付劳动报酬或者提供劳动条件的。」

两条构成一般与例外的关系：第 31 条要求形式与期限，第 32 条免除期限。 -/

/-- 第 32 条的三项情形。条文中没有兜底项，故为封闭列举。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art32Case where
  /-- 第（一）项：在试用期内。 -/
  | probation
  /-- 第（二）项：以暴力、威胁或者非法限制人身自由的手段强迫劳动。 -/
  | forcedLabor
  /-- 第（三）项：未按照劳动合同约定支付劳动报酬或者提供劳动条件。 -/
  | unpaidOrNoConditions
  deriving DecidableEq, Repr

/-- 第 31 条的通知形式与期限。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure ResignationNotice where
  /-- 是否采用书面形式。 -/
  written : Bool
  /-- 提前通知的天数。 -/
  noticeDays : Nat

/-- 第 31 条的合规判定：书面形式与不少于三十日，两个要件同时具备。 -/
@[legal_model]
abbrev art31Compliant (n : ResignationNotice) : Prop :=
  n.written = true ∧ 30 ≤ n.noticeDays

/-- 劳动者解除的两条路径：第 31 条的一般通知，或第 32 条的随时通知。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ResignBasis where
  | noticeArt31
  | immediateArt32 (c : Art32Case)
  deriving DecidableEq, Repr

/-- 各路径所需的提前通知天数：第 31 条三十年日，第 32 条为零。 -/
@[legal_model]
def requiredNoticeDays : ResignBasis → Nat
  | .noticeArt31 => 30
  | .immediateArt32 _ => 0

/-- 三十日是硬边界：二十九日不合规、三十日合规。
    对应法条：「应当提前三十日以书面形式通知用人单位」。 -/
theorem art31_thirty_day_boundary :
    ¬ art31Compliant ⟨true, 29⟩ ∧ art31Compliant ⟨true, 30⟩ := by
  decide

/-- 书面形式是独立要件：即使提前六十日，口头通知仍不合规。
    对应法条：「以书面形式通知」与「提前三十日」是两个并列要件。 -/
theorem art31_written_form_required :
    ¬ art31Compliant ⟨false, 60⟩ := by
  decide

/-- 通知期的合规关于天数是单调的：已合规的通知再延长仍然合规，条文未设上限。
    对应法条：第 31 条只规定下限「提前三十日」。 -/
theorem art31_longer_notice_still_compliant (n d : Nat)
    (h : art31Compliant ⟨true, n⟩) : art31Compliant ⟨true, n + d⟩ := by
  obtain ⟨_, hd⟩ := h
  have hd' : 30 ≤ n := hd
  refine ⟨rfl, ?_⟩
  show 30 ≤ n + d
  omega

/-- 第 32 条免除第 31 条的三十日通知期：三项情形下的通知期严格少于一般路径。
    对应法条：第 32 条「可以随时通知」与第 31 条「提前三十日」的对照。 -/
theorem art32_waives_thirty_day_notice (c : Art32Case) :
    requiredNoticeDays (.immediateArt32 c) < requiredNoticeDays .noticeArt31 := by
  cases c <;> decide

/-! ## 六、第 32 条：三项情形的结构与穷尽性 -/

/-- 第 32 条所依据的四项事实（第（三）项拆成两个子情形），均属外部核定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Art32Facts where
  inProbation : Bool
  forcedLabor : Bool
  unpaidWages : Bool
  noWorkingConditions : Bool

/-- 第 32 条四项子情形的布尔合并。 -/
@[legal_model]
def anyItem (f : Art32Facts) : Bool :=
  f.inProbation || f.forcedLabor || f.unpaidWages || f.noWorkingConditions

/-- 第 32 条的随时解除权（命题形式）。 -/
@[legal_model]
abbrev summaryEntitled (f : Art32Facts) : Prop :=
  f.inProbation = true ∨ f.forcedLabor = true ∨
    f.unpaidWages = true ∨ f.noWorkingConditions = true

/-- 布尔合并与命题形式等价。 -/
theorem anyItem_iff_entitled (f : Art32Facts) :
    anyItem f = true ↔ summaryEntitled f := by
  simp [anyItem, summaryEntitled, Bool.or_eq_true, or_assoc]

/-- 第（三）项的两个子情形各自独立触发：只要未按约定支付劳动报酬，或只要未按约定提供劳
    动条件，任一成立即可随时解除。
    对应法条：「未按照劳动合同约定支付劳动报酬或者提供劳动条件的」。 -/
theorem art32_third_item_subcases_each_suffice :
    summaryEntitled ⟨false, false, true, false⟩ ∧
    summaryEntitled ⟨false, false, false, true⟩ := by
  decide

/-- 四项子情形全部不成立时没有随时解除权（必要条件的否定方向）。
    对应法条：第 32 条以「有下列情形之一」为前提，且无兜底项。 -/
theorem art32_no_entitlement_without_any_item :
    ¬ summaryEntitled ⟨false, false, false, false⟩ := by
  decide

/-- 劳动者解除的两条路径穷尽且互斥：第 32 条情形成立走随时通知，不成立则回落到第 31 条
    的三十日书面通知。对应法条：第 31 条的一般规则与第 32 条的例外规则。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ResignRoute where
  | immediate
  | thirtyDayNotice
  deriving DecidableEq, Repr

/-- 路径选择函数。 -/
@[legal_model]
def resignRoute (f : Art32Facts) : ResignRoute :=
  if anyItem f then .immediate else .thirtyDayNotice

/-- 路径选择的穷尽互斥性。 -/
theorem art32_route_total (f : Art32Facts) :
    (resignRoute f = .immediate ↔ anyItem f = true) ∧
    (resignRoute f = .thirtyDayNotice ↔ anyItem f = false) := by
  unfold resignRoute
  cases anyItem f <;> simp

/-- 差异定理：第 32 条不是劳动者即时解除权的完备清单。《劳动合同法》第 38 条第 1 款第
    三项（未依法缴纳社会保险费）与第四项（规章制度违法损害劳动者权益）在《劳动法》第 32
    条中没有对应项。对应法条：第 32 条三项且无「其他情形」兜底。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ResignGround where
  | art32 (c : Art32Case)
  | socialInsuranceArrears
  | rulesViolation
  deriving DecidableEq, Repr

/-- 第 32 条是否覆盖某一即时解除事由。 -/
@[legal_model]
def art32Covers : ResignGround → Bool
  | .art32 _ => true
  | .socialInsuranceArrears => false
  | .rulesViolation => false

/-- 第 32 条覆盖原文列举的三项情形，不覆盖社保欠缴与规章制度违法两类事由。

    这不是立法漏洞：后法《劳动合同法》第三十八条在前法三项之外扩展了即时解除事由，
    属后法在前法基础上扩张保护，是正常的代际演进，不构成前法的文本缺陷。本定理只界分
    本条的射程，不作违法性评价。 -/
theorem art32_not_complete_list_of_immediate_resignation :
    art32Covers .socialInsuranceArrears = false ∧
    art32Covers .rulesViolation = false ∧
    (∀ c : Art32Case, art32Covers (.art32 c) = true) := by
  refine ⟨rfl, rfl, ?_⟩
  intro c
  cases c <;> rfl

/-- 试用期内随时解除的规范效果只限于免除通知期，不产生第 28 条的经济补偿义务。
    对应法条：第 32 条第（一）项与第 28 条的三个条号列举（不含第 32 条）。 -/
theorem art32_probation_relief_is_notice_only (c : Art32Case) :
    requiredNoticeDays (.immediateArt32 c) = 0 ∧
    severanceOwed .summaryResignArt32 = false := by
  refine ⟨?_, rfl⟩
  cases c <;> rfl

/-! ## 七、第 33 条：集体合同的协商事项、草案通过与签订主体

条文：「企业职工一方与企业可以就劳动报酬、工作时间、休息休假、劳动安全卫生、保险福利
等事项，签订集体合同。集体合同草案应当提交职工代表大会或者全体职工讨论通过。

集体合同由工会代表职工与企业签订；没有建立工会的企业，由职工推举的代表与企业签订。」

协商事项带「等」字，是开放式列举：任何有限清单都不能封闭其范围，这是本节的核心定理。 -/

/-- 第 33 条第一款的事项类型。五项为明列事项，`other` 表示「等」字覆盖的其他事项。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CollectiveSubject where
  /-- 劳动报酬。 -/
  | remuneration
  /-- 工作时间。 -/
  | workingHours
  /-- 休息休假。 -/
  | restAndLeave
  /-- 劳动安全卫生。 -/
  | occupationalSafety
  /-- 保险福利。 -/
  | insuranceAndWelfare
  /-- 「等」字覆盖的其他事项，用自然数为标签以便讨论有限清单。 -/
  | other (label : Nat)
  deriving DecidableEq, Repr

/-- 事项的标签：明列五项无标签，`other` 带标签。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def CollectiveSubject.label : CollectiveSubject → Option Nat
  | .other n => some n
  | _ => none

/-- 一个事项清单中出现的最大标签。 -/
@[legal_model]
def maxOtherLabel : List CollectiveSubject → Nat
  | [] => 0
  | s :: rest => max (s.label.getD 0) (maxOtherLabel rest)

/-- 清单中任一事项的标签都不超过该清单的最大标签（结构引理）。 -/
theorem maxOtherLabel_upper (l : List CollectiveSubject) :
    ∀ s ∈ l, s.label.getD 0 ≤ maxOtherLabel l := by
  induction l with
  | nil => intro s hs; cases hs
  | cons x xs ih =>
      intro s hs
      simp only [maxOtherLabel]
      cases hs with
      | head => exact Nat.le_max_left _ _
      | tail _ hmem => exact Nat.le_trans (ih s hmem) (Nat.le_max_right _ _)

/-- 第 33 条第一款「等事项」的开放性：任何有限事项清单都能被一个清单外的事项突破。
    对应法条：「劳动报酬、工作时间、休息休假、劳动安全卫生、保险福利**等**事项」——
    「等」为开放式列举，不得读成封闭清单。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem art33_subject_range_not_finitely_enumerable (l : List CollectiveSubject) :
    ∃ s : CollectiveSubject, s ∉ l := by
  refine ⟨.other (maxOtherLabel l + 1), ?_⟩
  intro hmem
  have hle := maxOtherLabel_upper l _ hmem
  have hle' : maxOtherLabel l + 1 ≤ maxOtherLabel l := hle
  omega

/-- 明列的五项事项都在协商范围内，且五项均不是 `other` 标签项。
    对应法条：第一款前半句的五项列举。 -/
@[legal_model]
def enumeratedSubjects : List CollectiveSubject :=
  [.remuneration, .workingHours, .restAndLeave, .occupationalSafety, .insuranceAndWelfare]

/-- 五项明列事项的数量与标签性质。 -/
theorem art33_enumerated_five_are_listed :
    enumeratedSubjects.length = 5 ∧
    enumeratedSubjects.all (fun s => s.label.isNone) = true := by
  decide

/-- 草案通过的主体：职工代表大会或者全体职工，二者只需其一通过；两者都未通过则不得签订。
    对应法条：「集体合同草案应当提交职工代表大会或者全体职工讨论通过」。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure DraftVote where
  /-- 职工代表大会已讨论通过。 -/
  congressPassed : Bool
  /-- 全体职工已讨论通过。 -/
  allStaffPassed : Bool

/-- 草案是否已通过。 -/
@[legal_model]
abbrev draftApproved (v : DraftVote) : Prop :=
  v.congressPassed = true ∨ v.allStaffPassed = true

/-- 通过主体的析取结构：任一主体通过即可，两者都不通过则不得通过。 -/
theorem art33_approval_body_disjunction :
    draftApproved ⟨true, false⟩ ∧ draftApproved ⟨false, true⟩ ∧
      ¬ draftApproved ⟨false, false⟩ := by
  decide

/-- 签订主体。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Signatory where
  /-- 工会代表职工签订。 -/
  | unionRep
  /-- 职工推举的代表签订。 -/
  | electedWorkerRep
  deriving DecidableEq, Repr

/-- 企业是否已建立工会这一外部核定事实。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure SigningContext where
  hasUnion : Bool

/-- 第 33 条第二款规定的签订主体。 -/
@[legal_model]
def requiredSignatory (c : SigningContext) : Signatory :=
  if c.hasUnion then .unionRep else .electedWorkerRep

/-- 签订主体由是否建立工会唯一决定，且两种主体互斥。
    对应法条：「由工会代表职工与企业签订；没有建立工会的企业，由职工推举的代表与企业
    签订」。 -/
theorem art33_signatory_exclusive (c : SigningContext) :
    (requiredSignatory c = .unionRep ↔ c.hasUnion = true) ∧
    (requiredSignatory c = .electedWorkerRep ↔ c.hasUnion = false) := by
  cases c with
  | mk hasUnion => cases hasUnion <;> decide

/-- 集体合同成立所需的两项条件：草案通过与签订主体适格。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure CollectiveContractFacts where
  vote : DraftVote
  signatory : Signatory
  context : SigningContext

/-- 集体合同已依法签订。 -/
@[legal_model]
abbrev executed (f : CollectiveContractFacts) : Prop :=
  draftApproved f.vote ∧ requiredSignatory f.context = f.signatory

/-- 草案未通过则不得签订；有工会时由推举代表签订亦不成立；两者齐备则成立。
    对应法条：第一款的「讨论通过」与第二款的签订主体。 -/
theorem art33_execution_requires_approval_and_signatory :
    ¬ executed ⟨⟨false, false⟩, .unionRep, ⟨true⟩⟩ ∧
    ¬ executed ⟨⟨true, false⟩, .electedWorkerRep, ⟨true⟩⟩ ∧
    executed ⟨⟨true, false⟩, .unionRep, ⟨true⟩⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## 八、第 34 条：报送后十五日异议期与自动生效

条文：「集体合同签订后应当报送劳动行政部门；劳动行政部门自收到集体合同文本之日起十五
日内未提出异议的，集体合同即行生效。」

「自收到之日起十五日内」的起算口径是解释选择：若收到当日不计入（期间起算的一般规则），
最后异议日为收到后第十五日；若收到当日计入，则为第十四日。本节把两种口径并列，并证明
二者在第 15 日提出异议时结论相反。 -/

/-- 十五日起算的两种口径。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive CountingConvention where
  /-- 收到当日不计入，次日起算（期间起算的一般规则）。 -/
  | excludeReceiptDay
  /-- 收到当日即计入为第一日。 -/
  | includeReceiptDay
  deriving DecidableEq, Repr

/-- 各口径下的异议窗口天数（自收到之日的次日起算的天数上限）。 -/
@[legal_model]
def objectionWindowDays : CountingConvention → Nat
  | .excludeReceiptDay => 15
  | .includeReceiptDay => 14

/-- 报送与异议的事实。`objectionDay` 为自收到次日起算的提出异议之日；`none` 表示未提异议。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure FilingFacts where
  objectionDay : Option Nat

/-- 集体合同是否自动生效：未提异议则生效；提异议则不自动生效。
    对应法条：「十五日内未提出异议的，集体合同即行生效」。 -/
@[legal_model]
def autoEffective (c : CountingConvention) (f : FilingFacts) : Bool :=
  match f.objectionDay with
  | none => true
  | some d => decide (objectionWindowDays c < d)

/-- 两种起算口径的异议窗口天数：十五日与十四日。
    对应法条：「自收到集体合同文本之日起十五日内」。 -/
theorem art34_window_values :
    objectionWindowDays .excludeReceiptDay = 15 ∧
    objectionWindowDays .includeReceiptDay = 14 := by
  decide

/-- 十五日内未提出异议即生效（任一开口径下）。
    对应法条：「未提出异议的，集体合同即行生效」。 -/
theorem art34_silence_effective (c : CountingConvention) :
    autoEffective c ⟨none⟩ = true := by
  cases c <;> rfl

/-- 异议是否阻却自动生效，等价于异议是否落在窗口内。
    对应法条：「十五日内未提出异议的，集体合同即行生效」的反面解释。 -/
theorem art34_objection_blocks_iff (c : CountingConvention) (d : Nat) :
    autoEffective c ⟨some d⟩ = false ↔ d ≤ objectionWindowDays c := by
  show decide (objectionWindowDays c < d) = false ↔ d ≤ objectionWindowDays c
  rw [decide_eq_false_iff_not]
  exact Nat.not_lt

/-- 一旦届满生效，时间继续推移不会使生效状态回退（单调性）。
    对应法条：异议期届满即生效，条文未设撤销或失效机制。 -/
theorem art34_effectiveness_monotone (c : CountingConvention) (d₁ d₂ : Nat)
    (hle : d₁ ≤ d₂) (h : autoEffective c ⟨some d₁⟩ = true) :
    autoEffective c ⟨some d₂⟩ = true := by
  have h₁ : objectionWindowDays c < d₁ := by
    have hh := h
    unfold autoEffective at hh
    exact of_decide_eq_true hh
  have h₂ : objectionWindowDays c < d₂ := Nat.lt_of_lt_of_le h₁ hle
  unfold autoEffective
  exact decide_eq_true h₂

/-- 起算方式的对照：在收到后第十五日提出异议，两种起算法给出不同结论（一为仍在异议期内
    不自动生效，一为已届满生效）。对应法条：「自收到集体合同文本之日起十五日内」。

    本定理只记录两种起算法的算术后果，**不认定哪一种为唯一正确**，也不据此主张条文缺陷。
    期间起算有通则可参照，但其射程需注意：《民法典》第二百零一条规定「按照年、月、日计算
    期间的，开始的当日不计入，自下一日开始计算」，而该条所在总则编第 200 条以「民法所称的
    期间」为限；第 34 条的报送—异议—生效是劳动行政部门对集体合同的审查程序，是否当然适用
    民事期间通则，属可争论的解释问题，本模块不代为决定。

    沿革注：《民法通则》第一百五十四条是同一规则的旧法依据，该法已自 2021 年 1 月 1 日起
    废止（见语料民法典第一千二百六十条），此处只作沿革说明，不作为现行依据。 -/
theorem art34_counting_convention_diverges :
    ∃ f : FilingFacts,
      autoEffective .excludeReceiptDay f ≠ autoEffective .includeReceiptDay f :=
  ⟨⟨some 15⟩, by decide⟩

/-! ## 九、第 35 条：集体合同标准的逐项偏序

条文：「依法签订的集体合同对企业和企业全体职工具有约束力。职工个人与企业订立的劳动合
同中劳动条件和劳动报酬等标准不得低于集体合同的规定。」

「不得低于」在劳动报酬与劳动条件两项标准上逐项比较，因此构成积偏序：自反、传递、反对
称，但**不是全序**——报酬高而条件低的个人合同与集体合同不可比。 -/

/-- 标准由劳动报酬（单位：分）与劳动条件等级两项构成。 -/
@[legal_model]
abbrev Standard := Nat × Nat

/-- 第 35 条的「不得低于」：两项标准逐项不低于。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
abbrev Standard.le (a b : Standard) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

/-- 个人合同是否满足第 35 条第二款：个人标准不低于集体标准。 -/
@[legal_model]
abbrev individualConforms (collective individual : Standard) : Prop :=
  Standard.le collective individual

/-- 偏序的自反性：个人合同恰按集体标准签订即为合规。
    对应法条：「不得低于集体合同的规定」——等于集体标准仍在允许范围内。 -/
theorem art35_le_refl (c : Standard) : Standard.le c c :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- 偏序的传递性：若个人合同不低于集体合同、且另一份合同不低于该个人合同，则后者也
    满足第 35 条。
    对应法条：「不得低于」的比较是逐项的，故可传递。 -/
theorem art35_le_trans (a b d : Standard)
    (h₁ : Standard.le a b) (h₂ : Standard.le b d) : Standard.le a d := by
  obtain ⟨h1, h2⟩ := h₁
  obtain ⟨h3, h4⟩ := h₂
  exact ⟨Nat.le_trans h1 h3, Nat.le_trans h2 h4⟩

/-- 偏序的反对称性：两项标准互相不低于即两项相等。
    对应法条：第 35 条的比较是同一组标准上的逐项比较。 -/
theorem art35_le_antisymm (a b : Standard)
    (h₁ : Standard.le a b) (h₂ : Standard.le b a) : a = b := by
  obtain ⟨h1, h2⟩ := h₁
  obtain ⟨h3, h4⟩ := h₂
  exact Prod.ext (Nat.le_antisymm h1 h3) (Nat.le_antisymm h2 h4)

/-- 逐项比较的偏序**不是全序**：报酬较高但条件较低的个人合同与集体合同不可比。
    对应法条：第二款把「劳动条件」与「劳动报酬」并列为两项标准，未设统一折算口径。 -/
theorem art35_standards_not_total :
    ∃ a b : Standard, ¬ Standard.le a b ∧ ¬ Standard.le b a :=
  ⟨(2, 1), (1, 2), by decide, by decide⟩

/-- 反例：劳动报酬低于集体标准的个人合同条款违反第 35 条第二款。
    对应法条：「劳动条件和劳动报酬等标准不得低于集体合同的规定」。 -/
theorem art35_individual_below_collective_unlawful :
    ∃ c i : Standard, ¬ individualConforms c i :=
  ⟨(5000, 3), (4999, 3), by decide⟩

/-- 合法集向上封闭：在已合规的个人合同基础上提高任一项标准，仍然合规。
    对应法条：第 35 条只设下限，不设上限。 -/
theorem art35_raising_standards_still_conforms (c i j : Standard)
    (hij : Standard.le i j) (hi : individualConforms c i) : individualConforms c j :=
  art35_le_trans c i j hi hij

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨30, 0⟩, "1"⟩
  quotation := "用人单位解除劳动合同，工会认为不适当的，有权提出意见。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。
`Standard` 是表示层类型别名（`Nat × Nat`），不是可入模型值的判断，其法律关联由
`individualConforms` 等判断的签名承载。 -/
@[legal_model] def moduleJudgments := (anyItem, art31Compliant, art32Covers, autoEffective, dismissalPermitted, draftApproved, employerUnilateral, enumeratedSubjects, executed, individualConforms, laborLawAgreementOwed, lclAgreementOwed, maxOtherLabel, mayDemandRehandle, objectionWindowDays, owedSupport, requiredNoticeDays, requiredSignatory, resignRoute, severanceOwed, sourceOf, summaryEntitled)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 28 至 35 条核对解除与终止的程序、通知与补偿条件"
      scopeNote := "第 30 条规定工会意见权，提前通知期见第 31 条，补偿见第 28 条"
      assumptions := ["解除事由的分支按条文列举区分，不推定未列事由"]
      externalFacts := ["解除事由、通知形式、通知期是否届满与工会意见处理情况"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawContractTermination
