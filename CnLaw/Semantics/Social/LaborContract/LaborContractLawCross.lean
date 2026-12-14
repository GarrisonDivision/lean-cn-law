import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborLaw
import CnLaw.Generated.Social.LaborContractLaw

/-!
# CnLaw.Semantics.LaborContractLawCross — 《劳动法》与《劳动合同法》的交叠对照

《劳动法》（1994 年通过，2018 年修正，13 章 107 条）与《劳动合同法》（2007 年通过，
2012 年修正，8 章 98 条）是前法与后法。本模块只做一件事：把两法在同一事项上的规则
差异**逐条落到可算的判定上**，并标明差异的方向。

## 结论先行：两法之间没有找到真正的冲突

按概念溯源、主体同一、体系消解、有意留白四项自检逐条核过之后，两法交叠区**不存在**「同一事实、同一主体、结论相反、后法未解决」
的情形（`C_conflict`），也**不存在**两法都未覆盖而必然发生的环节（`D_gap`）。全部差异都是
后法在前法基础上的取代、细化或扩张，属正常代际演进。

本模块因此不登记任何缺陷，只建五组**规则变迁定理**（方向明确、可算、可核对原文）：

| 事项 | 劳动法 | 劳动合同法 | 方向 |
|---|---|---|---|
| 医疗期保护 | 第 29 条第（二）项「患病或者负伤」 | 第 42 条第（三）项「患病或者**非因工**负伤」 | 射程限缩 |
| 终止事由 | 第 23 条含「当事人约定的终止条件」 | 第 44 条只列六项法定情形 | 约定终止取消 |
| 经济补偿 | 第 28 条仅第 24、26、27 条三类 | 第 46 条七项，含劳动者依第 38 条解除 | 范围扩张 |
| 违约金 | 第 19 条第（七）项把违约责任列为必备条款 | 第 25 条只准服务期与竞业限制 | 范围限缩 |
| 集体合同标准 | 第 35 条只要求个人合同不低于集体合同 | 第 55 条另加「集体合同不得低于当地最低标准」 | 下限增设 |

上述五处都是两法各自的**原文表述**，不是本模块引入的概念；差异方向由定理固定，不由注释
声称。

建模边界：不判断某具体争议应适用哪一部法（属法律适用问题）；不核定医疗期长度、当地最低
工资标准、经济补偿年限等数值（由行政法规、地方规定与事实认定确定）；《劳动合同法实施
条例》等配套规定只在注释中提及，不纳入本模块的形式化范围。
-/

namespace CnLaw.Semantics.LaborContractLawCross

/-! ## 一、医疗期保护：从「负伤」到「非因工负伤」

劳动法第 29 条第（二）项写「患病或者负伤，在规定的医疗期内的」，**未限定负伤的成因**；
劳动合同法第 42 条第（三）项写「患病或者**非因工**负伤，在规定的医疗期内的」，把因工负伤
排除出该项；因工负伤要进第（二）项的保护，须「被确认丧失或者部分丧失劳动能力」。

两者之间因此存在一片射程差：**因工负伤、但未经劳动能力鉴定确认为丧失或部分丧失劳动能力、
仍在医疗期内**的劳动者。 -/

/-- 一个具体的劳动者事实：因工负伤，未经劳动能力鉴定确认丧失或部分丧失劳动能力，
    仍在规定的医疗期内。三个字段都是原文表述的可判定化。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure WorkInjuryCase where
  /-- 负伤是否因工（对应「因工负伤」与「非因工负伤」的对立）。 -/
  workRelated : Bool
  /-- 是否「被确认丧失或者部分丧失劳动能力」。 -/
  lossAssessed : Bool
  /-- 是否「在规定的医疗期内」。 -/
  inMedicalPeriod : Bool
  deriving DecidableEq, Repr

/-- 劳动法第 29 条第（二）项的射程：「患病或者负伤，在规定的医疗期内」，负伤不限定成因，
    故凡在医疗期内即落入该项（第（一）项另管已确认丧失劳动能力的职业病与因工负伤）。 -/
@[legal_model]
def art29Protects (w : WorkInjuryCase) : Prop := w.inMedicalPeriod = true

/-- 劳动合同法第 42 条第（三）项的射程：只覆盖「非因工负伤」；因工负伤要落入第（二）项，
    须已「被确认丧失或者部分丧失劳动能力」。 -/
@[legal_model]
def art42Protects (w : WorkInjuryCase) : Prop :=
  w.inMedicalPeriod = true ∧ (w.workRelated = false ∨ w.lossAssessed = true)

/-- **射程差异**：因工负伤、未经劳动能力鉴定、仍在医疗期内的劳动者，按劳动法第 29 条受保护，
    按劳动合同法第 42 条不受保护。这是两法原文表述的直接后果，不是解释争议。 -/
theorem art29_protects_where_art42_does_not :
    ∃ w : WorkInjuryCase, art29Protects w ∧ ¬ art42Protects w := by
  refine ⟨⟨true, false, true⟩, rfl, ?_⟩
  simp [art42Protects]

/-- 反向不存在：后法保护的每一类事实，前法都保护（后法是在前法射程内的限缩，不是另开一类）。 -/
theorem art42_protects_implies_art29 (w : WorkInjuryCase) :
    art42Protects w → art29Protects w := fun h => h.1

/-- 已确认丧失或部分丧失劳动能力的因工负伤，两法都保护，无射程差。 -/
theorem assessed_work_injury_both_protect :
    art29Protects ⟨true, true, true⟩ ∧ art42Protects ⟨true, true, true⟩ := by
  refine ⟨rfl, ?_⟩
  simp [art42Protects]

/-! ## 二、终止事由：约定终止条件的取消

劳动法第 23 条：「劳动合同期满**或者当事人约定的劳动合同终止条件出现**，劳动合同即行终止。」
劳动合同法第 44 条只列六项法定情形（期满、享受基本养老保险待遇、死亡或宣告死亡失踪、
用人单位破产、营业执照被吊销或关闭撤销或提前解散、法律行政法规规定的其他情形），
**没有「当事人约定的终止条件」这一项**。 -/

/-- 劳动法第 23 条的终止事由。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art23Ground where
  /-- 劳动合同期满。 -/
  | expiry
  /-- 当事人约定的劳动合同终止条件出现。 -/
  | agreedCondition
  deriving DecidableEq, Repr

/-- 劳动合同法第 44 条的六项终止情形。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Art44Ground where
  | expiry
  | pensionStarted
  | deathOrDeclaredMissing
  | employerBankrupt
  | licenseRevokedOrDissolved
  | otherStatutory
  deriving DecidableEq, Repr

/-- 把劳动法第 23 条的两类事由映射到劳动合同法第 44 条：期满有落点，约定终止条件无落点。 -/
@[legal_model]
def art44Counterpart : Art23Ground → Option Art44Ground
  | .expiry => some .expiry
  | .agreedCondition => none

/-- **约定终止条件在后法中没有对应项**：这正是两法在终止事由上的全部差异所在。 -/
theorem agreed_condition_has_no_art44_counterpart :
    art44Counterpart .agreedCondition = none := rfl

/-- 期满事由两法一致，未被取消。 -/
theorem expiry_survives_the_later_law :
    art44Counterpart .expiry = some .expiry := rfl

/-- 差异的穷尽性：劳动法第 23 条的两类事由中，只有期满一类进入后法，约定类被整体取消。 -/
theorem art23_grounds_partition :
    (art44Counterpart .expiry).isSome = true ∧
    (art44Counterpart .agreedCondition).isSome = false := by
  decide

/-! ## 三、经济补偿：范围单调扩张

劳动法第 28 条只对「依据第 24、26、27 条解除」给补偿；劳动合同法第 46 条列七项，其中
第（一）项是「劳动者依照本法第 38 条规定解除劳动合同的」——而第 38 条对应的正是前法
第 32 条（劳动者因用人单位违法而随时解除），前法第 28 条**不列**该条。 -/

/-- 两法共同涉及的解除／终止事由，统一到一个类型上以便比较补偿义务。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive DismissalGround where
  /-- 协商一致解除（前法第 24 条 / 后法第 36 条）。 -/
  | mutualAgreement
  /-- 非过失性解除（前法第 26 条 / 后法第 40 条）。 -/
  | noticeDismissal
  /-- 经济性裁员（前法第 27 条 / 后法第 41 条）。 -/
  | layoff
  /-- 劳动者因用人单位违法而解除（前法第 32 条 / 后法第 38 条）。 -/
  | workerResignsForBreach
  /-- 固定期限合同期满终止（前法仅第 23 条，未列补偿；后法第 44 条第（一）项 + 第 46 条第（五）项）。 -/
  | fixedTermExpiry
  /-- 用人单位破产或营业执照被吊销等（后法第 44 条第（四）（五）项 + 第 46 条第（六）项）。 -/
  | employerInsolvency
  /-- 法律、行政法规规定的其他情形。 -/
  | otherStatutory
  deriving DecidableEq, Repr

/-- 劳动法第 28 条：只补偿第 24、26、27 条三类。 -/
@[legal_model]
def art28Compensates : DismissalGround → Bool
  | .mutualAgreement => true
  | .noticeDismissal => true
  | .layoff => true
  | _ => false

/-- 劳动合同法第 46 条：七项，覆盖前法三类并扩展。 -/
@[legal_model]
def art46Compensates : DismissalGround → Bool
  | .mutualAgreement => true
  | .noticeDismissal => true
  | .layoff => true
  | .workerResignsForBreach => true
  | .fixedTermExpiry => true
  | .employerInsolvency => true
  | .otherStatutory => true

/-- **单调扩张**：前法给补偿的每一类事由，后法都给补偿——后法在任何方向上都不窄于前法。 -/
theorem art46_never_narrower (g : DismissalGround) :
    art28Compensates g = true → art46Compensates g = true := by
  cases g <;> simp [art28Compensates, art46Compensates]

/-- **严格更宽**：劳动者因用人单位违法而解除时，前法不补偿、后法补偿。这是两法补偿范围差异
    的实质所在（前法第 28 条未列第 32 条，后法第 46 条第（一）项明列第 38 条）。 -/
theorem art46_compensates_worker_resignation :
    art28Compensates .workerResignsForBreach = false ∧
    art46Compensates .workerResignsForBreach = true := by
  decide

/-- 严格更宽的第二处：固定期限合同期满终止，后法补偿、前法不补偿。 -/
theorem art46_compensates_fixed_term_expiry :
    art28Compensates .fixedTermExpiry = false ∧
    art46Compensates .fixedTermExpiry = true := by
  decide

/-- 扩张的边界：后法的扩张是单向的，不存在「前法补偿而后法不补偿」的事由。 -/
theorem no_regression_in_compensation :
    ∀ g : DismissalGround, art28Compensates g = true → art46Compensates g = true :=
  art46_never_narrower

/-! ## 四、违约金：范围限缩

劳动法第 19 条把「违反劳动合同的责任」列为劳动合同的**必备条款**第（七）项，未限定事由；
劳动合同法第 17 条的九项必备条款中已无该项，并在第 25 条规定「除本法第二十二条和第二十三条
规定的情形外，用人单位不得与劳动者约定由劳动者承担违约金」。 -/

/-- 约定由劳动者承担违约金的依据事由。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive PenaltyBasis where
  /-- 服务期（劳动合同法第 22 条）。 -/
  | servicePeriod
  /-- 竞业限制（劳动合同法第 23 条）。 -/
  | nonCompete
  /-- 其他事由（例如一般违约）。 -/
  | otherGround
  deriving DecidableEq, Repr

/-- 劳动法第 19 条第（七）项把违约责任列为必备条款，未限定事由，故任何事由皆可约定。 -/
@[legal_model]
def art19AllowsPenalty (_ : PenaltyBasis) : Bool := true

/-- 劳动合同法第 25 条：只准服务期与竞业限制两类。 -/
@[legal_model]
def art25AllowsPenalty : PenaltyBasis → Bool
  | .servicePeriod => true
  | .nonCompete => true
  | .otherGround => false

/-- **限缩**：一般违约事由上，前法允许约定劳动者责任、后法禁止约定违约金。 -/
theorem other_ground_penalty_forbidden_only_by_later_law :
    art19AllowsPenalty .otherGround = true ∧ art25AllowsPenalty .otherGround = false := by
  decide

/-- 限缩不是全盘禁止：服务期与竞业限制两事由两法都允许。 -/
theorem two_bases_both_allow :
    art19AllowsPenalty .servicePeriod = true ∧ art25AllowsPenalty .servicePeriod = true ∧
    art19AllowsPenalty .nonCompete = true ∧ art25AllowsPenalty .nonCompete = true := by
  decide

/-- 后法允许的事由全部是前法允许的事由的子集（限缩方向单向，不会出现后法新开事由）。 -/
theorem art25_subset_of_art19 (b : PenaltyBasis) :
    art25AllowsPenalty b = true → art19AllowsPenalty b = true := by
  intro _; rfl

/-- 违约金的合法事由计数：前法不限事由（本篇不设上限），后法恰两类。 -/
theorem later_law_caps_penalty_bases :
    ([PenaltyBasis.servicePeriod, PenaltyBasis.nonCompete].filter art25AllowsPenalty).length = 2 ∧
    art25AllowsPenalty .otherGround = false := by
  decide

/-! ## 五、集体合同：在集体合同之下增设「当地最低标准」这一层

劳动法第 35 条只要求「职工个人与企业订立的劳动合同中劳动条件和劳动报酬等标准不得低于
集体合同的规定」——比较对象只有集体合同。劳动合同法第 55 条在此之上再加一层：「集体合同
中劳动报酬和劳动条件等标准不得低于当地人民政府规定的最低标准」。 -/

/-- 三层标准的比较事实：当地最低标准、集体合同标准、个人劳动合同标准。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure StandardLayers where
  localMinimum : Nat
  collective : Nat
  individual : Nat
  deriving DecidableEq, Repr

/-- 劳动法第 35 条：只需个人合同不低于集体合同。 -/
@[legal_model]
def art35Compliant (s : StandardLayers) : Prop := s.collective ≤ s.individual

/-- 劳动合同法第 55 条：集体合同不低于当地最低标准，且个人合同不低于集体合同。 -/
@[legal_model]
def art55Compliant (s : StandardLayers) : Prop :=
  s.localMinimum ≤ s.collective ∧ s.collective ≤ s.individual

/-- 后法蕴含前法：满足第 55 条的，必然满足第 35 条。 -/
theorem art55_implies_art35 (s : StandardLayers) :
    art55Compliant s → art35Compliant s := fun h => h.2

/-- **增设的一层**：集体合同标准低于当地最低标准、但个人合同不低于集体合同时，
    按前法第 35 条合规、按后法第 55 条不合规。 -/
theorem collective_below_local_minimum :
    ∃ s : StandardLayers, art35Compliant s ∧ ¬ art55Compliant s := by
  refine ⟨⟨100, 50, 60⟩, ?_, ?_⟩
  · simp [art35Compliant]
  · simp [art55Compliant]

/-- 三层同时到位时两法都合规。 -/
theorem all_three_layers_ordered : art55Compliant ⟨100, 120, 150⟩ := by
  simp [art55Compliant]

/-- 后法不合规而前法合规的情形必然落在「集体合同低于当地最低标准」这一处，
    不是别的原因（差异的定位定理）。 -/
theorem sole_divergence_point (s : StandardLayers)
    (h35 : art35Compliant s) (h55 : ¬ art55Compliant s) :
    s.collective < s.localMinimum := by
  simp only [art35Compliant] at h35
  simp only [art55Compliant] at h55
  rcases Nat.lt_or_ge s.collective s.localMinimum with h | h
  · exact h
  · exact absurd ⟨h, h35⟩ h55

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨28, 0⟩, "1"⟩
  quotation := "用人单位依据本法第二十四条、第二十六条、第二十七条的规定解除劳动合同的，应当依照国家有关规定给予经济补偿。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (art19AllowsPenalty, art25AllowsPenalty, art28Compensates, art29Protects, art35Compliant, art42Protects, art44Counterpart, art46Compensates, art55Compliant)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核对《劳动法》与《劳动合同法》交叠区的五组规则变迁"
      scopeNote := "第 28 条的补偿范围限于三类解除，后法第 46 条扩张为七项"
      assumptions := ["同一事项按后法优先比较，不以项号对应"]
      externalFacts := ["解除类型、适用法条与行为时点"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborContractLawCross
