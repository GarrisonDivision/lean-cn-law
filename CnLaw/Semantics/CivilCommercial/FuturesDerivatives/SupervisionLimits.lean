import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》监管权限、程序与信息保存

本文件核验第 106、107、112、117、150 条：

* 第 106 条第 1 款第（六）项：冻结、查封期限六个月；每次延长不超过三个月；最长不超过二年；
* 第 106 条第 1 款第（七）项：限制交易不超过三个月，案情复杂可延长三个月；
* 第 107 条：监督检查、调查人员不得少于二人并出示执法证件和有关执法文书，否则有权拒绝；
* 第 112 条：承诺整改下的中止调查、终止调查与恢复调查；
* 第 117 条：经营机构等资料保存不少于二十年，期货服务机构不少于十年；
* 第 150 条：情节严重的期货市场禁入，一定期限直至终身。

期限以月为整数计量；资源与期限的边界保留原文“不超过”“不少于”的含本数语义。
-/

namespace CnLaw.Semantics.FuturesDerivatives.SupervisionLimits

open CnLaw

@[legal_source] def art106p1i6 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 106, "1.6"⟩
  quotation := "（六）查询当事人和与被调查事件有关的单位和个人的保证金账户和银行账户以及其他具有支付、托管、结算等功能的账户信息，可以对有关文件和资料进行复制；对有证据证明已经或者可能转移或者隐匿违法资金等涉案财产或者隐匿、伪造、毁损重要证据的，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以冻结、查封，期限为六个月；因特殊原因需要延长的，每次延长期限不得超过三个月，最长期限不得超过二年；"

@[legal_model] structure FreezeFacts where
  initialMonths : Nat
  extensionMonths : Nat
  totalMonths : Nat
  deriving DecidableEq

/-- 返回（首次期限不超过六个月，每次延长不超过三个月，总期限不超过二年）。 -/
@[legal_model] def moduleJudgments (f : FreezeFacts) : Bool × Bool × Bool :=
  (decide (f.initialMonths ≤ 6), decide (f.extensionMonths ≤ 3), decide (f.totalMonths ≤ 24))

@[legal_model] def statuteModel : LegalModel (FreezeFacts → Bool × Bool × Bool) :=
  ⟨{ source := art106p1i6, methods := [.literal],
     conclusion := "冻结、查封首次期限为六个月，因特殊原因延长时每次不超过三个月，总期限不超过二年（二十四个月）。",
     scopeNote := "只核验期限上限，不判断是否属于特殊原因、是否经过主要负责人或者授权负责人批准，也不判断涉案财产范围。",
     assumptions := ["以月为单位计量，延长次数对应的每次延长期限相同地受三个月上限约束。"],
     externalFacts := ["首次期限、每次延长期限、累计总期限、审批情况。"] },
   moduleJudgments⟩

theorem freeze_initial_iff (f : FreezeFacts) :
    (statuteModel.expected f).1 = true ↔ f.initialMonths ≤ 6 := by
  simp [statuteModel, moduleJudgments]

theorem freeze_extension_iff (f : FreezeFacts) :
    (statuteModel.expected f).2.1 = true ↔ f.extensionMonths ≤ 3 := by
  simp [statuteModel, moduleJudgments]

theorem freeze_total_iff (f : FreezeFacts) :
    (statuteModel.expected f).2.2 = true ↔ f.totalMonths ≤ 24 := by
  simp [statuteModel, moduleJudgments]

theorem six_months_initial_ok (f : FreezeFacts) (h : f.initialMonths = 6) :
    (statuteModel.expected f).1 = true := by
  simp [statuteModel, moduleJudgments, h]

theorem seven_months_initial_exceeds (f : FreezeFacts) (h : f.initialMonths = 7) :
    (statuteModel.expected f).1 = false := by
  simp [statuteModel, moduleJudgments, h]

theorem three_months_extension_ok (f : FreezeFacts) (h : f.extensionMonths = 3) :
    (statuteModel.expected f).2.1 = true := by
  simp [statuteModel, moduleJudgments, h]

theorem four_months_extension_exceeds (f : FreezeFacts) (h : f.extensionMonths = 4) :
    (statuteModel.expected f).2.1 = false := by
  simp [statuteModel, moduleJudgments, h]

theorem twentyfour_months_total_ok (f : FreezeFacts) (h : f.totalMonths = 24) :
    (statuteModel.expected f).2.2 = true := by
  simp [statuteModel, moduleJudgments, h]

theorem twentyfive_months_total_exceeds (f : FreezeFacts) (h : f.totalMonths = 25) :
    (statuteModel.expected f).2.2 = false := by
  simp [statuteModel, moduleJudgments, h]

/-- 以首次六个月、每次顶格延长三个月计算总期限。 -/
@[legal_model] def freezeMaxJudgments (extensions : Nat) : Nat × Bool :=
  (6 + 3 * extensions, decide (6 + 3 * extensions ≤ 24))

@[legal_model] def freezeMaxModel : LegalModel (Nat → Nat × Bool) :=
  ⟨{ source := art106p1i6, methods := [.literal],
     conclusion := "每次延长三个月时，六年个月加 n 次延长后的总期限为 6 + 3n；总期限不超过二十四个月当且仅当延长期数不超过六次。",
     scopeNote := "只计算顶格延长下的最大可行次数，不判断实际每次是否顶格延长。",
     externalFacts := ["实际延长次数。"] },
   freezeMaxJudgments⟩

theorem max_extensions_six (n : Nat) :
    (freezeMaxModel.expected n).2 = true ↔ n ≤ 6 := by
  simp [freezeMaxModel, freezeMaxJudgments]
  omega

theorem six_extensions_duration (n : Nat) :
    (freezeMaxModel.expected n).1 = 6 + 3 * n := by
  simp [freezeMaxModel, freezeMaxJudgments]

theorem seventh_extension_exceeds :
    (freezeMaxModel.expected 7).2 = false := by
  simp [freezeMaxModel, freezeMaxJudgments]

@[legal_source] def art106p1i7 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 106, "1.7"⟩
  quotation := "（七）在调查操纵期货市场、内幕交易等重大违法行为时，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以限制被调查事件当事人的交易，但限制的时间不得超过三个月；案情复杂的，可以延长三个月；"

@[legal_model] structure RestrictionFacts where
  complexCase : Bool
  months : Nat
  deriving DecidableEq

@[legal_model] def restrictionJudgments (r : RestrictionFacts) : Bool :=
  decide (r.months ≤ if r.complexCase then 6 else 3)

@[legal_model] def restrictionModel : LegalModel (RestrictionFacts → Bool) :=
  ⟨{ source := art106p1i7, methods := [.literal],
     conclusion := "限制交易一般不得超过三个月；案情复杂的可延长三个月，即最长六个月。",
     scopeNote := "只核验限制交易期限上限，不判断是否属于操纵期货市场、内幕交易等重大违法行为，也不判断批准程序。",
     externalFacts := ["是否属于案情复杂、限制交易持续的月数。"] },
   restrictionJudgments⟩

theorem restriction_iff (r : RestrictionFacts) :
    restrictionModel.expected r = true ↔
      r.months ≤ (if r.complexCase then 6 else 3) := by
  simp [restrictionModel, restrictionJudgments]

theorem simple_three_months_ok (r : RestrictionFacts) (hc : r.complexCase = false)
    (hm : r.months = 3) : restrictionModel.expected r = true := by
  simp [restrictionModel, restrictionJudgments, hc, hm]

theorem simple_four_months_exceeds (r : RestrictionFacts) (hc : r.complexCase = false)
    (hm : r.months = 4) : restrictionModel.expected r = false := by
  simp [restrictionModel, restrictionJudgments, hc, hm]

theorem complex_six_months_ok (r : RestrictionFacts) (hc : r.complexCase = true)
    (hm : r.months = 6) : restrictionModel.expected r = true := by
  simp [restrictionModel, restrictionJudgments, hc, hm]

theorem complex_seven_months_exceeds (r : RestrictionFacts) (hc : r.complexCase = true)
    (hm : r.months = 7) : restrictionModel.expected r = false := by
  simp [restrictionModel, restrictionJudgments, hc, hm]

theorem complex_extension_adds_three (r : RestrictionFacts) (hc : r.complexCase = true)
    (hm : r.months = 4) : restrictionModel.expected r = true := by
  simp [restrictionModel, restrictionJudgments, hc, hm]

@[legal_source] def art107 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 107, "1"⟩
  quotation := "国务院期货监督管理机构依法履行职责，进行监督检查或者调查，其监督检查、调查的人员不得少于二人，并应当出示执法证件和检查、调查、查询等相关执法文书。监督检查、调查的人员少于二人或者未出示执法证件和有关执法文书的，被检查、调查的单位或者个人有权拒绝。"

@[legal_model] structure InspectionFacts where
  officers : Nat
  credentialsShown : Bool
  documentsShown : Bool
  deriving DecidableEq

/-- 返回（检查调查程序合规，被检查调查人有权拒绝）。 -/
@[legal_model] def inspectionJudgments (i : InspectionFacts) : Bool × Bool :=
  let regular := decide (2 ≤ i.officers) && i.credentialsShown && i.documentsShown
  (regular, !regular)

@[legal_model] def inspectionModel : LegalModel (InspectionFacts → Bool × Bool) :=
  ⟨{ source := art107, methods := [.literal],
     conclusion := "监督检查、调查人员不得少于二人，并应出示执法证件和有关执法文书；人员少于二人或未出示证件、文书的，被检查、调查方有权拒绝。",
     scopeNote := "只核验人数与证件文书的形式要件，不判断检查调查本身是否属于依法履行职责，也不判断拒绝的后续后果。",
     externalFacts := ["检查调查人员人数、是否出示执法证件、是否出示有关执法文书。"] },
   inspectionJudgments⟩

theorem inspection_regular_iff (i : InspectionFacts) :
    (inspectionModel.expected i).1 = true ↔
      2 ≤ i.officers ∧ i.credentialsShown = true ∧ i.documentsShown = true := by
  simp [inspectionModel, inspectionJudgments]
  grind

theorem may_refuse_iff (i : InspectionFacts) :
    (inspectionModel.expected i).2 = true ↔
      i.officers < 2 ∨ i.credentialsShown = false ∨ i.documentsShown = false := by
  simp [inspectionModel, inspectionJudgments]
  grind

theorem one_officer_may_refuse (i : InspectionFacts) (h : i.officers = 1)
    (hc : i.credentialsShown = true) (hd : i.documentsShown = true) :
    (inspectionModel.expected i).2 = true := by
  rw [may_refuse_iff]; exact Or.inl (by omega)

theorem two_officers_regular_ok (i : InspectionFacts) (ho : 2 ≤ i.officers)
    (hc : i.credentialsShown = true) (hd : i.documentsShown = true) :
    (inspectionModel.expected i).1 = true := by
  rw [inspection_regular_iff]; exact ⟨ho, hc, hd⟩

theorem no_credentials_may_refuse (i : InspectionFacts) (h : i.credentialsShown = false) :
    (inspectionModel.expected i).2 = true := by
  rw [may_refuse_iff]; exact Or.inr (Or.inl h)

theorem no_documents_may_refuse (i : InspectionFacts) (h : i.documentsShown = false) :
    (inspectionModel.expected i).2 = true := by
  rw [may_refuse_iff]; exact Or.inr (Or.inr h)

@[legal_source] def art112p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 112, "1"⟩
  quotation := "国务院期货监督管理机构对涉嫌期货违法的单位或者个人进行调查期间，被调查的当事人书面申请，承诺在国务院期货监督管理机构认可的期限内纠正涉嫌违法行为，赔偿有关交易者损失，消除损害或者不良影响的，国务院期货监督管理机构可以决定中止调查。被调查的当事人履行承诺的，国务院期货监督管理机构可以决定终止调查；被调查的当事人未履行承诺或者有国务院规定的其他情形的，应当恢复调查。具体办法由国务院规定。"

@[legal_model] structure CommitmentFacts where
  appliedInWriting : Bool
  commitmentAccepted : Bool
  performed : Bool
  otherCircumstances : Bool
  deriving DecidableEq

/-- 返回（可中止调查，可终止调查，应当恢复调查）。 -/
@[legal_model] def commitmentJudgments (c : CommitmentFacts) : Bool × Bool × Bool :=
  let suspended := c.appliedInWriting && c.commitmentAccepted
  (suspended, suspended && c.performed, suspended && (!c.performed || c.otherCircumstances))

@[legal_model] def commitmentModel : LegalModel (CommitmentFacts → Bool × Bool × Bool) :=
  ⟨{ source := art112p1, methods := [.literal],
     conclusion := "书面申请并作出监管机构认可的承诺后可以中止调查；履行承诺可以终止调查；未履行承诺或者有国务院规定的其他情形应当恢复调查。",
     scopeNote := "只核验中止、终止、恢复调查的三项条件，不判断承诺内容是否充分、期限是否认可，也不判断具体办法中的其他情形。",
     externalFacts := ["是否书面申请、承诺是否获认可、是否履行承诺、是否存在国务院规定的其他情形。"] },
   commitmentJudgments⟩

theorem suspend_iff (c : CommitmentFacts) :
    (commitmentModel.expected c).1 = true ↔
      c.appliedInWriting = true ∧ c.commitmentAccepted = true := by
  simp [commitmentModel, commitmentJudgments]

theorem terminate_iff (c : CommitmentFacts) :
    (commitmentModel.expected c).2.1 = true ↔
      c.appliedInWriting = true ∧ c.commitmentAccepted = true ∧ c.performed = true := by
  simp [commitmentModel, commitmentJudgments]
  grind

theorem resume_iff (c : CommitmentFacts) :
    (commitmentModel.expected c).2.2 = true ↔
      c.appliedInWriting = true ∧ c.commitmentAccepted = true ∧
        (c.performed = false ∨ c.otherCircumstances = true) := by
  simp [commitmentModel, commitmentJudgments]
  grind

theorem performed_commitment_no_resume (c : CommitmentFacts)
    (hp : c.performed = true) (ho : c.otherCircumstances = false) :
    (commitmentModel.expected c).2.2 = false := by
  simp [commitmentModel, commitmentJudgments, hp, ho]

theorem unperformed_commitment_resumes (c : CommitmentFacts)
    (hs : c.appliedInWriting = true) (ha : c.commitmentAccepted = true)
    (hp : c.performed = false) : (commitmentModel.expected c).2.2 = true := by
  rw [resume_iff]; exact ⟨hs, ha, Or.inl hp⟩

theorem other_circumstance_resumes (c : CommitmentFacts)
    (hs : c.appliedInWriting = true) (ha : c.commitmentAccepted = true)
    (ho : c.otherCircumstances = true) : (commitmentModel.expected c).2.2 = true := by
  rw [resume_iff]; exact ⟨hs, ha, Or.inr ho⟩

@[legal_source] def art117 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 117, "1"⟩
  quotation := "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等应当按照规定妥善保存与业务经营相关的资料和信息，任何人不得泄露、隐匿、伪造、篡改或者毁损。期货经营机构、期货交易场所、期货结算机构和非期货经营机构结算参与人的信息和资料的保存期限不得少于二十年；期货服务机构的信息和资料的保存期限不得少于十年。"

@[legal_model] structure RecordFacts where
  isServiceInstitution : Bool
  years : Nat
  deriving DecidableEq

/-- 期货服务机构十年，其他所列机构二十年；均不得少于。 -/
@[legal_model] def recordJudgments (r : RecordFacts) : Bool :=
  decide ((if r.isServiceInstitution then 10 else 20) ≤ r.years)

@[legal_model] def recordModel : LegalModel (RecordFacts → Bool) :=
  ⟨{ source := art117, methods := [.literal],
     conclusion := "期货经营机构、期货交易场所、期货结算机构和非期货经营机构结算参与人的资料保存期限不得少于二十年；期货服务机构不得少于十年。",
     scopeNote := "只核验两类主体的最低保存年限，不判断具体资料是否属于与业务经营相关的资料和信息，也不判断泄露、隐匿、伪造、篡改、毁损行为。",
     externalFacts := ["主体是否属于期货服务机构、实际保存年限。"] },
   recordJudgments⟩

theorem record_required_years (r : RecordFacts) :
    recordModel.expected r = true ↔
      r.years ≥ (if r.isServiceInstitution then 10 else 20) := by
  simp [recordModel, recordJudgments]

theorem service_institution_ten_ok (r : RecordFacts) (hs : r.isServiceInstitution = true)
    (hy : r.years = 10) : recordModel.expected r = true := by
  simp [recordModel, recordJudgments, hs, hy]

theorem service_institution_nine_fails (r : RecordFacts) (hs : r.isServiceInstitution = true)
    (hy : r.years = 9) : recordModel.expected r = false := by
  simp [recordModel, recordJudgments, hs, hy]

theorem institution_twenty_ok (r : RecordFacts) (hs : r.isServiceInstitution = false)
    (hy : r.years = 20) : recordModel.expected r = true := by
  simp [recordModel, recordJudgments, hs, hy]

theorem institution_nineteen_fails (r : RecordFacts) (hs : r.isServiceInstitution = false)
    (hy : r.years = 19) : recordModel.expected r = false := by
  simp [recordModel, recordJudgments, hs, hy]

theorem institution_compliance_implies_service_compliance (r : RecordFacts)
    (h : recordModel.expected { r with isServiceInstitution := false } = true) :
    recordModel.expected { r with isServiceInstitution := true } = true := by
  simp [recordModel, recordJudgments] at h ⊢
  omega

@[legal_source] def art150p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 150, "1"⟩
  quotation := "违反法律、行政法规或者国务院期货监督管理机构的有关规定，情节严重的，国务院期货监督管理机构可以对有关责任人员采取期货市场禁入的措施。"

@[legal_source] def art150p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 150, "2"⟩
  quotation := "前款所称期货市场禁入，是指在一定期限内直至终身不得进行期货交易、从事期货业务，不得担任期货经营机构、期货交易场所、期货结算机构的董事、监事、高级管理人员或者负责人的制度。"

@[legal_model] structure BanFacts where
  seriousViolation : Bool
  duration : Option Nat
  elapsedMonths : Nat
  deriving DecidableEq

/-- 返回（可采取禁入措施，当前仍在禁入期内）。duration = none 表示终身。 -/
@[legal_model] def banJudgments (b : BanFacts) : Bool × Bool :=
  (b.seriousViolation,
   b.seriousViolation && match b.duration with
     | none => true
     | some d => decide (b.elapsedMonths < d))

@[legal_model] def banModel : LegalModel (BanFacts → Bool × Bool) :=
  ⟨{ source := art150p1, methods := [.literal],
     supporting := [⟨art150p2, .relatedProvision, "第二款把期货市场禁入界定为一定期限内直至终身不得交易、从业及担任特定职务。"⟩],
     conclusion := "违反相关规定且情节严重的，监管机构可以对责任人员采取期货市场禁入；禁入期限可为一定期限直至终身，期限内不得进行期货交易、从事期货业务或担任相关职务。",
     scopeNote := "只核验情节严重前提与禁入期限的存续边界，不判断情节是否严重，也不判断禁入的具体范围与救济程序。",
     externalFacts := ["是否情节严重、禁入期限（终身或月数）、已经过的月数。"] },
   banJudgments⟩

theorem may_ban_iff (b : BanFacts) :
    (banModel.expected b).1 = true ↔ b.seriousViolation = true := by
  simp [banModel, banJudgments]

theorem not_serious_no_ban (b : BanFacts) (h : b.seriousViolation = false) :
    (banModel.expected b).1 = false ∧ (banModel.expected b).2 = false := by
  simp [banModel, banJudgments, h]

theorem lifetime_ban_always_current (b : BanFacts) (h : b.seriousViolation = true)
    (hd : b.duration = none) : (banModel.expected b).2 = true := by
  simp [banModel, banJudgments, h, hd]

theorem finite_ban_current_iff (b : BanFacts) (h : b.seriousViolation = true)
    (d : Nat) (hd : b.duration = some d) :
    (banModel.expected b).2 = true ↔ b.elapsedMonths < d := by
  simp [banModel, banJudgments, h, hd]

theorem finite_ban_expires (b : BanFacts) (h : b.seriousViolation = true)
    (d : Nat) (hd : b.duration = some d) (he : d ≤ b.elapsedMonths) :
    (banModel.expected b).2 = false := by
  simp [banModel, banJudgments, h, hd]
  omega

end CnLaw.Semantics.FuturesDerivatives.SupervisionLimits
