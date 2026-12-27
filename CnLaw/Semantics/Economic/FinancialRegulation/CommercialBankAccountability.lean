import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Economic.FinancialRegulation.CommercialBankFines

/-!
# 《中华人民共和国商业银行法》民事责任、行政救济与附则（非重叠部分）

本模块只保留主干第一批模块未深度覆盖的条文与款，形式化第 73 条第 1 款（迟延履行利息
及其他民事责任）、第 88 条（单位或个人强令发放贷款、提供担保的责任，以及工作人员未予拒绝
的纪律处分与相应赔偿责任）、第 89 条（取消任职资格直至终身、禁止从事银行业工作直至终身、
警告与罚款幅度）、第 90 条（行政处罚的司法救济）以及第 92 至 95 条（外资银行、信用合作社、
邮政企业的适用与施行日期）。

金额字段单位均为“分”：第 89 条第二款“五万元以上五十万元以下”即 5,000,000 分至
50,000,000 分，含上下端点。

范围划分（不重复登记）：
- 第 73 条第 2 款、第 79 条由 `CommercialBankFines` 核验；本模块只核第 73 条第 1 款。
- 第 84 至 87 条（工作人员受贿、贪污挪用、玩忽职守与泄露秘密的责任）由主干 `Liability`
  深度核验，本模块不再建模、不再登记。
- 第 82、83 条由主干 `Liability` 核验；第 74 至 78、80、81 条由本专题
  `CommercialBankSupervision` 核验，本模块不重复。

所有事实认定（是否构成犯罪、损失数额、情节轻重、是否尚不构成犯罪）由司法机关或主管机关
认定，不在本模块数值结论范围内。
-/

namespace CnLaw.Semantics.CommercialBankAccountability

open CnLaw CnLaw.LawSource CnLaw.LegalModel

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_008", "2015-10-01", ArticleId.ordinary 90, "0"⟩
  quotation := "商业银行及其工作人员对国务院银行业监督管理机构、中国人民银行的处罚决定不服的，可以依照《中华人民共和国行政诉讼法》的规定向人民法院提起诉讼。"

@[legal_model] structure AccountabilityJudgments where
  -- 第 73 条第 1 款
  civilLiabilityGroundCount : Nat
  delayInterestApplies : Bool
  otherCivilLiabilityPreserved : Bool
  delayInterest : Nat → Nat → Nat
  -- 第 88 条
  coercionDiscipline : Bool
  coercionCompensationOnLoss : Bool
  failureToRefuseDiscipline : Bool
  failureToRefuseCompensation : Bool
  -- 第 89 条
  qualificationCancellationAllowed : Bool
  bankingBanAllowed : Bool
  lifetimeBanAllowed : Bool
  warningAllowed : Bool
  fineMinimum : Nat
  fineMaximum : Nat
  fineInRange : Nat → Bool
  -- 第 90 条
  judicialReviewAvailable : Bool
  bankMaySue : Bool
  staffMaySue : Bool
  -- 第 92 条
  foreignBankTypeCount : Nat
  thisLawAppliesToForeignBanks : Bool
  specialRulePrevails : Bool
  -- 第 93 条
  creditCoopTypeCount : Nat
  creditCoopListedBusinessCount : Nat
  thisLawAppliesToCreditCoops : Bool
  -- 第 94 条
  postalEnterpriseCovered : Bool
  thisLawAppliesToPostalBusiness : Bool
  -- 第 95 条
  effectiveYear : Nat
  effectiveMonth : Nat
  effectiveDay : Nat
  effectiveDateCode : Nat

@[legal_model] def moduleJudgments : AccountabilityJudgments where
  civilLiabilityGroundCount := 4
  delayInterestApplies := true
  otherCivilLiabilityPreserved := true
  delayInterest := fun days rate => days * rate
  coercionDiscipline := true
  coercionCompensationOnLoss := true
  failureToRefuseDiscipline := true
  failureToRefuseCompensation := true
  qualificationCancellationAllowed := true
  bankingBanAllowed := true
  lifetimeBanAllowed := true
  warningAllowed := true
  fineMinimum := 5_000_000
  fineMaximum := 50_000_000
  fineInRange := fun amount => decide (5_000_000 ≤ amount ∧ amount ≤ 50_000_000)
  judicialReviewAvailable := true
  bankMaySue := true
  staffMaySue := true
  foreignBankTypeCount := 3
  thisLawAppliesToForeignBanks := true
  specialRulePrevails := true
  creditCoopTypeCount := 2
  creditCoopListedBusinessCount := 3
  thisLawAppliesToCreditCoops := true
  postalEnterpriseCovered := true
  thisLawAppliesToPostalBusiness := true
  effectiveYear := 2015
  effectiveMonth := 10
  effectiveDay := 1
  effectiveDateCode := 20151001

@[legal_model] def statuteModel : LegalModel AccountabilityJudgments :=
  ⟨{ source := statuteText, methods := [.literal, .systematic]
     conclusion := "商业银行及其工作人员对国务院银行业监督管理机构、中国人民银行的处罚决定不服的可依法向人民法院提起诉讼；第 89 条罚款幅度为五万元以上五十万元以下（以分为单位即 5,000,000 至 50,000,000 分），可取消任职资格直至终身、禁止从事银行业工作直至终身；第 88 条规定强令放贷、担保及工作人员未予拒绝的纪律处分与赔偿责任；外资银行、信用合作社、邮政企业适用本法有关规定；本法自 2015 年 10 月 1 日起施行。"
     scopeNote := "仅建模第 73 条第 1 款、第 88 至 90 条与第 92 至 95 条的责任路径、罚款幅度（单位：分）、适用主体与施行日期结构；第 73 条第 2 款、第 79 条由 CommercialBankFines 核验，第 84 至 87 条由主干 Liability 核验，第 82、83 条亦由 Liability 核验，本模块均不重复。"
     externalFacts := ["是否构成犯罪、违法所得与损失数额、情节轻重、尚不构成犯罪时的纪律处分与具体裁量、实际适用的特别规定。"] },
   moduleJudgments⟩

/-! ## 第 73 条第 1 款：民事责任与迟延履行利息 -/

theorem civil_liability_ground_count : moduleJudgments.civilLiabilityGroundCount = 4 := rfl

theorem delay_interest_zero_days (rate : Nat) :
    moduleJudgments.delayInterest 0 rate = 0 := by
  simp [moduleJudgments]

theorem delay_interest_monotone_days (d d' rate : Nat) (h : d ≤ d') :
    moduleJudgments.delayInterest d rate ≤ moduleJudgments.delayInterest d' rate := by
  unfold moduleJudgments
  dsimp only
  exact Nat.mul_le_mul_right rate h

theorem delay_interest_positive (d rate : Nat) (hd : 0 < d) (hr : 0 < rate) :
    0 < moduleJudgments.delayInterest d rate := by
  unfold moduleJudgments
  dsimp only
  exact Nat.mul_pos hd hr

theorem article73_civil_liability_axes :
    moduleJudgments.delayInterestApplies = true ∧
    moduleJudgments.otherCivilLiabilityPreserved = true := by
  decide

/-! ## 第 88 条：强令发放贷款、提供担保的责任与工作人员未予拒绝的责任 -/

theorem coercion_liability :
    moduleJudgments.coercionDiscipline = true ∧
    moduleJudgments.coercionCompensationOnLoss = true := by
  decide

theorem failure_to_refuse_liability :
    moduleJudgments.failureToRefuseDiscipline = true ∧
    moduleJudgments.failureToRefuseCompensation = true := by
  decide

/-! ## 第 89 条：任职资格取消、银行业禁业与罚款幅度（单位：分） -/

theorem qualification_sanctions_allowed :
    moduleJudgments.qualificationCancellationAllowed = true ∧
    moduleJudgments.bankingBanAllowed = true ∧
    moduleJudgments.lifetimeBanAllowed = true := by
  decide

theorem fine_range_iff (amount : Nat) :
    moduleJudgments.fineInRange amount = true ↔
      5_000_000 ≤ amount ∧ amount ≤ 50_000_000 := by
  simp [moduleJudgments]

theorem fine_range_boundary :
    moduleJudgments.fineInRange 5_000_000 = true ∧
    moduleJudgments.fineInRange 4_999_999 = false ∧
    moduleJudgments.fineInRange 50_000_000 = true ∧
    moduleJudgments.fineInRange 50_000_001 = false := by
  decide

theorem fine_range_nonempty :
    moduleJudgments.fineMinimum ≤ moduleJudgments.fineMaximum := by
  decide

theorem article89_warning_and_fine :
    moduleJudgments.warningAllowed = true ∧
    moduleJudgments.fineMinimum = 5_000_000 ∧
    moduleJudgments.fineMaximum = 50_000_000 := by
  decide

/-! ## 第 90 条：行政处罚的司法救济 -/

theorem judicial_review_available : moduleJudgments.judicialReviewAvailable = true := rfl

theorem judicial_review_plaintiffs :
    moduleJudgments.bankMaySue = true ∧
    moduleJudgments.staffMaySue = true := by
  decide

/-! ## 第 92 条：外资银行、中外合资商业银行、外国商业银行分行的适用 -/

theorem foreign_bank_type_count : moduleJudgments.foreignBankTypeCount = 3 := rfl

theorem foreign_bank_application :
    moduleJudgments.thisLawAppliesToForeignBanks = true ∧
    moduleJudgments.specialRulePrevails = true := by
  decide

/-! ## 第 93 条：城市、农村信用合作社的适用 -/

theorem credit_coop_type_count : moduleJudgments.creditCoopTypeCount = 2 := rfl

theorem credit_coop_listed_business_count : moduleJudgments.creditCoopListedBusinessCount = 3 := rfl

theorem credit_coop_application : moduleJudgments.thisLawAppliesToCreditCoops = true := rfl

/-! ## 第 94 条：邮政企业的适用 -/

theorem postal_enterprise_covered : moduleJudgments.postalEnterpriseCovered = true := rfl

theorem postal_business_application : moduleJudgments.thisLawAppliesToPostalBusiness = true := rfl

/-! ## 第 95 条：施行日期 -/

theorem effective_date_values :
    moduleJudgments.effectiveYear = 2015 ∧
    moduleJudgments.effectiveMonth = 10 ∧
    moduleJudgments.effectiveDay = 1 := by
  decide

theorem effective_date_code : moduleJudgments.effectiveDateCode = 20151001 := rfl

end CnLaw.Semantics.CommercialBankAccountability
