import CnLaw.Semantics.CivilCommercial.ForeignRelated.GeneralProvisions

/-! # 涉外民事关系法律适用法一般规定的法源绑定与第 10 条分支回归

核对每项判断实际绑定的主法源为该条同法同版原文，并覆盖第 10 条两条真实分支。
若将任一来源误换为第 2 条，相应来源等式或 `by decide` 不成立，本测试即编译失败。
-/

namespace CnLaw.Semantics.CivilCommercial.ForeignRelated.GeneralProvisions

open CnLaw CnLaw.LawSource CnLaw.LegalModel

-- 第 2 至 9 条：逐项主法源与该条精确原文对象一致。
example : applicableLaw.reading.source = article2Text := rfl
example : expressChoice.reading.source = article3Text := rfl
example : mandatoryOverride.reading.source = article4Text := rfl
example : publicOrderOverride.reading.source = article5Text := rfl
example : multiRegionLaw.reading.source = article6Text := rfl
example : limitationLaw.reading.source = article7Text := rfl
example : characterizationLaw.reading.source = article8Text := rfl
example : excludeRenvoi.reading.source = article9Text := rfl

-- 第 10 条：提供义务只绑定第一款；查明与法律后果绑定全条并关联第二款。
example : partyProvisionDuty.reading.source = article10Paragraph1Text := rfl
example : lawAfterAscertainment.reading.source = article10Text := rfl
example : lawAfterAscertainment.reading.supporting.map (·.source) = [article10Paragraph2Text] := rfl
example : lawAfterAscertainment.reading.source ≠ article2Text := by decide
example : partyProvisionDuty.reading.source ≠ article2Text := by decide
example : article10Text.provision.article = ArticleId.ordinary 10 := rfl
example : article10Paragraph1Text.provision.paragraph = "1" := rfl
example : article10Paragraph2Text.provision.paragraph = "2" := rfl
example : article10Paragraph1Text.quotation = "涉外民事关系适用的外国法律，由人民法院、仲裁机构或者行政机关查明。当事人选择适用外国法律的，应当提供该国法律。" := rfl
example : article10Paragraph2Text.quotation = "不能查明外国法律或者该国法律没有规定的，适用中华人民共和国法律。" := rfl

-- 第 10 条判断的两条真实分支均可走通且取值可区分。
example : lawAfterAscertainment.expected true true (some "外国法") (some "中国法") = some "外国法" := rfl
example : lawAfterAscertainment.expected false true (some "外国法") (some "中国法") = some "中国法" := rfl
example : lawAfterAscertainment.expected true false (some "外国法") (some "中国法") = some "中国法" := rfl
example : lawAfterAscertainment.expected false false (some "外国法") (some "中国法") = some "中国法" := rfl
example : lawAfterAscertainment.expected true true (some "外国法") (some "中国法") ≠
    lawAfterAscertainment.expected false true (some "外国法") (some "中国法") := by decide

-- 提供义务由当事人选择触发，不把未选择者也纳入义务。
example : partyProvisionDuty.expected true = true := rfl
example : partyProvisionDuty.expected false = false := rfl

-- 第 51 条：两项判断均绑定第 51 条，原一致时保留外部既定结果的对照继续成立。
example : laterLawOverride.reading.source = article51Text := rfl
example : laterLawPriority.reading.source = article51Text := rfl
example : laterLawPriority.reading.source ≠ article2Text := by decide
example : laterLawPriority.expected false (some "本法") (some "旧法") = some "旧法" := rfl
example : laterLawPriority.expected false (some "本法") (some "本法") = some "本法" := rfl
example : laterLawPriority.expected false (some "本法") none = none := rfl

-- 模块内公开的来源自检定理可直接调用。
example : lawAfterAscertainment.reading.source = article10Text ∧
    lawAfterAscertainment.reading.source ≠ article2Text :=
  lawAfterAscertainment_source_not_article2

end CnLaw.Semantics.CivilCommercial.ForeignRelated.GeneralProvisions
