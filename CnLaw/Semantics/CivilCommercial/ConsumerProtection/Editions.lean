import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 消费者权益保护法版本的统一身份

本文件提供《中华人民共和国消费者权益保护法》2013 年修正版的统一版本身份与
集中法源家族，供各专题模型通过 `fromFamily` 绑定，不各自复制版别字面量。

2013-10-25 第二次修正，2014-03-15 施行（cn_03_006）。
-/

namespace CnLaw.Semantics.ConsumerProtection.Editions

inductive Revision where | v2013 deriving DecidableEq
@[legal_auxiliary "全国目录固定正文及本次修正版的施行起点，个案适用另查"]
def edition : Edition.Version :=
  ⟨"cn_03_006", "lexifina/china-law@8cfb75cf/法律/消费者权益保护法",
   "695d56db50e4d60c3d6e7e5be205543318f1e389da22b7f19155f0d88bba7581", 20140315, none⟩

@[legal_edition_family] def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨edition.instrument, "2013-10-25"⟩
  ⟨r.instrument, [(.v2013, ⟨r, "中华人民共和国消费者权益保护法"⟩)], by decide, by decide,
   by decide, by decide, [(.v2013, ⟨r, edition⟩)]⟩

end CnLaw.Semantics.ConsumerProtection.Editions