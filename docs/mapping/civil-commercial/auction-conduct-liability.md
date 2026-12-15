## 《拍卖法》拍卖当事人行为规则与法律责任（`CnLaw/Semantics/Economic/MarketRegulation/AuctionConductLiability.lean`）

依据 `corpus/auction_law.md` 第 21 至 24、30、31、37、39、40、60、62 至 65 条（2015-04-24 第二次修正）。身份保密、参与竞买、恶意串通、交付与移交等构成事实由外部查明，以三值事实输入；罚款以同类整数金额输入，按 100 倍比例不等式判定并含本数。行政机关裁量幅度、处罚程序与赔偿数额不在模型内。第 39 条再拍卖的操作口径、第 64、65 条比例换算的取整规则留待实施细则或司法解释填补。

| 条款与边界 | 可执行定义 | 全称定理 |
|---|---|---|
| 第 21 条：要求保密且拍卖人披露身份的，构成保密义务违反 | `confidentialityDuty`, `confidentialityBreach` | `confidentialityDuty_iff`, `confidentialityBreach_iff` |
| 第 22 条：拍卖人及其工作人员以竞买人身份参与或委托他人代为竞买，二者有一即落入禁止 | `auctioneerBidProhibition` | `auctioneerBidProhibition_iff` |
| 第 23 条：拍卖人在自己组织的拍卖活动中拍卖自有物品或财产权利 | `auctioneerSelfSale` | `auctioneerSelfSale_iff` |
| 第 24 条：成交后价款交付与标的移交两项义务，按约定成立，违反任一项即构成义务违反 | `priceHandoverDuty`, `itemHandoverDuty`, `auctioneerDutiesBreach` | `priceHandoverDuty_iff`, `itemHandoverDuty_iff`, `auctioneerDutiesBreach_iff` |
| 第 30 条：委托人参与竞买或委托他人代为竞买，二者有一即落入禁止 | `principalBidProhibition` | `principalBidProhibition_iff` |
| 第 31 条：约定由委托人移交的，须以约定与成交为前提，成交后未移交即违反 | `principalItemHandover` | `principalItemHandover_iff` |
| 第 37 条：恶意串通并损害他人利益 | `maliciousCollusion` | `maliciousCollusion_iff` |
| 第 39 条第 1 款：未按照约定支付价款构成违约；再行拍卖须以违约并经委托人同意为前提 | `buyerPaymentBreach`, `resalePermitted` | `buyerPaymentBreach_iff`, `resalePermitted_iff`, `resalePermitted_default` |
| 第 39 条第 2 款：原买受人支付第一次拍卖双方佣金，再拍卖价低于原价的补足差额；不低于时差额为零 | `resaleOriginalCommission`, `resaleShortfall`, `resaleLiability` | `resaleShortfall_lower`, `resaleShortfall_not_lower`, `resaleShortfall_eq`, `resaleShortfall_zero_iff`, `resaleShortfall_add`, `resaleShortfall_le_first`, `resaleLiability_lower`, `resaleLiability_not_lower`, `resaleShortfall_edges`, `resaleLiability_example` |
| 第 40 条第 1 款：未能按照约定取得标的的，可向拍卖人或委托人主张违约责任 | `deliveryFailure`, `deliveryClaim` | `deliveryFailure_iff`, `deliveryClaim_iff` |
| 第 40 条第 2 款：未按照约定受领标的的，应支付由此产生的保管费用 | `custodyFeeLiability` | `custodyFeeLiability_iff` |
| 第 60 条：未经许可从事拍卖业务的，取缔、没收违法所得，可处违法所得一倍以上五倍以下罚款（含本数） | `unlicensedOperation`, `confiscatedIllegalGain`, `penaltyRangeValid` | `unlicensedOperation_iff`, `confiscatedIllegalGain_eq`, `penaltyRange_valid_self`, `penaltyRange_valid_five`, `penaltyRange_edges`, `penaltyRange_zero` |
| 第 62 条：拍卖人违法参与竞买的，警告、可处佣金一倍至五倍罚款，情节严重的吊销营业执照 | `warningIssued`, `licenseRevocation`, `auctioneerBidFineValid`, `auctioneerBidProhibition` | `warningIssued_iff`, `licenseRevocation_iff`, `auctioneerBidFineValid_iff`, `auctioneerBidPenalty_requires_violation` |
| 第 63 条：拍卖人自拍自有物的，没收拍卖所得 | `proceedsConfiscated`, `auctioneerSelfSale` | `proceedsConfiscated_iff`, `proceedsConfiscated_requires_selfSale`, `proceedsConfiscated_selfSale_iff` |
| 第 64 条：委托人违法参与竞买的，可处成交价百分之三十以下罚款；最大整数罚款为成交价的 30% 向下取整 | `principalBidFineValid`, `principalBidFineMax` | `principalBidFineValid_iff`, `principalBidFineMax_valid`, `principalBidFineMax_succ_invalid`, `principalBidFine_zero_valid`, `principalBidFine_example`, `principalBidFineMax_example`, `principalBidPenalty_requires_violation` |
| 第 65 条：恶意串通致他人损害的拍卖无效；竞买人处最高应价 10% 至 30% 罚款，拍卖人处 10% 至 50% 罚款，形成不对称区间 | `collusionInvalid`, `collusionBidderFine`, `collusionAuctioneerFine` | `collusionInvalid_iff`, `collusionInvalid_harm`, `collusionBidderFine_iff`, `collusionAuctioneerFine_iff`, `collusionBidderFine_imp_auctioneerFine`, `collusionFine_common_lower`, `collusionAuctioneerFine_wider_example`, `collusionFine_edges` |
