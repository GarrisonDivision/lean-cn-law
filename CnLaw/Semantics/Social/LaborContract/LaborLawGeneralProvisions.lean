import CnLaw.Generated.Social.LaborLaw
import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 劳动法总则（第 1 至 9 条）— 适用范围、权利列举、工会与民主管理、行政主管

依据：`corpus/labor_law.md` 第 39 至 66 行（《中华人民共和国劳动法》第一章 总则，第 1 至 9 条；
2018 年 12 月 29 日修正文本）。骨架：`CnLaw.Generated.Social.LaborLaw.sec_1` … `sec_9`。

## 建模边界

**已建模为可判定判定式**

- 第 2 条：`EmployerKind × Tie → Scope`。两款的主体类型与关系类型各自构成闭合清单，
  因此「主体类型 × 关系类型」的十种组合可穷尽核对，并能定位两款文义之间的真空点。
- 第 3 条：八项权利的列举无重复、无缺项、恰为八项；第 1 款第八项「法律规定的其他劳动权利」
  是开放式兜底，故八项列举不构成封闭的权利集合；第 2 款四项义务与第 1 款权利不构成镜像对照。
- 第 7 条：「依法参加和组织工会」以法定程序为要件，三值判定；「参加」与「组织」是两项
  可分离的独立要件（存在一侧合法、另一侧不合法的状态）。
- 第 8 条：「形式 × 渠道」双要件；两种渠道择一即成，不可互推；「其他形式」使形式列举开放。
- 第 9 条：主管资格以「县级以上」为门槛（乡镇级不合格）；辖区为「全国」与「本行政区域」，
  地方辖区严格排外，故跨行政区域事务没有任何单一地方劳动行政部门具有主管资格。

**不建模（外部核定，不是本模块能判定的对象）**

- 第 2 条「形成劳动关系」「建立劳动合同关系」的事实认定：由劳动人事争议处理与司法认定核定。
  本模块只把「是否形成劳动关系/是否订立劳动合同」当作已给定的输入。
- 第 7 条「依法」的具体程序：由《工会法》及工会章程规定，属另一法源，本模块不推定其内容。
- 第 7 条第 2 款工会的代表与维护权：主体是工会本身而非劳动者，须先经外部认定工会身份。
- 第 9 条「主管」的排他性：本条只分配主管范围，未排除两级或多地共同管辖，协调由上位法与
  行政程序另定。本模块只证明「跨区事务无单一地方主管」，不推出「应由谁主管」。

**未建模（无可计算内容，逐条说明见文件末尾）**：第 1、4、5、6 条。

## 术语相对性声明

本模块中的「用人单位」「劳动者」「工会」「主管」仅按《劳动法》本章文义取义，不与《劳动合同法》
《工会法》《就业促进法》中的同名术语合并为单一全局类型。第 8 条正文不含「工会」二字，
与《工会法》第 6 条、第 20 条属不同法源，此处不作跨法结论。
-/

namespace CnLaw.Semantics.LaborLawGeneralProvisions

open CnLaw (Sec Status)

/-! ## 第 2 条 适用范围 -/

/-- 第 2 条列举的用人单位类型：第 1 款两类（企业、个体经济组织），
第 2 款三类（国家机关、事业组织、社会团体）。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive EmployerKind where
  | enterprise            -- 企业
  | individualEconomicOrg -- 个体经济组织
  | stateOrgan            -- 国家机关
  | publicInstitution     -- 事业组织
  | socialGroup           -- 社会团体
  deriving DecidableEq, Repr, Inhabited

/-- 第 2 条两款的关系要件：第 1 款要求「形成劳动关系」，第 2 款要求「建立劳动合同关系」。

这两种关系在原文中**不是互斥的**：第 16 条明定「劳动合同是劳动者与用人单位确立劳动
关系、明确双方权利和义务的协议」，订立劳动合同正是形成劳动关系的方式之一。因此本模型
必须能表示「既形成劳动关系又订立劳动合同」这一状态（`both`）；否则「企业 + 书面合同 +
劳动关系」无法作为独立输入，只能被压到某个单边构造子上，由此得到的「文义真空」是建模
产物而不是法条空白。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Tie where
  /-- 只形成劳动关系，未订立书面劳动合同。 -/
  | laborRelation
  /-- 只建立劳动合同关系而不同时形成劳动关系。此组合由第 16 条排除（订立合同即确立劳动
关系），保留该构造子只为完整表示判定输入，不代表一个可能成立的现实状态。 -/
  | laborContractOnly
  /-- 既形成劳动关系又建立劳动合同关系：第 16 条所说的常态。 -/
  | both
  deriving DecidableEq, Repr, Inhabited

/-- 该关系类型是否满足第 1 款「形成劳动关系」这一要件。 -/
@[legal_model]
def tieHasLaborRelation : Tie → Bool
  | .laborRelation => true
  | .laborContractOnly => false
  | .both => true

/-- 该关系类型是否满足第 2 款「建立劳动合同关系」这一要件。 -/
@[legal_model]
def tieHasLaborContract : Tie → Bool
  | .laborRelation => false
  | .laborContractOnly => true
  | .both => true

/-- 第 16 条与第 2 条要件之间的衔接：订立劳动合同即确立劳动关系，故同时满足「成立合同
要件」与「成立关系要件」。本定理供下文区分真文义空白与模型空集。 -/
theorem contract_implies_relation : tieHasLaborContract .both = true ∧
    tieHasLaborRelation .both = true :=
  ⟨rfl, rfl⟩

/-- 一个「主体 × 关系」组合，即第 2 条判定的输入。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Subject where
  employer : EmployerKind
  tie : Tie
  deriving DecidableEq, Repr

/-- 第 2 条的三种判定结果。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Scope where
  | appliesDirectly    -- 第 1 款：适用本法
  | appliesAsProvided  -- 第 2 款：依照本法执行
  | uncoveredByText    -- 两款文义均未涵盖（需外部解释或另循法源）
  deriving DecidableEq, Repr, Inhabited

/-- 是否属于第 1 款列举的两类用人单位。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def isEnterpriseSide : EmployerKind → Bool
  | .enterprise => true
  | .individualEconomicOrg => true
  | .stateOrgan => false
  | .publicInstitution => false
  | .socialGroup => false

/-- 第 2 条的适用范围判定。第 1 款要求企业侧主体 **且** 形成劳动关系；第 2 款要求非企业
侧主体 **且** 建立劳动合同关系。两要件由 `tieHasLaborRelation`／`tieHasLaborContract`
分别判定，故同时满足两者的关系类型（`both`）落入与其主体类型相应的那一款，不会被漏判。 -/
@[legal_model]
def scopeOf (s : Subject) : Scope :=
  if tieHasLaborRelation s.tie && (isEnterpriseSide s.employer = true) then
    Scope.appliesDirectly
  else if tieHasLaborContract s.tie && (isEnterpriseSide s.employer = false) then
    Scope.appliesAsProvided
  else
    Scope.uncoveredByText

/-- 第 2 条第 1 款的等价条件：直接适用本法 ⟺ 主体属企业或个体经济组织，且已形成劳动关系。
边界：主体属第 2 款三类时不适用本款，即使形成了劳动关系。 -/
theorem direct_applies_iff (s : Subject) :
    scopeOf s = Scope.appliesDirectly ↔
      (s.employer = EmployerKind.enterprise ∨ s.employer = EmployerKind.individualEconomicOrg) ∧
      tieHasLaborRelation s.tie = true := by
  obtain ⟨e, t⟩ := s
  cases e <;> cases t <;> decide

/-- 第 2 条第 2 款的等价条件：依照本法执行 ⟺ 主体属国家机关、事业组织或社会团体，
且已建立劳动合同关系。边界：三类主体仅形成劳动关系而未订立劳动合同时不落入本款。 -/
theorem as_provided_iff (s : Subject) :
    scopeOf s = Scope.appliesAsProvided ↔
      (s.employer = EmployerKind.stateOrgan ∨ s.employer = EmployerKind.publicInstitution ∨
        s.employer = EmployerKind.socialGroup) ∧
      tieHasLaborContract s.tie = true := by
  obtain ⟨e, t⟩ := s
  cases e <;> cases t <;> decide

/-- **第 16 条与第 2 条第 1 款的衔接**：企业与劳动者订立书面劳动合同的（`both`），即形成
劳动关系，直接适用本法。这是最常见的用工形态，在本模型中是一个可表示的输入，不落入任何
「文义真空」——早先把该形态压进 `laborContractOnly` 而误判为未涵盖，此处已纠正。 -/
theorem enterprise_with_contract_applies_directly :
    scopeOf ⟨EmployerKind.enterprise, Tie.both⟩ = Scope.appliesDirectly := by
  decide

/-- 「只订立劳动合同而不同时形成劳动关系」这一组合没有落入任何一款的适用范围，但**它不是
法条空白**：第 16 条明定劳动合同即是确立劳动关系的协议，故该状态本身不成立。本定理记录
的是模型对该空集的分类结果，用以说明 `Tie.laborContractOnly` 的边界，不作为文义真空的
立法缺陷证据。 -/
theorem contract_only_is_excluded_by_art16 :
    scopeOf ⟨EmployerKind.enterprise, Tie.laborContractOnly⟩ = Scope.uncoveredByText := by
  decide

/-- 反例：国家机关与劳动者形成劳动关系但未订立劳动合同的，第 1 款主体清单不含国家机关，
第 2 款要求「建立劳动合同关系」，故该组合同样落在两款文义之外。

这一处是**真正的**解释起点：第 2 款是否要求书面合同（还是只要用工即可「依照本法执行」），
条文未明。与上文 `contract_only_is_excluded_by_art16` 的模型空集不同，此处没有第 16 条那样
的排除规则可以援引。 -/
theorem state_organ_relation_without_contract_uncovered :
    scopeOf ⟨EmployerKind.stateOrgan, Tie.laborRelation⟩ = Scope.uncoveredByText := by
  decide

/-- 十五种「主体 × 关系」组合的穷尽核对：五类主体 × 三种关系类型。 -/
@[legal_model]
def allSubjects : List Subject :=
  [⟨EmployerKind.enterprise, Tie.laborRelation⟩,
   ⟨EmployerKind.enterprise, Tie.laborContractOnly⟩,
   ⟨EmployerKind.enterprise, Tie.both⟩,
   ⟨EmployerKind.individualEconomicOrg, Tie.laborRelation⟩,
   ⟨EmployerKind.individualEconomicOrg, Tie.laborContractOnly⟩,
   ⟨EmployerKind.individualEconomicOrg, Tie.both⟩,
   ⟨EmployerKind.stateOrgan, Tie.laborRelation⟩,
   ⟨EmployerKind.stateOrgan, Tie.laborContractOnly⟩,
   ⟨EmployerKind.stateOrgan, Tie.both⟩,
   ⟨EmployerKind.publicInstitution, Tie.laborRelation⟩,
   ⟨EmployerKind.publicInstitution, Tie.laborContractOnly⟩,
   ⟨EmployerKind.publicInstitution, Tie.both⟩,
   ⟨EmployerKind.socialGroup, Tie.laborRelation⟩,
   ⟨EmployerKind.socialGroup, Tie.laborContractOnly⟩,
   ⟨EmployerKind.socialGroup, Tie.both⟩]

/-- 穷尽性与计数：五类主体 × 三种关系类型共十五种组合。其中直接适用四种（两类企业侧主体 ×
两种满足「形成劳动关系」的关系类型），依照执行六种（三类非企业侧主体 × 两种满足「建立劳动
合同关系」的关系类型），其余五种不落入任何一款的适用范围。

这五种里，两种是「企业侧 + 只订立合同」——由第 16 条排除，属模型空集而非法条空白；三种是
「非企业侧 + 只形成劳动关系、未订立合同」——第 2 款要求「建立劳动合同关系」，故这些组合
确实落在两款文义之外，属于真正的解释起点。

边界：四加六加五等于十五，恰为组合总数；不存在同时落入两款的组合（`both` 由主体类型决定
落在哪一款，不被重复计入）。 -/
theorem scope_partition_counts :
    allSubjects.length = 15 ∧
    (allSubjects.filter (fun s => scopeOf s == Scope.appliesDirectly)).length = 4 ∧
    (allSubjects.filter (fun s => scopeOf s == Scope.appliesAsProvided)).length = 6 ∧
    (allSubjects.filter (fun s => scopeOf s == Scope.uncoveredByText)).length = 5 := by
  decide

/-! ## 第 3 条 劳动者的权利与义务 -/

/-- 第 3 条第 1 款列举的八项权利，顺序照录原文。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive LaborRight where
  | equalEmploymentAndOccupationChoice -- 平等就业和选择职业的权利
  | remuneration                      -- 取得劳动报酬的权利
  | restAndLeave                      -- 休息休假的权利
  | occupationalSafetyAndHealth       -- 获得劳动安全卫生保护的权利
  | vocationalTraining                -- 接受职业技能培训的权利
  | socialInsuranceAndWelfare         -- 享受社会保险和福利的权利
  | laborDisputeRemedy                -- 提请劳动争议处理的权利
  | otherRightsProvidedByLaw          -- 法律规定的其他劳动权利（兜底项）
  deriving DecidableEq, Repr, Inhabited

/-- 第 3 条第 2 款列举的四项义务。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive LaborDuty where
  | completeWorkTasks                        -- 完成劳动任务
  | improveSkills                            -- 提高职业技能
  | followSafetyAndHealthRules               -- 执行劳动安全卫生规程
  | observeDisciplineAndProfessionalEthics   -- 遵守劳动纪律和职业道德
  deriving DecidableEq, Repr, Inhabited

/-- 八项权利的列举序号，用于核对无重复、无缺项。 -/
@[legal_model]
def rightIndex : LaborRight → Nat
  | .equalEmploymentAndOccupationChoice => 0
  | .remuneration => 1
  | .restAndLeave => 2
  | .occupationalSafetyAndHealth => 3
  | .vocationalTraining => 4
  | .socialInsuranceAndWelfare => 5
  | .laborDisputeRemedy => 6
  | .otherRightsProvidedByLaw => 7

@[legal_model]
def allRights : List LaborRight :=
  [.equalEmploymentAndOccupationChoice, .remuneration, .restAndLeave,
   .occupationalSafetyAndHealth, .vocationalTraining, .socialInsuranceAndWelfare,
   .laborDisputeRemedy, .otherRightsProvidedByLaw]

/-- 列举无重复：八项权利的序号两两不同，任两项不会被合并为同一项。
边界：若把「休息休假」与「社会保险和福利」写成同号，本定理即失败。 -/
theorem rightIndex_injective {a b : LaborRight} (h : rightIndex a = rightIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- 序号上界：每一项权利的序号都小于八，故第 1 款只有八项，不存在第九项被静默纳入。 -/
theorem rightIndex_lt_eight (r : LaborRight) : rightIndex r < 8 := by
  cases r <;> decide

/-- 无缺项：序号 0 至 7 每一个都在列举中出现，故八项权利的列举是连续的、没有空位。 -/
theorem rights_cover_all_indices :
    (List.range 8).all (fun i => allRights.any (fun r => rightIndex r == i)) = true := by
  decide

/-- 基数：第 1 款恰列八项，且列举本身无重复项。 -/
theorem rights_cardinality : allRights.length = 8 ∧ allRights.Nodup := by
  decide

/-- 第 3 条第 1 款第八项是开放式兜底，故八项列举不构成封闭的权利集合：
总存在一项未被前七项涵盖的权利主张。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem enumerated_rights_not_closed :
    ¬ ∀ c : LaborRight, c = LaborRight.equalEmploymentAndOccupationChoice ∨
        c = LaborRight.remuneration ∨ c = LaborRight.restAndLeave ∨
        c = LaborRight.occupationalSafetyAndHealth ∨ c = LaborRight.vocationalTraining ∨
        c = LaborRight.socialInsuranceAndWelfare ∨ c = LaborRight.laborDisputeRemedy := by
  intro h
  have := h LaborRight.otherRightsProvidedByLaw
  rcases this with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1

/-- 义务项与权利项的对应关系，仅记录文义上可直接对读的两组：
「提高职业技能」对应「接受职业技能培训」，「执行劳动安全卫生规程」对应「获得劳动安全卫生保护」。
其余两项义务没有权利镜像。 -/
@[legal_model]
def dutyMirror : LaborDuty → Option LaborRight
  | .improveSkills => some LaborRight.vocationalTraining
  | .followSafetyAndHealthRules => some LaborRight.occupationalSafetyAndHealth
  | .completeWorkTasks => none
  | .observeDisciplineAndProfessionalEthics => none

/-- 第 3 条第 2 款与第 1 款不构成镜像对照：两项义务无权利镜像，且「取得劳动报酬的权利」
没有任何义务项与之对应。边界：这属于两款列举范围的差异，不推定为立法缺陷。 -/
theorem duties_not_mirroring_rights :
    dutyMirror LaborDuty.completeWorkTasks = none ∧
    dutyMirror LaborDuty.observeDisciplineAndProfessionalEthics = none ∧
    dutyMirror LaborDuty.improveSkills = some LaborRight.vocationalTraining ∧
    (∀ d : LaborDuty, dutyMirror d ≠ some LaborRight.remuneration) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro d
  cases d <;> decide

/-- 权利项数与义务项数对照：权利八项、义务四项。两者数量不等本身不是缺陷，
此处只作为列举范围的客观记录，防止把不对称解读为立法遗漏。 -/
theorem rights_and_duties_counts : (allRights.length, [LaborDuty.completeWorkTasks,
    LaborDuty.improveSkills, LaborDuty.followSafetyAndHealthRules,
    LaborDuty.observeDisciplineAndProfessionalEthics].length) = (8, 4) := by
  decide

/-! ## 第 7 条 参加和组织工会 -/

/-- 第 7 条第 1 款赋予的两项权利。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive UnionEntitlement where
  | participate -- 参加工会
  | organize    -- 组织工会
  deriving DecidableEq, Repr, Inhabited

/-- 第 7 条对单项权利的三值判定。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive UnionRuling where
  | protectedByArt7       -- 依法行使，受第 7 条第 1 款保护
  | notProtectedByArt7    -- 未依法定程序，不在「依法」范围内
  | procedureUndetermined -- 法定程序是否满足未经核定
  deriving DecidableEq, Repr, Inhabited

/-- 单项权利的判定：法定程序是「依法」的构成要件，未满足即不受保护，未知则不推定。 -/
@[legal_model]
def ruleUnionEntitlement : Option Bool → UnionRuling
  | some true => UnionRuling.protectedByArt7
  | some false => UnionRuling.notProtectedByArt7
  | none => UnionRuling.procedureUndetermined

/-- 「参加」与「组织」是两项独立要件，故判定按项分别进行。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure UnionExercise where
  participateLawful : Option Bool -- 参加工会是否依法定程序
  organizeLawful : Option Bool    -- 组织工会是否依法定程序
  deriving DecidableEq, Repr

@[legal_model]
def ruleUnion (h : UnionExercise) (e : UnionEntitlement) : UnionRuling :=
  match e with
  | .participate => ruleUnionEntitlement h.participateLawful
  | .organize => ruleUnionEntitlement h.organizeLawful

/-- 受第 7 条第 1 款保护的必要条件：法定程序已满足。边界：程序未核定或未满足时都不成立，
「有权」不等于「无须程序」。 -/
theorem protected_requires_lawful_procedure (h : UnionExercise) (e : UnionEntitlement)
    (hp : ruleUnion h e = UnionRuling.protectedByArt7) :
    (e = UnionEntitlement.participate ∧ h.participateLawful = some true) ∨
      (e = UnionEntitlement.organize ∧ h.organizeLawful = some true) := by
  obtain ⟨p, o⟩ := h
  cases e
  · left
    refine ⟨rfl, ?_⟩
    cases p with
    | none => simp [ruleUnion, ruleUnionEntitlement] at hp
    | some v => cases v <;> simp_all [ruleUnion, ruleUnionEntitlement]
  · right
    refine ⟨rfl, ?_⟩
    cases o with
    | none => simp [ruleUnion, ruleUnionEntitlement] at hp
    | some v => cases v <;> simp_all [ruleUnion, ruleUnionEntitlement]

/-- 反例：未依法定程序参加工会的，不在第 7 条第 1 款「依法参加」的范围内。 -/
theorem unlawful_participation_not_protected :
    ruleUnionEntitlement (some false) = UnionRuling.notProtectedByArt7 := by
  decide

/-- 程序状态未知时既不推定受保护、也不推定违法：第 7 条只保护「依法」的行使，
程序是否合法属外部核定（《工会法》与工会章程）。 -/
theorem undetermined_procedure_withholds :
    ruleUnionEntitlement none = UnionRuling.procedureUndetermined ∧
    ruleUnionEntitlement none ≠ UnionRuling.protectedByArt7 ∧
    ruleUnionEntitlement none ≠ UnionRuling.notProtectedByArt7 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- 「参加」与「组织」两项要件可分离：既存在参加合法而组织不合法的状态，也存在相反状态。
故二者不能被合并为同一要件，也不能由其一推定另一。 -/
theorem participation_and_organization_separable :
    (∃ h : UnionExercise,
        ruleUnion h .participate = UnionRuling.protectedByArt7 ∧
        ruleUnion h .organize = UnionRuling.notProtectedByArt7) ∧
    (∃ h : UnionExercise,
        ruleUnion h .participate = UnionRuling.notProtectedByArt7 ∧
        ruleUnion h .organize = UnionRuling.protectedByArt7) := by
  refine ⟨⟨⟨some true, some false⟩, by decide, by decide⟩,
          ⟨⟨some false, some true⟩, by decide, by decide⟩⟩

/-! ## 第 8 条 民主管理与平等协商 -/

/-- 第 8 条列举的参与形式。第三项「其他形式」是开放式兜底。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive VoiceForm where
  | staffAssembly      -- 职工大会
  | staffCongress      -- 职工代表大会
  | otherForm (label : String) -- 其他形式
  deriving DecidableEq, Repr, Inhabited

/-- 第 8 条列举的两个渠道，原文以「或者」连接。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive VoiceChannel where
  | democraticManagement -- 参与民主管理
  | equalConsultation    -- 就保护劳动者合法权益与用人单位平等协商
  deriving DecidableEq, Repr, Inhabited

/-- 一次参与行为：形式与渠道各自可缺省。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Participation where
  form : Option VoiceForm
  channel : Option VoiceChannel
  deriving DecidableEq, Repr

/-- 第 8 条的双要件判定：须有形式（职工大会、职工代表大会或其他形式）且须进入两个渠道之一。
形式的具体合法性（例如职工代表的产生办法）属外部核定，不在本函数内。 -/
@[legal_model]
def inArt8Scope (p : Participation) : Bool :=
  p.form.isSome && p.channel.isSome

/-- 第 8 条的等价条件：落入本条射程 ⟺ 既有形式又进入渠道之一。
边界：开了职工大会却未进入任何渠道的，不构成本条所定权利的行使。 -/
theorem art8_scope_iff (p : Participation) :
    inArt8Scope p = true ↔ p.form.isSome = true ∧ p.channel.isSome = true := by
  obtain ⟨f, c⟩ := p
  cases f <;> cases c <;> simp [inArt8Scope]

/-- 反例：仅有形式而没有任何渠道出口的，不落入第 8 条。 -/
theorem form_without_channel_out_of_scope :
    inArt8Scope ⟨some VoiceForm.staffCongress, none⟩ = false := by
  decide

/-- 反例：仅有渠道意向而没有任何形式的，同样不落入第 8 条。 -/
theorem channel_without_form_out_of_scope :
    inArt8Scope ⟨none, some VoiceChannel.equalConsultation⟩ = false := by
  decide

/-- 两个渠道以「或者」连接，互不蕴含：存在参与民主管理但未进行平等协商的状态，
故完成其一不能推出另一已完成。 -/
theorem channels_do_not_imply_each_other :
    (∃ p : Participation,
        inArt8Scope p = true ∧ p.channel = some VoiceChannel.democraticManagement ∧
        p.channel ≠ some VoiceChannel.equalConsultation) ∧
    (∃ p : Participation,
        inArt8Scope p = true ∧ p.channel = some VoiceChannel.equalConsultation ∧
        p.channel ≠ some VoiceChannel.democraticManagement) := by
  refine ⟨⟨⟨some VoiceForm.staffAssembly, some VoiceChannel.democraticManagement⟩,
            by decide, by decide, by decide⟩,
          ⟨⟨some (VoiceForm.otherForm "集体协商会议"), some VoiceChannel.equalConsultation⟩,
            by decide, by decide, by decide⟩⟩

/-- 「其他形式」是开放式兜底：任何未被职工大会、职工代表大会涵盖的形式，只要进入渠道之一，
仍落入第 8 条。故不能据前两项形式作封闭列举而否认其他形式。 -/
theorem other_form_stays_in_scope (label : String) (c : VoiceChannel) :
    inArt8Scope ⟨some (VoiceForm.otherForm label), some c⟩ = true := by
  cases c <;> simp [inArt8Scope]

/-! ## 第 9 条 行政主管 -/

/-- 第 9 条涉及的劳动行政主管机关层级。第 2 款限于「县级以上」，故乡镇级另列。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive AdminOrgan where
  | stateCouncilLaborDept -- 国务院劳动行政部门（第 1 款）
  | provinceLaborDept     -- 省级
  | cityLaborDept         -- 设区的市级
  | countyLaborDept       -- 县级
  | townshipLaborDept     -- 乡镇级（不在「县级以上」之内）
  deriving DecidableEq, Repr, Inhabited

/-- 第 9 条的主管资格：「县级以上」为门槛。 -/
@[legal_model]
def competentUnderArt9 : AdminOrgan → Bool
  | .stateCouncilLaborDept => true
  | .provinceLaborDept => true
  | .cityLaborDept => true
  | .countyLaborDept => true
  | .townshipLaborDept => false

@[legal_model]
def allOrgans : List AdminOrgan :=
  [.stateCouncilLaborDept, .provinceLaborDept, .cityLaborDept, .countyLaborDept,
   .townshipLaborDept]

/-- 门槛的等价条件：有主管资格 ⟺ 不是乡镇级。边界：县级合格，乡镇级不合格，界线落在「县」。 -/
theorem competent_iff_not_township (o : AdminOrgan) :
    competentUnderArt9 o = true ↔ o ≠ AdminOrgan.townshipLaborDept := by
  cases o <;> decide

/-- 反例：乡镇级人民政府的劳动行政部门不属「县级以上」，故不是第 9 条第 2 款的主管主体。 -/
theorem township_not_competent : competentUnderArt9 AdminOrgan.townshipLaborDept = false := by
  decide

/-- 穷尽计数：五个层级中四个具备主管资格，仅乡镇级不具备。 -/
theorem competent_organ_count :
    allOrgans.length = 5 ∧ (allOrgans.filter competentUnderArt9).length = 4 := by
  decide

/-- 行政区域以小整数代号表示；本模块只用它判定「是否在同一行政区域内」。 -/
@[legal_model]
abbrev Region := Nat

/-- 一项劳动事务涉及的区域集合。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Matter where
  involved : List Region
  deriving DecidableEq, Repr

/-- 第 9 条第 1 款的辖区：全国，不设区域限制。 -/
@[legal_auxiliary "判定辅助函数，承载条文合规判据"]
def nationalCovers (_ : Matter) : Bool := true

/-- 第 9 条第 2 款的辖区：「本行政区域」内的区域才被覆盖。 -/
@[legal_model]
def localCovers (area : Region) (m : Matter) : Bool :=
  m.involved.all (fun r => decide (r = area))

/-- 本行政区域的排外性：区域外的事务不被该地方机关覆盖。 -/
theorem local_excludes_outside (area r : Region) (h : r ≠ area) :
    localCovers area ⟨[r]⟩ = false := by
  unfold localCovers
  simp only [List.all_cons, List.all_nil]
  have : decide (r = area) = false := by
    rw [decide_eq_false_iff_not]
    exact h
  simp only [this, Bool.false_and]

/-- 跨行政区域事务：涉及两个不同区域的事务，没有任何单一地方辖区能够覆盖。
边界：本定理只说明「无单一地方主管」，不说明应由哪一级主管，协调由上位法另定。 -/
theorem cross_region_no_single_local (area : Region) :
    localCovers area ⟨[0, 1]⟩ = false := by
  by_cases h0 : area = 0
  · rw [h0]; decide
  · by_cases h1 : area = 1
    · rw [h1]; decide
    · unfold localCovers
      have e0 : decide ((0 : Region) = area) = false := by
        rw [decide_eq_false_iff_not]; exact fun h => h0 h.symm
      have e1 : decide ((1 : Region) = area) = false := by
        rw [decide_eq_false_iff_not]; exact fun h => h1 h.symm
      simp only [List.all_cons, List.all_nil, e0, e1, Bool.false_and]

/-- 主管资格的综合判定：层级须合格，且辖区须覆盖该事务。 -/
@[legal_model]
def hasCompetence (o : AdminOrgan) (area : Region) (m : Matter) : Bool :=
  competentUnderArt9 o &&
    (match o with
     | .stateCouncilLaborDept => nationalCovers m
     | _ => localCovers area m)

/-- 跨行政区域事务只有国务院劳动行政部门具备主管资格，四个地方层级全部不具备。
这与第 9 条只按「全国/本行政区域」划分辖区、未设跨区协调机制相对应。 -/
theorem cross_region_competence_only_state_council (area : Region) :
    hasCompetence .stateCouncilLaborDept area ⟨[0, 1]⟩ = true ∧
    hasCompetence .provinceLaborDept area ⟨[0, 1]⟩ = false ∧
    hasCompetence .cityLaborDept area ⟨[0, 1]⟩ = false ∧
    hasCompetence .countyLaborDept area ⟨[0, 1]⟩ = false ∧
    hasCompetence .townshipLaborDept area ⟨[0, 1]⟩ = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hasCompetence, competentUnderArt9, nationalCovers, cross_region_no_single_local area]

/-! ## 未建模条款及其不可计算原因

以下四条的规范内容不产生可判定的构成要件，硬凑定理只会得到丐题，故逐条说明原因。

**第 1 条（立法目的）**：本条宣示立法目的（保护劳动者合法权益、调整劳动关系、建立和维护
劳动制度、促进经济发展和社会进步）与合宪性依据。目的条款不是构成要件，不指向任何主体行为的
合法/违法判定；它只在解释具体条文时作为目的论解释的指引，属法学解释作业而非形式化判定对象。
本模块不据本条推出任何权利或义务。

**第 4 条（用人单位规章制度）**：「依法建立和完善规章制度」在文义上要求规章制度的建立程序
与内容合法性，「保障劳动者享有劳动权利和履行劳动义务」是对规章制度功能的描述。本条不设门槛值、
不设期限、不设数量，且「依法」指向《劳动合同法》第 4 条等另一法源的公示与协商程序，
其合法性判断需要外部法源与具体规章制度文本，本模块不掌握后者的语义，故不建模。
相关可计算内容（规章制度对劳动者的效力）属《劳动合同法》第 4 条、第 80 条的建模范围。

**第 5 条（国家措施）**：本条列举国家采取的措施（促进劳动就业、发展职业教育、制定劳动标准、
调节社会收入、完善社会保险、协调劳动关系、逐步提高生活水平），主体是国家，
谓语是「采取」「促进」「发展」「制定」「调节」「完善」「协调」「提高」。这些均非构成要件，
也没有可核对的数值门槛；「逐步提高」更明确排斥固定阈值。任何形式化都将退化为重述原文。

**第 6 条（提倡、鼓励、表彰）**：本条的三类动作是「提倡」（参加社会义务劳动、开展劳动竞赛和
合理化建议活动）、「鼓励和保护」（科学研究、技术革新、发明创造）、「表彰和奖励」（劳动模范和
先进工作者）。提倡与鼓励不产生权利义务；表彰奖励的评定标准由《国家功勋荣誉表彰条例》等
另一法源规定，本模块不掌握其评审要件。故不建模。

**第 7 条第 2 款、第 9 条的剩余部分**：第 7 条第 2 款的主体是工会（代表和维护劳动者合法权益、
依法独立自主开展活动），须先经外部认定工会身份，本模块只把「参加/组织」的权利侧入模；
第 9 条未规定主管争议的解决程序与两级共管时的优先顺序，本模块只证「跨区无单一地方主管」，
不推定应由谁主管。
-/

/-! ## 骨架锚点 -/

/-- 建模对象与语料骨架的一致性锚点：第 2、3、7、8、9 条的条号与款数。
边界：第 2 条两款、第 3 条两款、第 7 条两款、第 8 条一款、第 9 条两款；
若骨架重建后款数变化，本定理即失败，提示需重新核对语料。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem skeleton_anchor :
    (CnLaw.Generated.LaborLaw.sec_2 : Sec).articleNo = 2 ∧
    CnLaw.Generated.LaborLaw.sec_2.subs.length = 2 ∧
    CnLaw.Generated.LaborLaw.sec_3.subs.length = 2 ∧
    CnLaw.Generated.LaborLaw.sec_7.subs.length = 2 ∧
    CnLaw.Generated.LaborLaw.sec_8.subs.length = 1 ∧
    CnLaw.Generated.LaborLaw.sec_9.subs.length = 2 ∧
    CnLaw.Generated.LaborLaw.sec_9.status = Status.inForce := by
  decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_010", "2018-12-29", ⟨3, 0⟩, "1"⟩
  quotation := "劳动者享有平等就业和选择职业的权利、取得劳动报酬的权利、休息休假的权利、获得劳动安全卫生保护的权利、接受职业技能培训的权利、享受社会保险和福利的权利、提请劳动争议处理的权利以及法律规定的其他劳动权利。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。
`Region` 是表示层类型别名（`Nat`），不是可入模型值的判断，其法律关联由
`localCovers`、`hasCompetence` 等判断的签名承载。 -/
@[legal_model] def moduleJudgments := (allOrgans, allRights, allSubjects, competentUnderArt9, dutyMirror, hasCompetence, inArt8Scope, localCovers, rightIndex, ruleUnion, ruleUnionEntitlement, scopeOf, tieHasLaborContract, tieHasLaborRelation)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按第 1 至 9 条核对劳动者权利与用人单位义务的主体归属"
      scopeNote := "第 3 条列举七项具体权利并以「法律规定的其他劳动权利」收尾，第 8 条列举义务主体为用人单位"
      assumptions := ["权利种类与义务主体的对应关系由条文列举直接给出"]
      externalFacts := ["具体职业、行业与用人单位的组织结构"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.LaborLawGeneralProvisions
