import CnLaw.Generated.Social.LaborContractLaw
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.LaborDisputeInterp1
import CnLaw.Generated.Social.TradeUnionLaw
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Labor Contract Law (2012 amendment), arts. 39, 40 and 43, and SPC Labor
Dispute Interpretation (I) (effective 2021-01-01), art. 47. Only the worker's
damages claim based on omission of prior union notice is assessed.

The same duty to notify the union before a unilateral termination also appears
in Trade Union Law (2021 amendment) art. 22(2); that provision is the older
source of the duty, while Labor Contract Law art. 43 restates it. This module
records both source locations and models the Labor Contract Law side only, since
that is the provision the damages rules attach to. -/

namespace CnLaw.Semantics.UnionNoticeCure

@[legal_auxiliary "法条门槛或计量单位的直接取值"]
private def source (s : Sec) : Option TextPosition :=
  TextPosition.ofPath? Generated.corpusDigest? s [1]

open Generated.LaborContractLaw in
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem source_locations_exist :
    (source sec_39).isSome ∧ (source sec_40).isSome ∧ (source sec_43).isSome ∧
    (source Generated.LaborDisputeInterp1.sec_47).isSome := by decide

/-- The same duty is also stated in Trade Union Law art. 22(2); both source
locations must resolve, since the duty has two statutory bases. -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem trade_union_source_location_exists :
    (source Generated.TradeUnionLaw.sec_22).isSome := by decide

/-- Compliance is verified externally, including notice to the worker or
pay in lieu where required by article 40. -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Basis where
  | art39 | art40 | neither
  deriving DecidableEq, Repr

@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Facts where
  hasUnion : Option Bool
  basis : Option Basis
  priorNotice : Option Bool
  claimsDamagesForOmission : Option Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Outcome where
  | pending | outsideScope | support | preSuitException
  deriving DecidableEq, Repr

/-- Use a common chronological scale with zero as a valid origin.
Only enter the first effective completion. If the order within a day is
unknown, use unknown, never equal instants. Absent requires verified absence. -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive Cure where
  | unknown
  | absent
  | completed (atTime : Nat)
  deriving DecidableEq, Repr

@[legal_model]
def timing : Option Nat → Cure → Outcome
  | none, _ | _, .unknown => .pending
  | some _, .absent => .support
  | some filed, .completed t => if t < filed then .preSuitException else .support

/-- Missing scope evidence takes priority. Timing matters only in scope. -/
@[legal_model]
def assess (f : Facts) (filed : Option Nat) (c : Cure) : Outcome :=
  match f.hasUnion, f.basis, f.priorNotice, f.claimsDamagesForOmission with
  | some true, some .art39, some false, some true
  | some true, some .art40, some false, some true => timing filed c
  | some _, some _, some _, some _ => .outsideScope
  | _, _, _, _ => .pending

@[legal_model]
def eligible (f : Facts) : Prop :=
  f.hasUnion = some true ∧ (f.basis = some .art39 ∨ f.basis = some .art40) ∧
  f.priorNotice = some false ∧ f.claimsDamagesForOmission = some true

@[legal_model]
def missing (f : Facts) : Prop :=
  f.hasUnion = none ∨ f.basis = none ∨ f.priorNotice = none ∨
  f.claimsDamagesForOmission = none

theorem timing_pending_iff (d : Option Nat) (c : Cure) :
    timing d c = .pending ↔ d = none ∨ c = .unknown := by
  cases d <;> cases c <;> simp [timing] <;> split <;> simp

theorem timing_exception_iff (d : Option Nat) (c : Cure) :
    timing d c = .preSuitException ↔
      ∃ filed t, d = some filed ∧ c = .completed t ∧ t < filed := by
  cases d <;> cases c <;> simp [timing] <;> split <;> simp_all

theorem timing_support_iff (d : Option Nat) (c : Cure) :
    timing d c = .support ↔
      ∃ filed, d = some filed ∧ (c = .absent ∨ ∃ t, c = .completed t ∧ filed ≤ t) := by
  cases d <;> cases c <;> simp [timing] <;> split <;> simp_all

theorem assessment_iff (f : Facts) (d : Option Nat) (c : Cure) (o : Outcome) :
    assess f d c = o ↔
      (missing f ∧ o = .pending) ∨
      (¬ missing f ∧ ¬ eligible f ∧ o = .outsideScope) ∨
      (eligible f ∧ timing d c = o) := by
  rcases f with ⟨(_|_|_), (_|_|_|_), (_|_|_), (_|_|_)⟩ <;>
    simp [assess, missing, eligible, eq_comm]

/-- Day offsets in June, with the same origin for both events. -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem june_examples :
    let f : Facts := ⟨some true, some .art39, some false, some true⟩
    assess f (some 10) (.completed 9) = .preSuitException ∧
    assess f (some 10) (.completed 11) = .support ∧
    assess f (some 10) .absent = .support ∧
    assess f (some 10) .unknown = .pending := by decide

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 本模块所依据条文的原文与版本定位。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_06_018", "2012-12-28", ⟨43, 0⟩, "1"⟩
  quotation := "用人单位单方解除劳动合同，应当事先将理由通知工会。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments := (assess, eligible, missing, timing)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型，
而不另设仅供登记用的空值。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块按《劳动合同法》第 39、40、43 条核对未事先通知工会的赔偿后果"
      scopeNote := "同一通知义务在《工会法》第 22 条第 2 款另有规定，本模块仅建模劳动合同法一侧"
      assumptions := ["通知义务的时点为解除之前，事后补正不改变违反事实"]
      externalFacts := ["解除类型、是否事先通知工会与工会意见处理情况"] } moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.UnionNoticeCure
