/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β : Type} {u : Ultrafilter α} {v : Ultrafilter β}
  {n : ℕ} {t w : ℝ} {r : (α × β) × ℝ → ℝ}

abbrev Params (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- One time profile, regular on a compact parameter set. Its
additional time scale is a parameter in a closed interval. -/
structure Pattern where
  dim : ℕ
  centre : Params dim
  size : ℝ
  positive : 0 < size
  body : Params dim × ℝ → ℝ
  regular : ∀ p ∈ closedBall centre size, ∀ s ∈ Icc 0 size, AnalyticAt ℝ body (p,s)

namespace Pattern
variable (D : Pattern)

abbrev Space (D : Pattern) := Params D.dim × ℝ

def domain := closedBall D.centre D.size ×ˢ Icc (0:ℝ) D.size

def value (x : D.Space × ℝ) := D.body (x.1.1,x.1.2 * x.2)

lemma compact : IsCompact D.domain := (isCompact_closedBall _ _).prod isCompact_Icc

lemma tame : Rel (· ∈ D.domain) :=
  ((Rel.closedBall _ _).comp Func.fst).and
    (((Func.const 0).le Func.snd).and (Func.snd.le (Func.const D.size)))

lemma nonempty : D.domain.Nonempty :=
  ⟨(D.centre,0),mem_closedBall_self D.positive.le,left_mem_Icc.mpr D.positive.le⟩

lemma analytic {x : D.Space} (hx : x ∈ D.domain) (t : ℝ) (ht : t ∈ Icc 0 1) :
    AnalyticAt ℝ D.value (x,t) := by
  have h₁ := (analytic_fst _).comp (analytic_fst (x,t))
  have h₂ := (analytic_snd _).comp (analytic_fst (x,t))
  exact (D.regular _ hx.1 (x.2*t) ⟨mul_nonneg hx.2.1 ht.1,
    (mul_le_of_le_one_right hx.2.1 ht.2).trans hx.2.2⟩).comp_of_eq
      (h₁.prod (h₂.fun_mul (analytic_snd _))) rfl

def Writes (f : ℝ → ℝ) (w : ℝ) :=
  ∃ x ∈ D.domain, ∀ s ∈ Icc (0:ℝ) 1, f (w*s) = D.value (x,s)^2

def constant (a : ℝ) : Pattern :=
  ⟨0,0,1,one_pos,fun _ => a,fun _ _ _ _ => analyticAt_const⟩

lemma constant_writes (a w : ℝ) : (constant a).Writes (fun _ => a^2) w := by
  obtain ⟨x,hx⟩ := (constant a).nonempty
  exact ⟨x,hx,fun _ _ => rfl⟩

end Pattern

lemma to_euclidean {f : α × ℝ → ℝ} (h : Pack u f) :
    ∃ (n : ℕ) (p : Params n) (b : α → Params n) (F : Params n × ℝ → ℝ),
      Tendsto b (u : Filter α) (𝓝 p) ∧ AnalyticAt ℝ F (p,0) ∧
      ∀ᶠ z in box u ℝ, f z = F (b z.1,z.2) := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  let L : P ≃L[ℝ] Params (Module.finrank ℝ P) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Params])
  refine ⟨_,L d,L ∘ b,fun z => F (L.symm z.1,z.2),(L.continuous.tendsto d).comp hb,?_,?_⟩
  · exact hF.comp_of_eq (((L.symm.toContinuousLinearMap.analyticAt _).comp (analytic_fst _)).prod
      (analytic_snd _)) (by simp)
  simpa using he

lemma pack_pattern {f : α × ℝ → ℝ} (h : Pack u f) :
    ∃ D : Pattern, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in u, ∀ w ∈ Icc 0 δ,
      D.Writes (fun t => f (i,t)^2) w := by
  obtain ⟨n,p,b,F,hb,hF,he⟩ := to_euclidean h
  obtain ⟨d,hd,ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hF.eventually_analyticAt
  have hh (x : Params n) (hx : x ∈ closedBall p d) (s : ℝ) (hs : s ∈ Icc 0 d) :
      AnalyticAt ℝ F (x,s) := by
    apply ha
    rw [mem_closedBall,Prod.dist_eq,dist_zero_right,Real.norm_of_nonneg hs.1]
    exact max_le (mem_closedBall.mp hx) hs.2
  let D : Pattern := ⟨n,p,d,hd,F,hh⟩
  obtain ⟨ε,hε,ht⟩ := box_bound he
  refine ⟨D,min d (ε/2),lt_min hd (by positivity),?_⟩
  filter_upwards [hb.eventually (closedBall_mem_nhds p hd),ht] with i hi hi' w hw
  refine ⟨(b i,w),⟨hi,hw.1,hw.2.trans (min_le_left _ _)⟩,?_⟩
  intro s hs
  have hws : ‖w*s‖ < ε := by
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 hs.1)]
    exact (mul_le_of_le_one_right hw.1 hs.2).trans_lt
      ((hw.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε))
  exact congrArg (· ^ 2) (hi' (w*s) hws)

end Tame.Preparation
end STLC3
