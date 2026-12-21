/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackMatrix
public import STLC3.ScaledFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

variable [FiniteDimensional ℝ E]
    {m : ℕ} {X : System m} {v : Input m}
    {ψ : E → State} {χ : State → E}
    {x : α → E} {D : α → E ≃L[ℝ] E} {d : α → ℝ} {K R : ℝ}

def affine (x : α → E) (D : α → E ≃L[ℝ] E) (z : α × E) := x z.1 + D z.1 z.2

lemma affine_pack (hx : Tendsto x (u : Filter α) (𝓝 0))
    (hd : ∀ᶠ a in u, ‖(D a).toContinuousLinearMap‖ ≤ K) :
    Pack u (affine x D) ∧ Tendsto (affine x D) (box u E) (𝓝 0) := by
  obtain ⟨v,hv⟩ := bounded_limit (x := fun a => (D a).toContinuousLinearMap) hd
  have hp := pack_apply (pack_param E hv) (pack_var u E)
  have ha : Pack u (affine x D) := (pack_param E hx).add hp
  refine ⟨ha,pack_limit ha ?_⟩
  simpa [affine] using hx

def expressed (χ : State → E) (ψ : E → State) (V : Field) (y : E) :=
  fderiv ℝ χ (ψ y) (V (ψ y))

lemma expressed_analytic {V : Field} (hv : AnalyticAt ℝ V 0)
    (hχ : AnalyticAt ℝ χ 0) (hψ : AnalyticAt ℝ ψ 0) (hz : ψ 0 = 0) :
    AnalyticAt ℝ (expressed χ ψ V) 0 :=
  analytic_eval (hχ.fderiv.comp_of_eq hψ hz) (hv.comp_of_eq hψ hz)

lemma expressed_relates (V : Field) (hχ : AnalyticAt ℝ χ 0) (hψ : AnalyticAt ℝ ψ 0)
    (hz : ψ 0 = 0) (hi : ∀ᶠ q in 𝓝 (0:State), ψ (χ q) = q)
    (hr : ∀ᶠ y in 𝓝 (0:E), χ (ψ y) = y) :
    ∀ᶠ y in 𝓝 (0:E), Relates ψ y (expressed χ ψ V) V := by
  have ht : Tendsto ψ (𝓝 0) (𝓝 0) := hz ▸ hψ.continuousAt.tendsto
  have he : ∀ᶠ y in 𝓝 (0:E), fderiv ℝ ψ y (expressed χ ψ V y) = V (ψ y) := by
    filter_upwards [ht.eventually hχ.eventually_analyticAt,hψ.eventually_analyticAt,hr,
      ht.eventually hi.eventually_nhds] with y ha hb hc hd
    have hh := (show AnalyticAt ℝ ψ (χ (ψ y)) by rwa [hc]).differentiableAt.hasFDerivAt.comp
      (ψ y) ha.differentiableAt.hasFDerivAt
    rw [hc] at hh
    exact DFunLike.congr_fun (hh.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hd)) _
  exact (hψ.eventually_analyticAt.and he.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩

def affineField (x : α → E) (D : α → E ≃L[ℝ] E) (d : α → ℝ) (U : E → E) (z : α × E) :=
  d z.1 • (D z.1).symm (U (affine x D z))

omit [FiniteDimensional ℝ E] in
lemma affineField_relates (x : α → E) (D : α → E ≃L[ℝ] E) (d : α → ℝ) (U : E → E)
    (z : α × E) :
    Relates (fun y => affine x D (z.1,y)) z.2 (fun y => affineField x D d U (z.1,y)) (d z.1 • U) := by
  refine ⟨(analyticAt_const (v := x z.1)).fun_add ((D z.1).toContinuousLinearMap.analyticAt z.2),?_⟩
  refine Eventually.of_forall fun y => ?_
  have hh : HasFDerivAt (fun w => affine x D (z.1,w)) (D z.1).toContinuousLinearMap y :=
    ((D z.1).toContinuousLinearMap.hasFDerivAt (x := y)).const_add (x z.1)
  rw [hh.fderiv,affineField,map_smul,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,Pi.smul_apply]


/-- Passage from analytic coordinates with a bounded spatial matrix
and bounded rescaled velocities to the uniform analytic flow theorem.
No lower bound on the singular values of D is assumed. -/
theorem Rescaled.of_affine (hχ : AnalyticAt ℝ χ 0) (hψ : AnalyticAt ℝ ψ 0)
    (hz : ψ 0 = 0) (hi : ∀ᶠ q in 𝓝 (0:State), ψ (χ q) = q)
    (hr : ∀ᶠ y in 𝓝 (0:E), χ (ψ y) = y)
    (hx : Tendsto x (u : Filter α) (𝓝 0))
    (hd : ∀ᶠ a in u, ‖(D a).toContinuousLinearMap‖ ≤ K)
    (ht : ∀ᶠ a in u, |d a| ≤ R)
    (hb : ∀ᶠ z in box u E, ‖affineField x D d (expressed χ ψ (X.velocity v)) z‖ ≤ C) :
    Rescaled u X v (ψ ∘ affine x D) d (affineField x D d (expressed χ ψ (X.velocity v))) := by
  obtain ⟨ha,hl⟩ := affine_pack hx hd
  have hp := ha.bind hl (expressed_analytic (X.velocity_analytic v) hχ hψ hz)
  have he : Tendsto ψ (𝓝 0) (𝓝 0) := hz ▸ hψ.continuousAt.tendsto
  have hd' : ∀ᶠ a in u, ‖d a‖ ≤ R := by simpa using ht
  refine ⟨pack_matrix (fun a => d a • (D a).symm.toContinuousLinearMap) hp hb,
    he.comp hl,bounded_limit hd',?_⟩
  filter_upwards [hl.eventually (expressed_relates (X.velocity v) hχ hψ hz hi hr)] with z he
  exact (affineField_relates x D d _ z).comp (he.smul (d z.1))

end Tame.Preparation
end STLC3
