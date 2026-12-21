/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackShift
public import STLC3.EnterField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} (X : System m) {v : Input m} (hv : InCube v)

/-- Differentiating along the inverse flow cancels a solution velocity. -/
lemma evolve_cancel_deriv :
    ∀ᶠ p in 𝓝 (0:ℝ × State), ∀ (g : ℝ → State) (t d : ℝ),
      -(d*t) = p.1 → g t = p.2 →
      HasDerivAt g (d • X.velocity v (g t)) t →
      HasDerivAt (fun r => X.evolve hv (-(d*r)) (g r)) 0 t := by
  filter_upwards [(X.evolve_analytic hv).eventually_analyticAt,
    X.evolve_deriv hv,X.evolve_spatial hv] with p ha hd hs g t d ht he hg
  have h := ha.differentiableAt.hasFDerivAt
  have h₁ := (h.comp_hasDerivAt_of_eq p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).unique hd
  have h₂ := (SecondOrder.slice_eq (a := p.1) (v := p.2) ha (X.velocity v p.2)).symm.trans hs
  have hh := h.comp_hasDerivAt_of_eq t
    (((hasDerivAt_id' t).const_mul d).neg.prodMk hg) (Prod.ext ht.symm he.symm)
  change fderiv ℝ (Function.uncurry (X.evolve hv)) p (1,0) = _ at h₁
  change fderiv ℝ (Function.uncurry (X.evolve hv)) p (0,X.velocity v p.2) = _ at h₂

  have heq : ((-(d*1),d • X.velocity v (g t)) : ℝ × State) =
      -(d • ((1,0):ℝ × State)) + d • ((0,X.velocity v p.2):ℝ × State) := by
    rw [he]; ext <;> simp
  rw [heq,map_add,map_neg,map_smul,map_smul,h₁,h₂,neg_add_cancel] at hh
  exact hh

end System


namespace Tame.Preparation
variable {α : Type} {u : Ultrafilter α}
    {V E H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f g : α × V → ℝ} {p : α × V → E} {q : α × V → H}
    {a b c : α → ℝ} {A : E} {B : H} {C : ℝ}

omit [NormedSpace ℝ V] in
lemma box_const {R : α × ℝ × V → E}
    (hd : ∀ᶠ z in box u (ℝ × V), HasDerivAt (fun t => R (z.1,t,z.2.2)) 0 z.2.1) :
    ∀ᶠ z in box u (ℝ × V), R z = R (z.1,0,z.2.2) := by
  obtain ⟨d,hd,h⟩ := box_bound hd
  apply box_of_bound d hd
  filter_upwards [h] with i hi x hx
  rw [Prod.norm_def,max_lt_iff] at hx
  have he (t : ℝ) (ht : t ∈ ball (0:ℝ) d) :
      HasDerivAt (fun s => R (i,s,x.2)) 0 t :=
    hi (t,x.2) (by rw [Prod.norm_def,max_lt_iff]; exact ⟨by simpa using ht,hx.2⟩)
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) d).isPreconnected
    (fun t ht => (he t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (he t ht).deriv) (by simpa using hx.1) (mem_ball_self hd)


omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
lemma box_lift {y : α × V → E} (hy : Tendsto y (box u V) (𝓝 0)) :
    Tendsto (fun z => (z.1,y z)) (box u V) (box u E) :=
  tendsto_fst.prodMk hy

variable {m : ℕ} {X : System m} {v : Input m}
  {y : α × ℝ × V → State} {d : α → ℝ} {D : ℝ}

lemma frozen_flow (hv : InCube v)
    (hy : Tendsto y (box u (ℝ × V)) (𝓝 0)) (hd : Tendsto d (u : Filter α) (𝓝 D))
    (he : ∀ᶠ z in box u (ℝ × V), HasDerivAt (fun t => y (z.1,t,z.2.2))
      (d z.1 • X.velocity v (y z)) z.2.1) :
    ∀ᶠ z in box u (ℝ × V),
      y z = X.evolve hv (d z.1*z.2.1) (y (z.1,0,z.2.2)) := by
  let t := fun z : α × ℝ × V => -(d z.1*z.2.1)
  have ht : Tendsto t (box u (ℝ × V)) (𝓝 0) := by
    have h₁ := pack_input (pack_fst u ℝ V) (Eventually.of_forall fun _ => rfl)
    simpa only [mul_zero,neg_zero,Function.comp_def] using ((hd.comp tendsto_fst).mul h₁).neg
  have hp := ht.prodMk_nhds hy
  have hz : Tendsto (fun z : α × ℝ × V => ((0:ℝ),z.2.2)) (box u (ℝ × V)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds
      (pack_input (pack_snd u ℝ V) (Eventually.of_forall fun _ => rfl))
  let R := fun z => X.evolve hv (t z) (y z)
  have hc : ∀ᶠ z in box u (ℝ × V), R z = R (z.1,0,z.2.2) := by
    apply box_const
    filter_upwards [hp.eventually (X.evolve_cancel_deriv hv),he] with z ha hb
    exact ha (fun s => y (z.1,s,z.2.2)) _ _ rfl rfl hb
  filter_upwards [hc,hp.eventually (X.evolve_inverse hv),
    (hy.comp (box_lift hz)).eventually X.evolve_zero_time] with z hc hi h₀
  have e : X.evolve hv (t z) (y z) = y (z.1,0,z.2.2) := by
    exact hc.trans (by simpa only [R,t,mul_zero,neg_zero,Function.comp_apply] using h₀ hv)
  change X.evolve hv (-(t z)) (X.evolve hv (t z) (y z)) = y z at hi
  rw [e,show -(t z) = d z.1*z.2.1 from neg_neg _] at hi
  exact hi.symm

end Tame.Preparation
end STLC3
