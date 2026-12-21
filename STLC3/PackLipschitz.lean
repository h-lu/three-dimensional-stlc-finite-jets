/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PackDerivative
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

lemma pack_lipschitz [CompleteSpace E] (h : Pack u p) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧ ∀ᶠ i in u, ∀ x : V, ‖x‖ < r → ∀ y : V, ‖y‖ < r →
      ‖p (i,x) - p (i,y)‖ ≤ L*‖x-y‖ := by
  obtain ⟨P,_,_,_,b,d,F,hb,hF,he⟩ := pack_model h
  obtain ⟨K,S,hS,hK⟩ := hF.contDiffAt.exists_lipschitzOnWith
  have ht : Tendsto (fun z : α × V => (b z.1,z.2)) (box u V) (𝓝 (d,0)) :=
    (hb.comp tendsto_fst).prodMk_nhds tendsto_snd
  obtain ⟨r,hr,hh⟩ := box_bound (he.and (ht.eventually (eventually_mem_set.mpr hS)))
  refine ⟨K+1,r,by positivity,hr,?_⟩
  filter_upwards [hh] with i hi x hx y hy
  have he : ‖(b i,x)-(b i,y)‖ ≤ ‖x-y‖ := by simp [Prod.norm_def]
  rw [(hi x hx).1,(hi y hy).1]
  exact (hK.norm_sub_le_of_le (hi x hx).2 (hi y hy).2 he).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

omit [NormedSpace ℝ H] in
lemma pack_variation [CompleteSpace E] {x y : α × H → V} (h : Pack u p)
    (hx : Tendsto x (box u H) (𝓝 0)) (hy : Tendsto y (box u H) (𝓝 0)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in box u H,
      ‖p (z.1,x z)-p (z.1,y z)‖ ≤ L * ‖x z-y z‖ := by
  obtain ⟨L,r,hL,hr,hh⟩ := pack_lipschitz h
  have ha := hx.eventually (eventually_mem_set.mpr (ball_mem_nhds (0:V) hr))
  have hb := hy.eventually (eventually_mem_set.mpr (ball_mem_nhds (0:V) hr))
  refine ⟨L,hL,?_⟩
  filter_upwards [ha,hb,tendsto_fst.eventually hh] with z hx hy hz
  exact hz _ (by simpa using hx) _ (by simpa using hy)

lemma pack_input {x : α × H → V} (h : Pack u x)
    (hx : ∀ᶠ i in u, x (i,0) = 0) :
    Tendsto x (box u H) (𝓝 0) :=
  pack_limit h (tendsto_const_nhds.congr' (EventuallyEq.symm hx))

lemma pack_fst (u : Ultrafilter α) (V H : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Pack u (fun z : α × V × H => z.2.1) :=
  (pack_var u (V × H)).linear (ContinuousLinearMap.fst ℝ V H)

lemma pack_snd (u : Ultrafilter α) (V H : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Pack u (fun z : α × V × H => z.2.2) :=
  (pack_var u (V × H)).linear (ContinuousLinearMap.snd ℝ V H)

end Tame.Preparation
end STLC3
