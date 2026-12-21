/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionLadder
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y : ℝ → E} {W : ℝ → H} {P : H →L[ℝ] E}
    {u v a b M δ ε η ρ : ℝ} {e : E} {α r Q T : ℝ → ℝ}

/-- Integral of a vector differential inequality with a fixed direction
removed. The supporting functional is chosen after fixing the endpoints. -/
lemma ac_sub (hy : AbsolutelyContinuousOnInterval Y u v) (huv : u ≤ v)
    (ha : IntervalIntegrable α volume u v) (hr : IntervalIntegrable r volume u v)
    (hd : ∀ᵐ z ∂volume.restrict (Icc u v), ∃ p : E,
      HasDerivAt Y p z ∧ ‖p - α z • e‖ ≤ r z) :
    ‖Y v - Y u - (∫ z in u..v, α z) • e‖ ≤ ∫ z in u..v, r z := by
  obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (Y v - Y u - (∫ z in u..v, α z) • e)
  have hc := L.lipschitzWith.comp_absolutelyContinuousOnInterval hy
  have hh := ha.mul_const (L e)
  have hi := intervalIntegral.integral_mono_ae_restrict huv
    (hc.intervalIntegrable_deriv.sub hh) hr (by
      filter_upwards [hd] with z hz
      obtain ⟨p,hp,hb⟩ := hz
      have he := L.hasFDerivAt.comp_hasDerivAt z hp
      have hm := (L.le_opNorm (p - α z • e)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hL).trans hb)
      rw [Real.norm_eq_abs,map_sub,map_smul,smul_eq_mul] at hm
      rw [he.deriv]
      exact (le_abs_self _).trans hm)
  rw [intervalIntegral.integral_sub hc.intervalIntegrable_deriv hh,hc.integral_deriv_eq_sub,
    intervalIntegral.integral_mul_const,Function.comp_apply,Function.comp_apply] at hi
  rw [map_sub,map_sub,map_smul,smul_eq_mul,RCLike.ofReal_real_eq_id,id_eq] at he
  rwa [he] at hi

def travel (a : ℝ) (α : ℝ → ℝ) (W : ℝ → H) (x : ℝ) :=
  ∫ z in a..x, α z * ‖W z‖

omit [InnerProductSpace ℝ H] in
lemma travel_diff (ha : IntervalIntegrable α volume a b)
    (hw : ContinuousOn W (uIcc a b)) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (he : u ≤ v) :
    travel a α W v - travel a α W u = ∫ z in u..v, α z*‖W z‖ :=
  clock_diff (ha.mul_continuousOn hw.norm) ⟨u,hu⟩ ⟨v,hv⟩ he

omit [InnerProductSpace ℝ H] in
lemma travel_mono (ha : IntervalIntegrable α volume a b)
    (hp : 0 ≤ᵐ[volume.restrict (Icc a b)] α) (hw : ContinuousOn W (uIcc a b)) :
    MonotoneOn (travel a α W) (Icc a b) :=
  fun u hu v hv huv => clock_mono (ha.mul_continuousOn hw.norm)
    (hp.mono fun _ h => mul_nonneg h (norm_nonneg _))
      (show (⟨u,hu⟩ : Icc a b) ≤ ⟨v,hv⟩ from huv)

end IntervalChain
end STLC3
