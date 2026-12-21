/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DirectionIntegral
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

structure Medium (a b : ℝ) (α r Q : ℝ → ℝ) : Prop where
  alpha : IntervalIntegrable α volume a b
  rem : IntervalIntegrable r volume a b
  control : ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ α x ∧ α x ≤ r x
  pos : ∀ x ∈ Icc a b, 0 ≤ Q x
  mono : MonotoneOn Q (Icc a b)

lemma Medium.triple (h : Medium a b α r Q) :
    Medium a b α (fun x => 3*r x) Q := by
  refine ⟨h.alpha,h.rem.const_mul _,?_,h.pos,h.mono⟩
  filter_upwards [h.control] with x hx
  exact ⟨hx.1,by linarith [hx.1,hx.2]⟩

lemma estimate_drift {g w : E} {R A L q : ℝ} (hA : 0 ≤ A) (hr : A ≤ R) (hm : 0 ≤ M)
    (hq : 0 ≤ q) (hd : ‖g - A • w‖ ≤ R * (M+q))
    (hw : ‖w-L • e‖ ≤ η*L+2*(M+q)) :
    ‖g-(A*L) • e‖ ≤ (3*R)*(M+q)+η*(A*L) := by
  rw [show g-(A*L) • e = (g-A • w)+ A • (w-L • e) by
    rw [smul_sub,smul_smul,sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hA]
  linarith [mul_le_mul_of_nonneg_left hw hA,mul_le_mul_of_nonneg_right hr (add_nonneg hm hq)]

lemma Step.of_ae (h : Medium a b α r Q)
    (hy : AbsolutelyContinuousOnInterval Y a b)
    (hw : ContinuousOn W (uIcc a b))
    (hp : ∀ w, ‖P w‖ ≤ ‖w‖)
    (hc : ∀ x ∈ Icc a b, ‖W x‖ ≤ ‖Y x‖ + ‖P (W x)‖)
    (hd : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ y : E,
      HasDerivAt Y y x ∧ ‖y - α x • P (W x)‖ ≤ r x * (‖Y x‖ + Q x))
    (hr : 3*(∫ x in a..b, r x) ≤ ρ) :
    Step Y W P Q (travel a α W) (Icc a b) ρ := by
  refine ⟨isCompact_Icc.exists_bound_of_continuousOn (hy.continuousOn.mono Icc_subset_uIcc),
    hp,hc,travel_mono h.alpha (h.control.mono fun _ hx => hx.1) hw,?_⟩
  intro u hu v hv he M hm e η hη hW
  have hi : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hs := uIcc_subset_Icc hu hv |>.trans Icc_subset_uIcc
  have ht := (h.alpha.mul_continuousOn hw.norm).mono_set hs
  have hf := h.rem.mono_set hs
  have hj := (hf.const_mul 3).mul_const (M+Q v)
  have hm' := (norm_nonneg _).trans (hm _ (left_mem_Icc.mpr he))
  rw [travel_diff h.alpha hw hu hv he]
  have hb := ac_sub (e := e) (hy.mono hs) he ht (hj.add (ht.const_mul η)) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono (Measure.restrict_mono hi le_rfl) (h.control.and hd)] with x hx h'
    obtain ⟨⟨ha,ha'⟩,y,h₁,h₂⟩ := h'
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hm x hx) (h.mono (hi hx) hv hx.2)) (ha.trans ha'))
    exact ⟨y,h₁,estimate_drift ha ha' hm' (h.pos _ hv) h₃ (hW x hx)⟩)
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioc a b)] r :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      (h.control.mono fun _ h => h.1.trans h.2)
  have hh := intervalIntegral.integral_mono_interval hu.1 he hv.2 h₀ h.rem
  rw [intervalIntegral.integral_add hj (ht.const_mul η),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hb
  exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg hm' (h.pos _ hv))) _)

end IntervalChain
end STLC3
