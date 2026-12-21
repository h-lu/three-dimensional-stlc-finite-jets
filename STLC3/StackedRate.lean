/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StackVectors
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

variable {L : H →L[ℝ] E} {Z : ℕ → ℝ → H} {d : ℕ}

/-- The first vector contains the levels already collected, the
remaining d levels are indexed from zero, and Z d is the zero field. -/
structure Stacked (Y : ℝ → E) (Z : ℕ → ℝ → H) (L : H →L[ℝ] E)
    (α r Q : ℝ → ℝ) (a b : ℝ) (d : ℕ) : Prop where
  isometry : ∀ x, ‖L x‖ = ‖x‖
  ac : AbsolutelyContinuousOnInterval Y a b
  regular : ∀ i < d, AbsolutelyContinuousOnInterval (Z i) a b
  stop : Z d = 0
  first : ∀ᵐ x ∂volume.restrict (Icc a b), ∃ y, HasDerivAt Y y x ∧
    ‖y-α x • L (Z 0 x)‖ ≤ r x * (‖Y x‖ + Q x)
  levels : ∀ i < d, ∀ᵐ x ∂volume.restrict (Icc a b), ∃ z, HasDerivAt (Z i) z x ∧
    ∀ M : ℝ, ‖Y x‖ ≤ M → (∀ j ≤ i, ‖Z j x‖ ≤ M) →
      ‖z-α x • Z (i+1) x‖ ≤ r x * (M + Q x)

lemma Stacked.push (h : Stacked Y Z L α r Q a b (d+1)) (hm : Medium a b α r Q) :
    Stacked (collect Y (Z 0)) (fun i => Z (i+1)) (back E H)
      α (fun x => 3*r x) Q a b d := by
  refine ⟨back_norm E,collect_ac h.ac (h.regular 0 (by omega)),fun i hi =>
    h.regular (i+1) (by omega),h.stop,?_,?_⟩
  · filter_upwards [h.first,h.levels 0 (by omega),hm.control,ae_restrict_mem measurableSet_Icc]
      with x h₁ h₂ hc hx
    obtain ⟨y,hy,hy'⟩ := h₁
    obtain ⟨z,hz,hz'⟩ := h₂
    refine ⟨_,collect_rate hy hz,?_⟩
    let M := ‖collect Y (Z 0) x‖
    have ha : ‖Y x‖ ≤ M := stack_first _ _
    have hb : ‖Z 0 x‖ ≤ M := stack_last _ _
    have h₃ := hz' M ha (by intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; exact hb)
    have h₄ : ‖α x • L (Z 0 x)‖ ≤ r x*M := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1,h.isometry]
      exact mul_le_mul hc.2 hb (norm_nonneg _) (hc.1.trans hc.2)
    have h₅ := norm_le_norm_sub_add y (α x • L (Z 0 x))
    have h₆ := hy'.trans (mul_le_mul_of_nonneg_left (add_le_add_left ha _) (hc.1.trans hc.2))
    rw [stack,add_sub_assoc,← map_smul,← map_sub]
    refine (norm_add_le _ _).trans ?_
    rw [front_norm,back_norm]
    change _ ≤ 3*r x*(M+Q x)
    linarith [mul_nonneg (hc.1.trans hc.2) (hm.pos _ hx)]
  intro i hi
  filter_upwards [h.levels (i+1) (by omega),hm.control,ae_restrict_mem measurableSet_Icc]
    with x hz hc hx
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨z,hz,fun M hM hh => ?_⟩
  have hh' (j : ℕ) (hj : j ≤ i+1) : ‖Z j x‖ ≤ M := by
    cases j with
    | zero => exact (stack_last _ _).trans hM
    | succ j => exact hh j (by omega)
  have hn := (norm_nonneg _).trans hM
  exact (hz' M ((stack_first _ _).trans hM) hh').trans
    (mul_le_mul_of_nonneg_right (by linarith [hc.1,hc.2]) (add_nonneg hn (hm.pos _ hx)))


lemma Stacked.step (h : Stacked Y Z L α r Q a b (d+1)) (hm : Medium a b α r Q)
    (hr : 3*(∫ x in a..b, r x) ≤ ρ) :
    Step Y (collect Y (Z 0)) (L.comp (WithLp.sndL 2 ℝ E H)) Q
      (travel a α (collect Y (Z 0))) (Icc a b) ρ := by
  have hw := collect_ac h.ac (h.regular 0 (by omega))
  have hs (x) : L.comp (WithLp.sndL 2 ℝ E H) (collect Y (Z 0) x) = L (Z 0 x) := by
    rw [collect,stack_eq]
    rfl
  refine Step.of_ae hm h.ac hw.continuousOn ?_ ?_ ?_ hr
  · intro w
    rw [ContinuousLinearMap.comp_apply,h.isometry]
    exact WithLp.norm_snd_le E w
  · intro x _
    rw [hs,h.isometry]
    exact stack_norm _ _
  · simp only [hs]
    exact h.first

lemma Stacked.finish (h : Stacked Y Z L α r Q a b 0) (hm : Medium a b α r Q)
    (hr : 3*(∫ x in a..b, r x) ≤ ρ) : Ladder Q (Icc a b) ρ Y 1 := by
  have he := h.first
  rw [h.stop] at he
  exact Ladder.succ (Step.of_ae hm h.ac (W := (0:ℝ → H)) (P := L)
    continuousOn_const (fun w => (h.isometry w).le) (by intros; simp) he hr) Ladder.zero

theorem Stacked.ladder (hab : a ≤ b) (h : Stacked Y Z L α r Q a b d) (hm : Medium a b α r Q)
    (hr : 3^(d+1)*(∫ x in a..b, r x) ≤ ρ) :
    Ladder Q (Icc a b) ρ Y (d+1) := by
  induction d generalizing E r Y Z with
  | zero => exact h.finish hm (by simpa using hr)
  | succ d ih =>
    have h₀ := intervalIntegral.integral_nonneg_of_ae_restrict
      (f := r) (μ := volume) (a := a) (b := b)
    have hd : 3*(∫ x in a..b, r x) ≤ ρ := by
      apply le_trans _ hr
      have hpos := h₀ hab (hm.control.mono fun _ h => h.1.trans h.2)
      exact mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (by omega)) hpos
    refine Ladder.succ (h.step hm hd) ?_
    apply ih (h.push hm) hm.triple
    rw [intervalIntegral.integral_const_mul,← mul_assoc,← pow_succ]
    exact hr

end IntervalChain
end STLC3
