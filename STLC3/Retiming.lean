/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Blocks
public import STLC3.WordCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {w : Schedule m} {t T : ℝ} {k : ℕ}
namespace Word

def scale (w : Schedule m) (f : ℝ → ℝ) : Word m ℝ :=
  w.map (fun a => (a.1, fun s => f s * a.2 ()))

lemma scale_time (w : Schedule m) (f : ℝ → ℝ) (s : ℝ) :
    (scale w f).time s = f s * w.time () := by
  simp [scale, time, Function.comp_def, List.sum_map_mul_left]

lemma scale_based (w : Schedule m) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hf₀ : f 0 = 0) :
    (scale w f).Based 0 := by
  intro j hj
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
  exact ⟨hf.fun_mul analyticAt_const, by simp [hf₀]⟩

lemma scale_positive {f : ℝ → ℝ} {s : ℝ} (hw : w.Positive ()) (hf : 0 ≤ f s) :
    (scale w f).Positive s := by
  intro j hj
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
  exact mul_nonneg hf (hw _ ha)

lemma scale_play (w : Schedule m) {f : ℝ → ℝ} {s : ℝ} (hf : 0 < f s) (r : ℝ) :
    (scale w f).play s (f s * r) = w.play () r := by
  induction w generalizing r with
  | nil => rfl
  | cons j w ih =>
    change (if f s*r ≤ f s*j.2 () then corner j.1 else
        (scale w f).play s (f s*r - f s*j.2 ())) =
      (if r ≤ j.2 () then corner j.1 else play w () (r - j.2 ()))
    simp only [mul_le_mul_iff_right₀ hf, ← mul_sub, ih]

lemma scale_dilate (w : Schedule m) {f : ℝ → ℝ} {s : ℝ} (hf : 0 < f s) (T : ℝ) :
    ((scale w f).play s).dilate (f s * T) = (w.play ()).dilate T := by
  have h : ∀ (a b : Signal m), (∀ r, a r = b r) → a = b := by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ hh
    have he : a = b := funext hh
    subst b
    rfl
  apply h
  intro r
  change (scale w f).play s (f s*T*r) = w.play () (T*r)
  rw [mul_assoc, scale_play w hf]

def normalized (w : Schedule m) (k : ℕ) : Word m ℝ :=
  scale w (fun s => s^(k+1) * (w.time ())⁻¹)

lemma normalized_arc (hw : w.Positive ()) (ht : 0 < w.time ()) (k : ℕ) :
    (normalized w k).Arc := by
  refine ⟨scale_based w ((analyticAt_id.fun_pow (k+1)).fun_mul analyticAt_const)
    (by simp), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact scale_positive hw (mul_nonneg (pow_nonneg (show 0 < s from hs).le _) (inv_pos.mpr ht).le)

lemma normalized_time (ht : 0 < w.time ()) (k : ℕ) (s : ℝ) :
    (normalized w k).time s = s^(k+1) := by
  rw [normalized, scale_time]
  exact inv_mul_cancel_right₀ ht.ne' _

end Word

namespace System

variable {X : System m}

lemma schedule_endpoint {E : Type*} :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w : Word m E} {x : E}, w.Positive x → w.time x ≤ δ →
      X.run w x 0 = X.endpoint ((w.play x).dilate (w.time x)) (w.time x) 0 := by
  let B := X.region
  obtain ⟨d, hd, hv⟩ := run_solves (E := E) B
  obtain ⟨r, hr, he⟩ := X.endpoint_uniform
  refine ⟨min d (min r (d/B.M)), lt_min hd (lt_min hr (div_pos hd B.Mpos)), ?_⟩
  intro w x hw ht
  obtain ⟨h₁, hh⟩ := le_min_iff.mp ht
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp hh
  have ha : ‖(0:State)‖ + B.M * w.time x ≤ d := by
    rw [norm_zero, zero_add, mul_comm]
    exact (le_div_iff₀ B.Mpos).mp h₃
  obtain ⟨q, hq, hqe, _⟩ := hv hw h₁ ha
  exact (hqe.symm.trans (he hw.time_nonneg h₂ (by simpa using hr.le) hq).symm)

/-- On the positive ray this is an ordinary schedule of length s^(k+1).
Analytic uniqueness extends the identity across zero. -/
theorem normalized_endpoint (X : System m) (hw : w.Positive ()) (ht : 0 < w.time ()) (k : ℕ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), X.run (Word.normalized w k) s 0 =
      X.endpoint ((w.play ()).dilate (w.time ())) (s^(k+1)) 0 := by
  have ha := X.run0_analytic (Word.normalized_arc hw ht k).based
  let v := (w.play ()).dilate (w.time ())
  have hb : AnalyticAt ℝ (fun s : ℝ => X.endpoint v (s^(k+1)) 0) 0 := by
    have hh : AnalyticAt ℝ (Function.uncurry (X.endpoint v)) ((0:ℝ)^(k+1), (0:State)) := by
      rw [zero_pow (Nat.succ_ne_zero _)]
      exact X.endpoint_analytic _
    exact hh.comp (f := fun s => (s^(k+1),0)) ((analyticAt_id.fun_pow _).prod analyticAt_const)
  refine analytic_identity ha hb isOpen_Ioi (by rw [closure_Ioi]; exact le_rfl) ?_
  obtain ⟨δ, hδ, he⟩ := schedule_endpoint (X := X) (E := ℝ)
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), s^(k+1) ≤ δ :=
    (show ContinuousAt (fun s : ℝ => s^(k+1)) 0 by fun_prop).tendsto.eventually_le_const
      (by simpa using hδ)
  filter_upwards [hs] with s hs' hp
  have hp' : 0 < s := hp
  have hh := he (Word.scale_positive (f := fun t => t^(k+1) * (w.time ())⁻¹) hw
    (s := s) (mul_pos (pow_pos hp' _) (inv_pos.mpr ht)).le)
    (by rw [← Word.normalized_time ht k s] at hs'; exact hs')
  rw [Word.scale_time, Word.scale_dilate w (f := fun t => t^(k+1) * (w.time ())⁻¹) (s := s) (mul_pos (pow_pos hp' _) (inv_pos.mpr ht)),
    inv_mul_cancel_right₀ ht.ne'] at hh
  exact hh

end System
end STLC3
