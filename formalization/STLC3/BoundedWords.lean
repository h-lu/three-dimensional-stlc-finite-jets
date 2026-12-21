/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TerminalJump
public import STLC3.WordCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m n : ℕ} {F : Frame} {X : System m}

/-- Independent duration for every place in a fixed list of letters. -/
def slots (j : Fin n → Label m) : Word m (Fin n → ℝ) :=
  List.ofFn fun i => (j i,fun t => t i)

lemma slots_based (j : Fin n → Label m) : (slots j).Based 0 := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt _,rfl⟩

lemma slots_norm {j : Fin n → Label m} {t : Fin n → ℝ} (hp : (slots j).Positive t) :
    ‖t‖ ≤ (slots j).time t := by
  have hn (i : Fin n) : 0 ≤ t i := hp _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  apply (pi_norm_le_iff_of_nonneg hp.time_nonneg).mpr
  intro i
  simp only [Real.norm_of_nonneg (hn i),Word.time,slots,List.map_ofFn,List.sum_ofFn]
  exact Finset.single_le_sum (f := t) (fun i _ => hn i) (Finset.mem_univ i)

lemma slots_rep (w : Schedule m) :
    ∃ (j : Fin w.length → Label m) (t : Fin w.length → ℝ),
      (slots j).pull (fun _ : Unit => t) = w := by
  refine ⟨fun i => (w.get i).1,fun i => (w.get i).2 (),?_⟩
  rw [Word.pull,slots,List.map_ofFn]
  refine Eq.trans ?_ (List.ofFn_get w)
  apply congrArg List.ofFn
  funext i
  apply Prod.ext rfl
  funext u
  cases u
  rfl

theorem uniform_slots {P : Schedule m → Prop} (N : ℕ)
    (h : ∀ n ≤ N, ∀ j : Fin n → Label m, ∀ᶠ t in 𝓝 (0:Fin n → ℝ),
      (slots j).Positive t → P ((slots j).pull (fun _ => t))) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ w : Schedule m, w.length ≤ N → w.Positive () →
      w.time () ≤ T → P w := by
  have aux (n : Fin (N+1)) : ∀ᶠ T in 𝓝[>] (0:ℝ),
      ∀ (j : Fin n.val → Label m) (t : Fin n.val → ℝ), (slots j).Positive t →
        (slots j).time t ≤ T → P ((slots j).pull (fun _ => t)) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp (h _ (Nat.le_of_lt_succ n.isLt) j)
    filter_upwards [Ioo_mem_nhdsGT hr] with T ht t hp hs
    exact he t (by rw [mem_ball,dist_zero_right]; exact
      (slots_norm hp).trans_lt (hs.trans_lt ht.2)) hp
  filter_upwards [eventually_all.mpr aux] with T ht w hn hp hs
  obtain ⟨j,t,he⟩ := slots_rep w
  rw [← he] at hp hs ⊢
  exact ht ⟨w.length,Nat.lt_succ_of_le hn⟩ j t (Word.positive_pull.mp hp)
    (by rwa [Word.time_pull] at hs)

namespace Frame

lemma strict_slope {a : ℝ} (ha : 0 < a) (q : State) (hn : q ≠ 0)
    (h : 0 < -F.Z q → F.invNorm * (a⁻¹ + 1) * (-F.Z q) < ‖q‖) :
    0 < F.Z q + a*‖F.P q‖ := by
  by_contra! he
  have hz : F.Z q < 0 := by
    by_contra! hz
    have hp : a*‖F.P q‖ = 0 := le_antisymm (by linarith) (by positivity)
    have hz' : F.Z q = 0 := by linarith
    have hp' := norm_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha.ne')
    apply hn
    rw [← F.point_coord q,hp',hz']
    exact map_zero F.symm
  have hp : ‖F.P q‖ ≤ a⁻¹ * (-F.Z q) := (le_inv_mul_iff₀ ha).mpr (by linarith)
  have hh := F.norm_point (F.P q) (F.Z q)
  rw [F.point_coord,abs_of_neg hz] at hh
  apply (h (neg_pos.mpr hz)).not_ge
  rw [mul_assoc,add_mul,one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) F.invNorm_nonneg)

namespace Oriented
variable (h : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
include h hX hf

theorem bounded_schedules (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ w : Schedule m, w.length ≤ N → w.Positive () →
      w.time () ≤ T → X.run w () 0 ≠ 0 → 0 < F.Z (X.run w () 0) + a*‖F.P (X.run w () 0)‖ := by
  apply uniform_slots
  intro n _ j
  have hr := mul_nonneg F.invNorm_nonneg (show 0 ≤ a⁻¹ + 1 by positivity)
  filter_upwards [h.word_terminal hX hf (slots_based j) hr] with t ht hp
  rw [X.run_pull]
  exact fun hn => strict_slope ha _ hn (ht hp)

theorem bounded_words (N : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ q, X.ByWord N T 0 q → q ≠ 0 → 0 < F.Z q + a*‖F.P q‖ := by
  filter_upwards [h.bounded_schedules hX hf N ha] with T ht
  rintro _ ⟨w,hn,hp,hs,rfl,_⟩
  exact ht w hn hp hs

end Oriented
end Frame
end STLC3
