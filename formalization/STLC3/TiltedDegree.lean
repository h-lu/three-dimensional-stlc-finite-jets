/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TiltedJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.FlowWord
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {i j : Label m} {ν : Power} {κ : Type}
open MonotoneChart
variable {k : ℕ} {b : Bool}

namespace Lens
variable (C : Lens V)

open Taylor
variable {w : PlaneWeight} {L : ℕ}

lemma allows_of_order {a : ℝ × ℝ → ℝ} (w : PlaneWeight)
    (ha : ∀ n, term (fun x => a (x,0)) n ≠ 0 → ∃ k, V.order i = some k ∧ k ≤ n) :
    w.Allows (V.δ w i) w.y a := by
  intro n l hn
  by_cases hl : l = 0
  · subst l
    obtain ⟨k,ho,hk⟩ := ha n hn
    simp only [PlaneWeight.level,View.δ,ho,mul_zero,add_zero]
    exact (w.side_lower _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)
  exact le_trans (Nat.le_mul_of_pos_right w.y (Nat.pos_of_ne_zero hl)) (Nat.le_add_left ..)

lemma transverse_bound (hr : AxisChoice.Ready F X) (w : PlaneWeight) (i : Label m) :
    w.Allows (V.δ w i) w.y (fun v => C.f i (v.1,v.2,0)) ∧
      w.Allows (V.δ w i) w.y (C.G i) := by
  cases ho : V.order i with
  | none =>
    have hf : (fun x => C.f i (x,0)) =ᶠ[𝓝 0] (fun _ => 0) :=
      (C.axis_zero hr ho).mono fun _ h => h.1
    have hg : (fun x => C.g i (x,0)) =ᶠ[𝓝 0] (fun _ => 0) :=
      (C.axis_zero hr ho).mono fun _ h => h.2
    exact ⟨allows_of_order w fun n hn => (hn ((term_congr hf n).trans
      (leading_term (Leading.zero _)))).elim,allows_of_order w fun n hn =>
        (hn ((term_congr hg n).trans (leading_term (Leading.zero _)))).elim⟩
  | some k =>
    obtain ⟨_,_,_,hf,hg⟩ := C.axis_order hr ho
    exact ⟨allows_of_order w fun n hn =>
      ⟨k,ho,le_of_not_gt fun he => hn (leading_term (hf.mono he))⟩,
      allows_of_order w fun n hn =>
      ⟨k,ho,le_of_not_gt fun he => hn (leading_term (hg.mono he))⟩⟩

lemma axial_bound (w : PlaneWeight) (i : Label m) :
    w.Allows (V.δ w i) w.x (fun v => C.u i (v.1,v.2,0)) := by
  intro n l hn
  unfold PlaneWeight.level
  by_cases hl : l = 0
  · by_cases hk : n = 0
    · subst l n
      have h : X.vertex i 0 ≠ 0 := fun he => hn (C.still he).1
      exact ((w.lower h _).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
    exact ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)).trans (Nat.le_add_left ..)).trans
      (Nat.le_add_right ..)
  exact w.sorted.trans ((Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hl)).trans
    (Nat.le_add_left ..))

lemma G_ref : ∀ᶠ v in 𝓝 (0:ℝ × ℝ), C.G V.ref.val v = 0 := by
  have ht : Tendsto (fun v : ℝ × ℝ => (v.1,v.2,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)
  filter_upwards [ht.eventually C.ref_vector] with v hv
  exact congrArg (fun z : Space => z.2.2) hv

end Lens
end FastSector

end STLC3
