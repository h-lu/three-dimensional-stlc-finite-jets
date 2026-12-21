/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JoinError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame

variable (F : Frame) {x y p q r : State} {u : Plane} {a h e d z : ℝ}

/-- Height left after paying the plane correction from x to y. -/
def gain (a : ℝ) (x y : State) := F.Z y - F.Z x - a * ‖F.P x - F.P y‖

def penaltyNorm (a : ℝ) := ‖F.Z‖ + a * ‖F.P‖

lemma penaltyNorm_nonneg (ha : 0 ≤ a) : 0 ≤ F.penaltyNorm a := by
  unfold penaltyNorm
  positivity

lemma cost_le (ha : 0 ≤ a) (x : State) :
    F.Z x + a * ‖F.P x‖ ≤ F.penaltyNorm a * ‖x‖ := by
  have hz := F.Z.le_opNorm x
  rw [Real.norm_eq_abs] at hz
  unfold penaltyNorm
  rw [add_mul,mul_assoc]
  exact add_le_add ((le_abs_self _).trans hz) (mul_le_mul_of_nonneg_left (F.P.le_opNorm x) ha)

lemma projected_dist (p q : State) (u : Plane) :
    ‖F.P p - F.P q‖ ≤ ‖u-F.P p‖ + ‖u-F.P q‖ := by
  simpa only [dist_eq_norm,norm_sub_rev (F.P p) u] using dist_triangle (F.P p) u (F.P q)

lemma norm_dist (p q : State) (u : Plane) :
    ‖p-q‖ ≤ F.invNorm * (‖u-F.P p‖ + ‖u-F.P q‖ + |F.Z p-F.Z q|) := by
  have h := F.norm_point (F.P (p-q)) (F.Z (p-q))
  rw [point_coord,map_sub,map_sub] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (F.projected_dist p q u) le_rfl) F.invNorm_nonneg)

lemma gain_lower (ha : 0 ≤ a) (hp : ‖F.P p - F.P q‖ ≤ h)
    (he : ‖(x-y) - ((p-q) - F.vertical d)‖ ≤ e) :
    -(F.Z p-F.Z q)-a*h+d-F.penaltyNorm a*e ≤ F.gain a x y := by
  let r := (x-y) - ((p-q) - F.vertical d)
  have h₁ : F.Z r + a * ‖F.P r‖ ≤ F.penaltyNorm a * e :=
    (F.cost_le ha r).trans (mul_le_mul_of_nonneg_left he (F.penaltyNorm_nonneg ha))
  have hp' : F.P x - F.P y = (F.P p - F.P q) + F.P r := by
    simp [r]
  have hz' : F.Z r = F.Z x - F.Z y - (F.Z p-F.Z q-d) := by simp [r]
  unfold gain
  rw [hp']
  rw [hz'] at h₁
  linarith [mul_le_mul_of_nonneg_left
    ((norm_add_le (F.P p-F.P q) (F.P r)).trans (add_le_add hp le_rfl)) ha]

/-- A single constant multiplying total time and the sum of the
geometric errors at the join, independent of the number of positions. -/
def gainConstant (a K L H : ℝ) :=
  F.penaltyNorm a * (2*K*H + 2*L*(2*H+F.invNorm))

lemma gainConstant_nonneg (ha : 0 ≤ a) {K L H : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hH : 0 ≤ H) : 0 ≤ F.gainConstant a K L H := by
  have := F.invNorm_nonneg
  exact mul_nonneg (F.penaltyNorm_nonneg ha) (by positivity)

lemma gain_error {K L H w T S : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hH : 0 ≤ H) (hw : 0 ≤ w) (ht : 0 ≤ T) (hs : 0 ≤ S)
    (hh : 0 ≤ h) (hd : d ≤ H*w) (he : e ≤ F.invNorm * (h+|z|)) :
    F.penaltyNorm a * (K * (2*d) * T + L * (2*(2*d+e)) * S) ≤
      F.gainConstant a K L H * (T+S) * (|z|+h+w) := by
  let r := |z|+h+w
  have hr : 0 ≤ r := by unfold r; positivity
  have hinv := F.invNorm_nonneg
  have h₁ := hd.trans (mul_le_mul_of_nonneg_left
    (show w ≤ r by unfold r; linarith [abs_nonneg z]) hH)
  have h₂ := he.trans (mul_le_mul_of_nonneg_left
    (show h+|z| ≤ r by unfold r; linarith) hinv)
  have h₃ : 2*d+e ≤ (2*H+F.invNorm)*r := by linarith
  have hu : K * (2*d) * T ≤ K * (2*(H*r)) * (T+S) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK) (le_add_of_nonneg_right hs)
      ht (by positivity)
  have hv : L * (2*(2*d+e)) * S ≤ L * (2*((2*H+F.invNorm)*r)) * (T+S) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL) (le_add_of_nonneg_left ht)
      hs (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) (F.penaltyNorm_nonneg ha)).trans_eq ?_
  unfold gainConstant r
  ring


open STLC3.System

/-- The lower gain estimate used in the gap lemma. The two lifts differ
from the central lifts by d and e in the indicated directions.
A zero weight is allowed at either end. -/
theorem gain_test {m : ℕ} {X : System m} {B : Region X} {C : Region X.opposite}
    {U V : Control m} {T S : ℝ} {H w c : ℝ} (u : Plane)
    (h : Motion B U T x p) (h' : Motion C V S y q)
    (hu : Admissible U T) (hv : Admissible V S)
    (hT : 0 ≤ T) (hS : 0 ≤ S) (ht : T < B.horizon) (hs : S < C.horizon)
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hw : 0 ≤ w)
    (hd : ‖F.vertical d‖ ≤ H*w) (hde : c*w ≤ d+e)
    (hz : ‖x - F.vertical d‖ + B.M*T ≤ B.r)
    (hjoin : ‖x - F.vertical d‖ + B.M*T + C.M*S ≤ C.r) :
    ∃ r t, Motion B U T (x-F.vertical d) r ∧ Motion C V S t r ∧
      -(F.Z p-F.Z q)-a*(‖u-F.P p‖+‖u-F.P q‖)+c*w -
        F.gainConstant a B.K C.K H * (T+S) *
          (|F.Z p-F.Z q|+(‖u-F.P p‖+‖u-F.P q‖)+w) ≤
            F.gain a t (y+F.vertical e) := by
  obtain ⟨r,t,hr,ht',he⟩ := join_shift h h' hu hv hT hS ht hs hz hjoin
  refine ⟨r,t,hr,ht',?_⟩
  rw [sub_right_comm x (F.vertical d) x, sub_self,zero_sub,norm_neg] at he
  rw [show t-y-(p-q + -F.vertical d) =
    t-(y+F.vertical e)-(p-q-F.vertical (d+e)) by rw [map_add]; abel] at he
  have h₁ := F.gain_lower ha (F.projected_dist p q u) he
  have h₂ := F.gain_error ha B.Kpos.le C.Kpos.le hH hw hT hS
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hd (F.norm_dist p q u)
  exact le_trans (by linarith) h₁

end Frame
end STLC3
