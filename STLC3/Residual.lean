/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Comparison
public import STLC3.Vertices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


/-- Any fixed linear coordinates, including horizontal shears. -/
abbrev Frame := State ≃L[ℝ] Plane × ℝ
namespace Frame

variable (F : Frame) {m : ℕ} {X : System m} {u : Input m} {b : ℝ≥0}
    {x v : Plane} {q : State} {G : Plane → ℝ} {c α : ℝ} {D : Plane →L[ℝ] ℝ}

def P : State →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ Plane ℝ).comp F.toContinuousLinearMap

def Z : State →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Plane ℝ).comp F.toContinuousLinearMap

def point (x : Plane) (z : ℝ) : State := F.symm (x,z)

@[simp] lemma P_point (x : Plane) (z : ℝ) : F.P (F.point x z) = x := by
  change (F (F.symm (x,z))).1 = x
  rw [F.apply_symm_apply]

@[simp] lemma Z_point (x : Plane) (z : ℝ) : F.Z (F.point x z) = z := by
  change (F (F.symm (x,z))).2 = z
  rw [F.apply_symm_apply]

@[simp] lemma point_coord (q : State) : F.point (F.P q) (F.Z q) = q :=
  F.symm_apply_apply q

def invNorm := ‖F.symm.toContinuousLinearMap‖

lemma invNorm_nonneg : 0 ≤ F.invNorm := norm_nonneg _

lemma norm_point (x : Plane) (z : ℝ) : ‖F.point x z‖ ≤ F.invNorm * (‖x‖ + |z|) := by
  refine (F.symm.toContinuousLinearMap.le_opNorm (x,z)).trans
    (mul_le_mul_of_nonneg_left ?_ F.invNorm_nonneg)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

lemma dist_point (q : State) (v : Plane) (z : ℝ) :
    ‖q - F.point (F.P q + v) z‖ ≤ F.invNorm * (‖v‖ + |F.Z q - z|) := by
  have he : q - F.point (F.P q + v) z = F.point (-v) (F.Z q - z) := by
    apply F.injective
    unfold point
    rw [map_sub, F.apply_symm_apply, F.apply_symm_apply]
    ext
    · change (F.P q - (F.P q + v)) _ = (-v) _
      rw [sub_add_cancel_left]
    · rfl
  rw [he]
  simpa only [norm_neg] using F.norm_point (-v) (F.Z q-z)

def normal (D : Plane →L[ℝ] ℝ) := F.Z - D.comp F.P

lemma normal_bound (hD : ‖D‖ ≤ b) : ‖F.normal D‖ ≤ ‖F.Z‖ + b * ‖F.P‖ :=
  (norm_sub_le _ _).trans (add_le_add le_rfl ((D.opNorm_comp_le F.P).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))))

/-- The residual (3.1), expressed on the original fields even after shearing. -/
def residual (D : Plane →L[ℝ] ℝ) (V : Field) (x : Plane) (z : ℝ) :=
  F.normal D (V (F.point x z))

variable {F}
lemma lower_of_vertices {L : State →L[ℝ] ℝ} (hu : InCube u)
    (h : ∀ j, α ≤ L (X.vertex j q)) : α ≤ L (X.velocity u q) := by
  have hw := weight_simplex hu
  rw [X.velocity_eq_vertices hu q, map_sum]
  calc
    α = ∑ j, weight u j * α := by rw [← Finset.sum_mul, hw.sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => by
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h j) (hw.nonneg _))

lemma grad_bound (hg : LipschitzOnWith b G (ball 0 c))
    (hx : x ∈ ball 0 c) (hd : HasFDerivAt G D x) : ‖D‖ ≤ b := by
  apply hd.le_of_lip' b.coe_nonneg
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hg.norm_sub_le_of_le hy hx le_rfl

lemma graph_bound (hg : LipschitzOnWith b G (ball 0 c)) (h₀ : G 0 = 0)
    (hx : x ∈ ball 0 c) : |G x| ≤ b * ‖x‖ := by
  have hc : 0 < c := (dist_nonneg (x := x) (y := 0)).trans_lt hx
  have h := hg.dist_le_mul _ hx _ (mem_ball_self hc)
  simpa only [h₀, dist_zero_right, Real.norm_eq_abs] using h

def loss (F : Frame) (B : X.Region) (b : ℝ≥0) :=
  (‖F.Z‖ + b * ‖F.P‖) * B.K * F.invNorm

lemma loss_nonneg (F : Frame) (B : X.Region) (b : ℝ≥0) : 0 ≤ F.loss B b :=
  mul_nonneg (mul_nonneg (by positivity) B.Kpos.le) F.invNorm_nonneg

/-- The estimate at a shifted projection includes both the height difference
and the size of the shift. -/
lemma lower_shifted (B : X.Region) (hu : InCube u) (hq : ‖q‖ ≤ B.r) (hD : ‖D‖ ≤ b)
    (hp : ‖F.point (F.P q + v) (G (F.P q + v))‖ ≤ B.r)
    (hres : ∀ j, -α ≤ F.residual D (X.vertex j) (F.P q + v) (G (F.P q + v))) :
    -(F.loss B b * |F.Z q - G (F.P q + v)| + (α + F.loss B b * ‖v‖)) ≤
      F.normal D (X.velocity u q) := by
  let p := F.point (F.P q + v) (G (F.P q + v))
  have hi : -α ≤ F.normal D (X.velocity u p) := lower_of_vertices hu hres
  have he : ‖F.normal D (X.velocity u q - X.velocity u p)‖ ≤
      F.loss B b * (‖v‖ + |F.Z q - G (F.P q + v)|) := by
    refine ((F.normal D).le_opNorm _).trans ?_
    refine (mul_le_mul (F.normal_bound hD)
      ((B.lip hu hq hp).trans (mul_le_mul_of_nonneg_left (F.dist_point _ _ _) B.Kpos.le))
      (norm_nonneg _) (by positivity)).trans ?_
    unfold loss
    exact le_of_eq (by ring)
  rw [map_sub, Real.norm_eq_abs, abs_le] at he
  linarith [he.1]

end Frame
end STLC3
