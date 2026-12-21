/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m} {D A : PriceData X} {B : PriceData X.opposite}
  {F : Frame} {b : ℝ≥0} {x : Plane} {l k ε : ℝ} {s r : State × ℝ} {w v : Plan m}

/-- The part of the small-cost inequalities associated with one minimizer. -/
structure SmallCost (F : Frame) (D : PriceData X) (b : ℝ≥0) (x : Plane)
    (l k ε : ℝ) (s : State × ℝ) (w : Plan m) : Prop where
  optimal : D.Optimal F b l x s w
  cost : w.cost < ε
  distance : k * (‖x - F.P (w.finish X s.1)‖ + s.2) < ε*l

theorem Frame.Separated.small_cost (h : F.Separated A B b k) (hk : 0 ≤ k) (hl : 0 < l)
    (hg : F.gap A B b l x < ε*l)
    (ha : A.Optimal F b l x s w) (hb : B.Optimal F.flip b l x r v) :
    SmallCost F A b x l k ε s w ∧ SmallCost F.flip B b x l k ε r v := by
  obtain ⟨_,hc,hd⟩ := h.small hk hl hg ha.minimizes hb.minimizes
  change w.cost + v.cost < ε at hc
  have h₁ := ha.pos.time_nonneg.trans ha.time_le_cost
  have h₂ := hb.pos.time_nonneg.trans hb.time_le_cost
  have h₃ := A.weights _ ha.source
  have h₄ := B.weights _ hb.source
  have h₅ := norm_nonneg (x-F.P (w.finish X s.1))
  have h₆ := norm_nonneg (x-F.P (v.finish X.opposite r.1))
  simp only [Frame.planeDist,Plan.record] at hd
  refine ⟨⟨ha,by linarith,?_⟩,⟨hb,by linarith,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith) hk).trans_lt hd
  · rw [Frame.flip_P]
    exact (mul_le_mul_of_nonneg_left (by linarith) hk).trans_lt hd

namespace SmallCost

lemma time (h : SmallCost F D b x l k ε s w) : w.time < ε :=
  h.optimal.time_le_cost.trans_lt h.cost

lemma near (h : SmallCost F D b x l k ε s w) (hk : 0 < k) (hl : 0 ≤ l) :
    ‖x - F.P (w.finish X s.1)‖ + |F.Z (w.finish X s.1) - D.value F b l x| ≤
      ((1 + b) / k + 1) * (ε*l) := by
  let R := ‖x-F.P (w.finish X s.1)‖
  have hr : 0 ≤ R := norm_nonneg _
  have hd : R ≤ ε*l/k := by
    rw [le_div_iff₀ hk,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (D.weights s h.optimal.source)) hk.le).trans h.distance.le
  have he : F.Z (w.finish X s.1) + b*R + l*w.cost = D.value F b l x := h.optimal.eq
  have hc := h.optimal.pos.time_nonneg.trans h.optimal.time_le_cost
  have hz : F.Z (w.finish X s.1) - D.value F b l x ≤ 0 := by
    linarith [mul_nonneg b.coe_nonneg hr,mul_nonneg hl hc]
  rw [abs_of_nonpos hz]
  have hu := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+(b:ℝ) by positivity)
  rw [show (1+(b:ℝ))*(ε*l/k) = (1+(b:ℝ))/k*(ε*l) by ring] at hu
  change R + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left h.cost.le hl]

lemma end_bound (h : SmallCost F D b x l k ε s w) (hk : 0 < k) (hl : 0 ≤ l) :
    ‖w.finish X s.1 - F.point x (D.value F b l x)‖ ≤
      F.invNorm * (((1 + b) / k + 1) * (ε*l)) := by
  have he := F.norm_dist (w.finish X s.1) (F.point x (D.value F b l x)) x
  rw [Frame.Z_point,Frame.P_point,sub_self,norm_zero,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h.near hk hl) F.invNorm_nonneg)


lemma terminal_error (h : SmallCost F D b x l k ε s w) (hk : 0 < k) (hl : 0 ≤ l)
    (hv : ‖F.point x (D.value F b l x)‖ ≤ D.B.r)
    {L : Plane →L[ℝ] ℝ} (hL : ‖L‖ ≤ b) (j : Label m) :
    F.normal L (X.vertex j (w.finish X s.1)) -
      F.residual L (X.vertex j) x (D.value F b l x) ≤
        F.loss D.B b * ((1 + b)/k + 1) * (ε*l) := by
  let q := w.finish X s.1
  let p := F.point x (D.value F b l x)
  have hq : ‖q‖ ≤ D.B.r := h.optimal.fits.bound.trans
    (h.optimal.fits.size.trans D.chart.rad.le)
  have hh := D.B.lip (corner_cube j) hq hv
  have hu := hh.trans (mul_le_mul_of_nonneg_left (h.end_bound hk hl) D.B.Kpos.le)
  have he := ((F.normal L).le_opNorm (X.vertex j q - X.vertex j p)).trans
    (mul_le_mul (F.normal_bound hL) hu (norm_nonneg _) (by positivity))
  rw [map_sub,Real.norm_eq_abs] at he
  exact ((le_abs_self _).trans he).trans_eq (by unfold Frame.loss; ring)

lemma path_bound (h : SmallCost F D b x l k ε s w) (hk : 0 < k) (hl : 0 ≤ l)
    (hz : D.value F b l 0 = 0) (hx : ‖x‖ < ε)
    {q : ℝ → State} (hq : X.Solves (w.schedule.play ()).val s.1 w.time q)
    (he : q w.time = w.finish X s.1) (hb : ∀ t ∈ Icc 0 w.time, ‖q t‖ ≤ D.B.r)
    {t : ℝ} (ht : t ∈ Icc 0 w.time) :
    ‖q t‖ ≤ D.B.M*ε + (F.invNorm * (((1 + b) / k + 1) * (ε*l)) +
      F.invNorm * (ε+b*ε)) := by
  have hd := hq.step D.B ((w.schedule.play ()).admissible _) hb
    (right_mem_Icc.mpr h.optimal.pos.time_nonneg) ht
  rw [he,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hd
  have hs := hd.trans (mul_le_mul_of_nonneg_left (show -(t-w.time) ≤ ε by
    linarith [ht.1,h.time]) D.B.Mpos.le)
  have hz' := Frame.graph_bound (D.lipschitz F b l).lipschitzOnWith hz
    (show x ∈ ball 0 ε by simpa)
  have hp := (F.norm_point x (D.value F b l x)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hx.le
      (hz'.trans (mul_le_mul_of_nonneg_left hx.le b.coe_nonneg))) F.invNorm_nonneg)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hs
    ((norm_le_norm_sub_add _ _).trans (add_le_add (h.end_bound hk hl) hp)))

end SmallCost

namespace Frame

variable {g : ℝ → Plane → ℝ} {j : Label m}

def Moderate (F : Frame) (D : PriceData X) (b : ℝ≥0) (k ε : ℝ) :=
  0 < ε ∧ ε ≤ D.T ∧ F.invNorm * (ε + b*ε) ≤ D.B.r ∧
  ∀ i ∈ D.L, ε * (i.2 + F.loss D.B b * ((1+b)/k+1)*ε) < 1

lemma moderate_eventually (F : Frame) (D : PriceData X) (b : ℝ≥0) (k : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), F.Moderate D b k ε := by
  have h₁ : ∀ᶠ ε in 𝓝 (0:ℝ), F.invNorm * (ε + b*ε) ≤ D.B.r :=
    (show ContinuousAt (fun ε : ℝ => F.invNorm * (ε + b*ε)) 0 by
      fun_prop).tendsto.eventually_le_const (by simpa using D.B.rpos)
  have h₂ : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i ∈ D.L, ε * (i.2 + F.loss D.B b * ((1+b)/k+1)*ε) < 1 := by
    apply D.L.finite_toSet.eventually_all.mpr
    intro i _
    exact (show ContinuousAt (fun ε : ℝ =>
      ε * (i.2 + F.loss D.B b * ((1+b)/k+1)*ε)) 0 by fun_prop).eventually
        (gt_mem_nhds (by simp))
  filter_upwards [Ioo_mem_nhdsGT D.pos, h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds] with ε hε h₁ h₂
  exact ⟨hε.1,hε.2.le,h₁,h₂⟩

/-- At the actual endpoint the violating pairing beats the price of
every position, for all sufficiently small tolerances at fixed factors. -/
theorem Violation.terminal (h : F.Violation D g b j ε l x)
    (hk : 0 < k) (he : F.Moderate D b k ε) (hz : D.value F b l 0 = 0)
    (hc : SmallCost F D b x l k ε s w) (i) (hi : i ∈ D.L) :
    F.normal (fderiv ℝ (D.value F b l) x) (X.vertex j (w.finish X s.1)) < -(l*i.2) := by
  have hx : x ∈ ball 0 ε := by simpa using h.point
  have hb := graph_bound (D.lipschitz F b l).lipschitzOnWith hz hx
  have hv := (F.norm_point x (D.value F b l x)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h.point.le
      (hb.trans (mul_le_mul_of_nonneg_left h.point.le b.coe_nonneg))) F.invNorm_nonneg).trans
        he.2.2.1)
  have hL := grad_bound (D.lipschitz F b l).lipschitzOnWith hx h.deriv.hasFDerivAt
  have h₁ := hc.terminal_error hk h.price.1.le hv hL j
  have hi' : i.2 + F.loss D.B b * ((1+b)/k+1)*ε < ε⁻¹ := by
    rw [← one_div,lt_div_iff₀ he.1,mul_comm]
    exact he.2.2.2 i hi
  linarith [mul_lt_mul_of_pos_right hi' h.price.1,h.bad]

end Frame
end STLC3
