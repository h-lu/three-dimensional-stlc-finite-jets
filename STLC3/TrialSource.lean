/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m n : ℕ} {X : System m} {D : PriceData X} {F : Frame} {b : ℝ≥0}
    {k ε l η : ℝ} {s : State × ℝ} {x : Plane} {w : Plan m}
    {i : Fin n → Label m} {j : Label m} {t ρ : Times n} {g : ℝ → Plane → ℝ}

open Times

def sourceLimit (F : Frame) (D : PriceData X) (b : ℝ≥0) (k η l : ℝ) :=
  D.B.M*η + (F.invNorm * (((1 + b) / k + 1) * (η*l)) + F.invNorm * (η+b*η))

lemma SmallCost.source_bound (h : SmallCost F D b x l k η s w) (hk : 0 < k) (hl : 0 ≤ l)
    (hz : D.value F b l 0 = 0) (hx : ‖x‖ < η) :
    ‖s.1‖ ≤ sourceLimit F D b k η l := by
  have hh := h.optimal.fits
  obtain ⟨p,hp,he,hb⟩ := hh.chart.valid hh.pos hh.time hh.size
  have h₁ := h.path_bound hk hl hz hx hp he hb (left_mem_Icc.mpr hh.pos.time_nonneg)
  rwa [hp.initial] at h₁

namespace Frame

def Tight (F : Frame) (D : PriceData X) (b : ℝ≥0) (k ε : ℝ) (ρ : Times n) (η : ℝ) :=
  F.Moderate D b k η ∧ η < ε ∧ (∀ l ∈ Ioo 0 η, sourceLimit F D b k η l < ε) ∧
    ∀ r, η * (ρ r/ε + F.loss D.B b * ((1+b)/k+1)*η) < 1

theorem tight_eventually (F : Frame) (D : PriceData X) (b : ℝ≥0) (k : ℝ) (hε : 0 < ε)
    (ρ : Times n) : ∀ᶠ η in 𝓝[>] (0:ℝ), F.Tight D b k ε ρ η := by
  have ha : ContinuousAt (fun p : ℝ × ℝ => sourceLimit F D b k p.1 p.2) (0,0) := by
    unfold sourceLimit
    fun_prop
  have hs := ha.eventually (gt_mem_nhds (show sourceLimit F D b k 0 0 < ε by
    simpa [sourceLimit] using hε))
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hs
  have hρ : ∀ᶠ η in 𝓝 (0:ℝ), ∀ r, η * (ρ r/ε + F.loss D.B b * ((1+b)/k+1)*η) < 1 :=
    eventually_all.mpr fun r => (show ContinuousAt (fun η : ℝ =>
      η * (ρ r/ε + F.loss D.B b * ((1+b)/k+1)*η)) 0 by fun_prop).eventually
        (gt_mem_nhds (by simp))
  filter_upwards [F.moderate_eventually D b k,Ioo_mem_nhdsGT hε,Ioo_mem_nhdsGT hd,
    hρ.filter_mono nhdsWithin_le_nhds] with η hh he ht hr
  refine ⟨hh,he.2,?_,hr⟩
  intro l hl
  apply hd' (y := (η,l))
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_pos ht.1,abs_of_pos hl.1]
  exact ⟨ht.2,hl.2.trans ht.2⟩

theorem Violation.trial (h : F.Violation D g b j η l x)
    (hk : 0 < k) (hε : 0 < ε) (he : F.Tight D b k ε ρ η)
    (hz : D.value F b l 0 = 0) (hc : SmallCost F D b x l k η s (plan i ρ t)) :
    let L := fderiv ℝ (D.value F b l) x
    ‖L‖ ≤ b ∧ Trial F i X j l ρ s.1 L t ε := by
  have hx : x ∈ ball 0 η := by simpa using h.point
  have hb := graph_bound (D.lipschitz F b l).lipschitzOnWith hz hx
  have hv := (F.norm_point x (D.value F b l x)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h.point.le
      (hb.trans (mul_le_mul_of_nonneg_left h.point.le b.coe_nonneg))) F.invNorm_nonneg).trans
        he.1.2.2.1)
  have hL := grad_bound (D.lipschitz F b l).lipschitzOnWith hx h.deriv.hasFDerivAt
  have ht := hc.time.trans_le he.1.2.1
  refine ⟨hL,⟨h.price.1,h.price.2.trans he.2.1⟩,?_,
    (hc.source_bound hk h.price.1.le hz h.point).trans_lt (he.2.2.1 _ h.price),
    critical hc.optimal ht h.deriv.hasFDerivAt,marginal hc.optimal ht h.deriv.hasFDerivAt,?_⟩
  · rw [← Times.time (i := i) (ρ := ρ)]
    exact hc.time.trans he.2.1
  intro r
  have h₁ := hc.terminal_error hk h.price.1.le hv hL j
  rw [Times.finish] at h₁
  have hi : ρ r/ε + F.loss D.B b * ((1+b)/k+1)*η < η⁻¹ := by
    rw [← one_div,lt_div_iff₀ he.1.1,mul_comm]
    exact he.2.2.2 r
  rw [mul_comm ε,← div_lt_iff₀ hε,mul_div_assoc]
  linarith [mul_lt_mul_of_pos_right hi h.price.1,h.bad]

end Frame
end STLC3
