/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VisitSplice
public import STLC3.ReplayPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K)

variable {f} {M N R : System.Move} {α : ℝ} {G : Stage F X Y α M N n n}

namespace Visit
variable (w : f.Visit) {d μ : ℝ} {k : ℕ}
open System.Cut

def price (s : ℝ) := f.price (w.base s)
def liftDist (s : ℝ) := ‖w.q s - w.raised s‖

lemma price_pos (h : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < w.price s :=
  (w.right.eventually h.small).mono fun _ hs => hs.1

lemma price_limit : Tendsto w.price (𝓝[>] 0) (𝓝 0) := by
  have ht := f.price_analytic.continuousAt.tendsto
  rw [f.price_zero] at ht
  exact ht.comp (w.right.mono_right nhdsWithin_le_nhds)

lemma liftDist_small (h : f.Realizes P Q b c) :
    Tendsto (fun s => w.liftDist s / w.price s) (𝓝[>] 0) (𝓝 0) := by
  have ht := (w.height_small h).mul_const ‖F.point 0 1‖
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [w.height_nonneg] with s hs
  rw [liftDist,raised,← sub_sub,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hs,
    price,div_mul_eq_mul_div]

lemma liftDist_budget (h : f.Realizes P Q b c) (hd : 0 < d) (L : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), L*w.liftDist s + f.tolerance (w.base s)*w.price s ≤ d*w.price s := by
  have ht := ((w.liftDist_small h).const_mul L).add (f.tolerance_limit.comp w.right)
  rw [mul_zero,zero_add] at ht
  filter_upwards [ht.eventually_le_const hd,w.price_pos h] with s he hp
  change L * (w.liftDist s / w.price s) + f.tolerance (w.base s) ≤ d at he
  rw [← mul_div_assoc,← le_sub_iff_add_le,div_le_iff₀ hp,sub_mul,le_sub_iff_add_le] at he
  exact he

lemma replay (hr : Pieces X F.Z μ R) (k : ℕ) (G : Stage F X Y α M N n n) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ τ ∈ Icc 0 r, ∀ y,
      R.many k (τ,w.raised t,y) →
      ∃ y', R.many k (G.left.T,w.q t,y') ∧ ‖y'‖ ≤ G.left.δ/2 ∧ ‖y'-y‖ ≤ 2*w.liftDist t := by
  have hd := G.left.chart.pos
  obtain ⟨r,h₀,hb⟩ := hr.replay k (show 0 < G.left.δ/8 by positivity)
  refine ⟨_,lt_min h₀ G.left.pos,?_⟩
  have hq := Motion.small_norm w.q_analytic.continuousAt w.q_zero (lt_min h₀
    (show 0 < G.left.δ/16 by positivity))
  have hw := Motion.small_norm w.raised_analytic.continuousAt w.raised_zero (lt_min h₀
    (show 0 < G.left.δ/16 by positivity))
  filter_upwards [(hq.and hw).filter_mono nhdsWithin_le_nhds] with t hh τ hτ y hy
  obtain ⟨hq',hq''⟩ := lt_min_iff.mp hh.1
  obtain ⟨hw',hw''⟩ := lt_min_iff.mp hh.2
  obtain ⟨hl,hs⟩ := hb ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩ hw'.le hy
  obtain ⟨y',hy',he⟩ := hs (w.q t) hq'.le
  refine ⟨y',hr.increasing.many k (hτ.2.trans (min_le_right _ _)) hy',?_,he⟩
  linarith only [hd,hq'',hw'',hl,he,norm_sub_le (w.q t) (w.raised t),norm_le_norm_sub_add y' y,
    norm_le_norm_sub_add y (w.raised t)]


/-- Uniform in the two small parameters. In particular they can be chosen
dependently and the insertion can depend on both of them. -/
theorem uniform_barrier (h : f.Realizes G.left G.right b c) (hb : α ≤ b)
    (hr : Pieces X F.Z μ R) (hg : G.Reserved (R.many k)) :
    ∃ r : ℝ, 0 < r ∧ ∀ d : ℝ, 0 < d → ∀ᶠ z in two, ∀ τ ∈ Icc 0 r, ∀ y,
      R.many k (τ,w.raised z.1,y) →
      F.gain α y (w.raised z.2) <
        d * (w.price z.1 + w.price z.2 + ‖y-w.raised z.2‖) := by
  obtain ⟨r,hr',hh⟩ := w.replay hr k G
  refine ⟨r,hr',?_⟩
  intro d hd
  have ht := w.liftDist_budget h hd (2*(d+F.penaltyNorm α))
  have hs := w.liftDist_budget h hd (d+F.penaltyNorm α)
  filter_upwards [w.barrier h hb hg hd,hh.prod_inl _,ht.prod_inl _,hs.prod_inr _,
    w.pos.prod_inl _,(w.price_pos h).prod_inl _] with ⟨t,s⟩ hu hv h₁ h₂ hp hp' τ hτ y hy
  obtain ⟨z,hz,hz',he⟩ := hv τ hτ y hy
  have ha := hu z hz' hz
  change F.gain α z (w.q s) < f.tolerance (w.base s)*w.price s + d*‖z-w.q s‖ at ha
  have hn := System.Study.gain_stable (F := F) (y := w.raised s) (y' := w.q s)
    G.penalty.le he (le_refl (w.liftDist s))
  have hl : ‖z-w.q s‖ ≤ 2*w.liftDist t + (‖y-w.raised s‖ + w.liftDist s) := by
    refine (norm_sub_le_norm_sub_add_norm_sub z y (w.q s)).trans (add_le_add he ?_)
    rw [liftDist,norm_sub_rev (w.q s)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h₀ : 0 ≤ f.tolerance (w.base t)*w.price t :=
    mul_nonneg (pow_nonneg hp.le _) hp'.le
  dsimp only at h₁ h₂ ⊢
  linarith only [ha,hn,h₁,h₂,h₀,mul_le_mul_of_nonneg_left hl hd.le]

theorem lifted_barrier (h : f.Realizes G.left G.right b c) (hb : α ≤ b)
    (hr : Pieces X F.Z μ R) (hg : G.Reserved (R.many k)) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in two, ∀ τ ∈ Icc 0 r, ∀ y,
      R.many k (τ,w.raised z.1,y) →
      F.gain α y (w.raised z.2) <
        d * (w.price z.1 + w.price z.2 + ‖y-w.raised z.2‖) := by
  obtain ⟨r,hr',hh⟩ := w.uniform_barrier h hb hr hg
  exact ⟨r,hr',hh d hd⟩

end Visit
end Hierarchy.Family
end STLC3
