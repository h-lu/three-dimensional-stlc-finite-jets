/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Turn
lemma nonzero_interval {t : ℝ} {g : ℝ → ℝ} (hp : 0 < g 0)
    (hc : ContinuousOn g (Icc 0 t)) (hn : ∀ u ∈ Icc 0 t, g u ≠ 0) :
    ∀ u ∈ Icc 0 t, 0 < g u := by
  intro u hu
  by_contra! he
  obtain ⟨v,hv,hv'⟩ := isPreconnected_Icc.intermediate_value hu
    (left_mem_Icc.mpr (hu.1.trans hu.2)) hc (show (0:ℝ) ∈ Icc (g u) (g 0) from ⟨he,hp.le⟩)
  exact hn v hv hv'

lemma same_sign {x y z : ℝ} (hx : 0 < x*y) (hz : 0 < y*z) : 0 < x*z := by
  have h : 0 < (x*z)*(y*y) := by convert mul_pos hx hz using 1; ring
  exact pos_of_mul_pos_left h (mul_self_nonneg _)

lemma signed_germ {g : ℝ → ℝ} (ha : AnalyticAt ℝ g 0) (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), g s ≠ 0) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s) ∨ ∀ᶠ s in 𝓝[>] (0:ℝ), g s < 0 := by
  obtain ⟨_,u,hu,h⟩ := Leading.exists_of_nonzero ha (by
    intro he
    obtain ⟨s,hs,hs'⟩ := (hn.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact hs hs')
  rcases lt_or_gt_of_ne hu with hh|hh
  · exact .inr ((h.neg.pos (neg_pos.mpr hh)).mono fun _ hs => neg_pos.mp hs)
  exact .inl (h.pos hh)
end Turn

namespace Hierarchy.Family
open Times Param Hinge Turn
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    {M N R : System.Move} {α μ : ℝ} {H : Stage F X X.opposite α M N n n}
    {k : ℕ} {π : State → Plane} {J : State → Projector}
    (f : Family B D F i X univ K) (j : Fin n)

open STLC3.System STLC3.System.Cut Positions
variable {S U : ℝ → Set State} {Z : Axis} {T : ℝ} {R' : System.Move}

open Classical in
def turnSign : ℝ :=
  if ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.sweep j (fun _ => F.P) (s,0) then 1 else -1

lemma turn_cases : f.turnSign j = 1 ∨ f.turnSign j = -1 := by unfold turnSign; split <;> simp
lemma sign_ne : f.turnSign j ≠ 0 := by rcases f.turn_cases j with h|h <;> simp [h]

lemma sweep_cont (hJ : AnalyticAt ℝ J 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ContinuousOn (fun r => f.sweep j J (s,r)) (Icc 0 (f.dur s j)) := by
  have hh := shrink f j (p := fun z => AnalyticAt ℝ (f.sweep j J) z)
    ((f.sweep_analytic j hJ).eventually_analyticAt.mono fun _ ha _ => ha)
  filter_upwards [hh] with s hs r hr
  exact ((hs r hr).continuousAt.comp (f := fun r => (s,r))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

variable {f j}
namespace Scene
variable (A : f.Scene b α μ R k)
include A

lemma sign_entry (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.turnSign j * f.sweep j (fun _ => F.P) (s,0) := by
  have ha : AnalyticAt ℝ (fun s => f.sweep j (fun _ => F.P) (s,0)) 0 :=
    (f.sweep_analytic j (J := fun _ => F.P) analyticAt_const).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hn : ∀ᶠ s in 𝓝[>] (0:ℝ), f.sweep j (fun _ => F.P) (s,0) ≠ 0 := by
    filter_upwards [A.sweep_nonzero hj,f.dur_nonneg] with s hs ht
    exact hs _ (left_mem_Icc.mpr (ht j))
  unfold turnSign
  split
  · simpa
  next h =>
    filter_upwards [(signed_germ ha hn).resolve_left h] with s hs
    simpa

theorem sign_slot (hj : f.Live j) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      0 < f.turnSign j * f.sweep j (fun _ => F.P) (s,r) := by
  filter_upwards [A.sign_entry hj,A.sweep_nonzero hj,
    f.sweep_cont j (J := fun _ => F.P) analyticAt_const] with s hs hn hc
  exact nonzero_interval (g := fun r => f.turnSign j * f.sweep j (fun _ => F.P) (s,r))
    hs (continuousOn_const.mul hc) (fun r hr => mul_ne_zero (f.sign_ne j) (hn r hr))

theorem sign_projection (hj : f.Live j) (hπ : AnalyticAt ℝ π 0)
    (hz : fderiv ℝ π 0 (F.point 0 1) = 0) (hπ' : Turn.area F (fderiv ℝ π 0) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r ∈ Icc 0 (f.dur s j),
      0 < f.turnSign j * Turn.area F (fderiv ℝ π 0) * f.sweep j (fderiv ℝ π) (s,r) := by
  filter_upwards [A.sign_slot hj,A.project_slot hj hπ hz hπ'] with s hs ht r hr
  have h := (ht r hr).1
  rw [mul_comm (Turn.area F _),mul_assoc] at h
  rw [mul_assoc]
  exact same_sign (hs r hr) h

end Scene
end Hierarchy.Family
end STLC3
