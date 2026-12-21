/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GaugeChecked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame Tame.Radius Tame.Preparation
variable {a b c d x y z : Value tiny}

lemma positive_shadow (hx : 0 < x) (hb : x ≲ₐ 1) (hu : 1 ≲ₐ x) :
    ∃ a : ℝ, 0 < a ∧ x - scalar tiny a ≪ₐ 1 := by
  obtain ⟨q,rfl⟩ := choose_value x
  obtain ⟨C,_,hc⟩ := at_most hb
  have hm : Icc 0 C ∈ (Ultrafilter.map q tiny : Filter ℝ) := by
    rw [Ultrafilter.coe_map,mem_map]
    change ∀ᶠ s in tiny, q s ∈ Icc 0 C
    exact ((along_pos.mp hx).and hc).mono fun _ hs => ⟨hs.1.le,hs.2⟩
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ha
  have he : along tiny q - scalar tiny a ≪ₐ 1 :=
    infinitesimal.mpr (by simpa only [sub_self] using
      (show Tendsto q (tiny : Filter ℝ) (𝓝 a) from ha).sub (tendsto_const_nhds (x := a)))
  exact ⟨a,scalar_pos.mp (positive_close (he.reverse.trans hu) hx),he⟩

lemma finite_total {ι : Type} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, along tiny (f i) ≲ₐ x) : along tiny (fun s => ∑ i, f i s) ≲ₐ x := by
  classical
  suffices ∀ A : Finset ι, along tiny (fun s => ∑ i ∈ A, f i s) ≲ₐ x from this _
  intro A
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,along_zero] using! no_size x
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi,along_add]
    exact (h i).add ih

end Scale

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}
variable {T : Gauge κ} {B : Set κ}

namespace Calibrated
variable (h : G.Calibrated T o)
include h

lemma coefficients (he : ¬ (T.marked G).Nonempty) :
    ∃ A : κ → ℝ, (∀ b, 0 < A b) ∧ ∀ i u, Inside u →
      T.speed G i u (G.l i) - scalar tiny (A (G.l i)) ≪ₐ 1 := by
  have hl (b : κ) : ∃ a : ℝ, 0 < a ∧ ∀ i u, Inside u → G.l i = b →
      T.speed G i u (G.l i) - scalar tiny a ≪ₐ 1 := by
    obtain ⟨j,rfl⟩ := h.occurs b
    obtain ⟨a,ha,hh⟩ := positive_shadow (h.moving_speed j left_in) (h.speed_bound j left_in _)
      (h.high j left_in (fun hj => he ⟨_,hj⟩))
    exact ⟨a,ha,fun i _ hu hi => (h.uniform i j _ _ hu left_in hi).step hh⟩
  choose A hp ha using hl
  exact ⟨A,hp,fun i _ hu => ha _ i _ hu rfl⟩

lemma total_width (he : ¬ (T.marked G).Nonempty) (B : Set κ) :
    (T.portion G B).T ≲ₐ along tiny (T.portion G B).σ := by
  have heq : along tiny (T.portion G B).σ = T.σ := h.σactual
  rw [heq]
  apply finite_total (f := fun i => (T.seg G i).span)
  intro i
  have hh := h.high i left_in (fun hi => he ⟨_,hi⟩)
  have ht := hh.mul_left (along tiny (T.seg G i).span)
  rw [mul_one] at ht
  exact ht.trans (h.budget_at i left_in)

lemma maximum_clock [Fintype κ] : ∃ c, ∀ b, T.d b ≲ₐ T.d c := by
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ T.d ⟨T.e,Finset.mem_univ _⟩
  exact ⟨c,fun b => below (h.dpos b).le (hc b (Finset.mem_univ b))⟩

end Calibrated
end Transport.FlowWord

end STLC3
