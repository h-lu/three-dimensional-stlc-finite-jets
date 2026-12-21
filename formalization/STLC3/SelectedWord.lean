/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StrictPairs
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

open Positions
variable {a : ℕ} {I : List (Label m)}
    {M N : System.Move} {α : ℝ} {u v : Plan m}


lemma coeffs_factors :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Factors K (f.coeffs s) ∧ ∀ r, 1 ≤ f.coeffs s r := by
  filter_upwards [f.germ.line] with s hs
  have hh : Valid (f.layer (f.theta,s)) := hs.1.1
  have hp := Hierarchy.factors f.box hh B
  have ht := hh.floor_pos n
  refine ⟨⟨fun r => div_pos (hp.1 _) ht,?_⟩,fun r =>
    (one_le_div ht).mpr (floor_le_price f.box hh B r)⟩
  intro k j h
  dsimp only [coeffs,multiplier]
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (hp.2 k j h) ht

lemma priced_shape (s : ℝ) : (f.priced s).shape = (f.word (f.theta,s)).shape :=
  shape_plan (fun _ => rfl)

variable {f}
lemma Node.priced (h : f.Node a I) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Located B D a I (f.priced s) := by
  filter_upwards [(vertical f.theta).eventually h.located,self_mem_nhdsWithin] with s hs hp
  exact (hs hp).of_shape (f.priced_shape s)

lemma nonidle (f : Family B D F i X univ K) (hB : 0 < B) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ¬(f.priced s).Idle := by
  obtain ⟨a,I,hn⟩ := f.node
  filter_upwards [hn.priced] with s hs hh
  obtain ⟨_,_,p,w,q,he,_,hw⟩ := hs
  rw [he,Plan.idle_append,Plan.idle_append] at hh
  exact hw.nonidle (Nat.mul_pos hB hB) hh.1.2

lemma Node.priced_design (hn : f.Node a I) (hr : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ p w v : Plan m,
      f.priced s = p ++ w ++ v ∧ p.length = a ∧ Stopped (B*B) I w ∧
      Design X (v.pull X (f.covector s) (w.finish X (p.finish X (f.start s))))
        (p.finish X (f.start s)) (f.price s) K (B*B) I w := by
  filter_upwards [f.coeffs_factors,hn.priced,hr.observe,f.tolerance_limit.eventually_lt_const P.pos]
    with s hf hs ho ht
  obtain ⟨o⟩ := ho
  obtain ⟨_,_,p,w,v,he,ha,hw⟩ := hs
  let D := P.assign i (f.coeffs s) o.lower
  have hd : D.L.Spread K := by
    rw [← o.forward.optimal.layout]
    exact hf.1.spread i (f.dur s)
  have hh : D.Optimal F b (f.price s) o.x (f.start s,o.weight) (p ++ w ++ v) :=
    he ▸ o.forward.optimal
  have hu : (p ++ w ++ v).time < D.T := he ▸ o.forward.time.trans ht
  exact ⟨p,w,v,he,ha,hw,stopped_design hh o.derivative hu o.pos hd
    (zero_lt_one.trans_le f.lower) hw⟩

theorem Realizes.small (hr : f.Realizes P Q b c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < f.price s ∧ (f.priced s).time < f.tolerance s ∧
      (f.priced s).cost < f.tolerance s ∧ ‖f.L s‖ ≤ b := by
  filter_upwards [hr.observe] with s hs
  obtain ⟨o⟩ := hs
  exact ⟨o.pos,o.forward.time,o.forward.cost,Frame.grad_bound
    ((P.assign i (f.coeffs s) o.lower).lipschitz F b (f.price s)).lipschitzOnWith
      (by simpa using o.near : o.x ∈ ball 0 (f.tolerance s)) o.derivative⟩

lemma Realizes.time_zero (hr : f.Realizes P Q b c) :
    Tendsto (fun s => (f.priced s).time) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  squeeze_zero' (hr.observe.mono fun _ ho => ho.some.forward.optimal.pos.time_nonneg)
    (hr.small.mono fun _ hs => hs.2.1.le) f.tolerance_limit

end Hierarchy.Family
end STLC3
