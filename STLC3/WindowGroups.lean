/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Finset Power} {ν : Power}

lemma InWindow.group (hj : h.InWindow l r j) (hr : r ≤ B) (hv : f.Live j) :
    ∃ g : Fin B, l ≤ g.val ∧ g.val < r ∧ ∃ x : Fin (h.count g), h.index g x = j := by
  induction r with
  | zero =>
    exact ((not_lt_of_ge ((edge_mono f a (Nat.mul_le_mul_right B (Nat.zero_le l))).trans
      hj.1)) hj.2).elim
  | succ r ih =>
    by_cases he : j.val < edge f a (r*B)
    · obtain ⟨g,hl,hg,hx⟩ := ih ⟨hj.1,he⟩ (by omega)
      exact ⟨g,hl,by omega,hx⟩
    let g : Fin B := ⟨r,hr⟩
    have hl : l ≤ r := by
      by_contra! hn
      exact hj.2.not_ge ((edge_mono f a (Nat.mul_le_mul_right B hn)).trans hj.1)
    exact ⟨g,hl,Nat.lt_succ_self r,
      (h.indexed g).mpr ⟨(h.slot_iff g).mpr ⟨le_of_not_gt he,hj.2⟩,hv⟩⟩

lemma InWindow.between {j' t : Fin n} (hj : h.InWindow l r j)
    (hk : h.InWindow l r j') (he : t ∈ Icc j j') : h.InWindow l r t :=
  ⟨hj.1.trans he.1,lt_of_le_of_lt he.2 hk.2⟩

lemma index_lt {g' : Fin B} (h : f.Node a I) (he : g < g')
    (x : Fin (h.count g)) (y : Fin (h.count g')) : h.index g x < h.index g' y :=
  ((h.cell g x).2.trans_le (edge_mono f a (Nat.mul_le_mul_right B he))).trans_le
    (h.cell g' y).1

def groupCharge (h : f.Node a I) (g : Fin B) := (h.group g).raw.charge

lemma next_charge {g' : Fin B} (h : f.Node a I) (he : g'.val = g.val+1) :
    h.groupCharge g = grain^f.exponent * h.groupCharge g' := by
  rw [Scale.grain,← along_pow]
  apply along_eq.mpr
  filter_upwards [f.germ.line.filter_mono tiny_le] with s hs
  change f.scale (f.theta,s) (h.slot g _) =
    s^f.exponent * f.scale (f.theta,s) (h.slot g' _)
  rw [h.consecutive he,show f.layer (f.theta,s) f.depth = s^f.exponent from hs.1.2.1]

lemma earlier_charge {g' : Fin B} (h : f.Node a I) (he : g < g') :
    h.groupCharge g ≪ₐ h.groupCharge g' := by
  have hh (g j : Fin B) (ht : j.val = g.val+1) : h.groupCharge g ≪ₐ h.groupCharge j := by
    rw [h.next_charge ht]
    have he' : grain^f.exponent ≪ₐ 1 := by
      rw [Scale.grain,← along_pow]
      exact infinitesimal.mpr (f.germ.time_limit.mono_left tiny_le)
    exact he'.bounded _
  suffices ∀ k : ℕ, ∀ t : Fin B, t.val = k → g < t → h.groupCharge g ≪ₐ h.groupCharge t
      from this _ _ rfl he
  intro k
  induction k with
  | zero => intro t ht; omega
  | succ k ih =>
    intro t ht hg
    let j : Fin B := ⟨k,by omega⟩
    have hj := hh j t ht
    rcases (show g ≤ j by change g.val ≤ k; omega).eq_or_lt with hx|hx
    · rwa [hx]
    exact (ih j rfl hx).trans hj.weak

lemma slot_price (h : f.Node a I) (g : Fin B) (x : Fin (h.count g)) :
    f.slotCharge (h.index g x) ≲ₐ h.groupCharge g ∧
    h.groupCharge g ≲ₐ f.slotCharge (h.index g x) :=
  ⟨((h.group g).drawn ((h.group g).l x)).cost x,(h.group g).charge_cost x⟩

end Node
end Hierarchy.Family

end STLC3
