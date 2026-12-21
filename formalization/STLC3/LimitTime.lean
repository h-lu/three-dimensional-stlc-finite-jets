/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NormalStrips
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

def unitTime (f : Family B D F i X univ K) (V : View H)
    (w : PlaneWeight) (j : Fin n) := Taylor.term (fun s => f.dur s j) (V.δ w (i j))

lemma span_nonneg (f : Family B D F i X univ K) (j : Fin n) : 0 ≤ f.span j :=
  along_le.mpr ((f.dur_nonneg.filter_mono tiny_le).mono fun _ hs => hs j)

lemma span_dead (hd : ¬ f.Live j) : f.span j = 0 :=
  along_eq.mpr ((f.dead_zero hd).filter_mono tiny_le)

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
namespace Weighted
variable (W : h.Weighted V ν l r w) (A : f.Scene b α μ R k) (hc : f.Common)
    (hr : AxisChoice.Ready F X)
include W A hc hr

lemma span (hj : h.InWindow l r j) : f.span j ≲ₐ V.factor w (i j) := by
  by_cases hh : f.Live j
  · exact W.span_bound A hc hr ⟨hj,hh⟩
  rw [span_dead hh]; exact no_size _

lemma time_order (hj : h.InWindow l r j) :
    Leading (V.δ w (i j)) (fun s => f.dur s j) (f.unitTime V w j) :=
  real_lead (component f.dur_analytic j) (W.span A hc hr hj)

lemma time_limit (hj : h.InWindow l r j) :
    Tendsto (fun s => f.dur s j/s^(V.δ w (i j))) (tiny : Filter ℝ)
      (𝓝 (f.unitTime V w j)) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using (W.time_order A hc hr hj).scaled.mono_left tiny_le

lemma time_nn (hj : h.InWindow l r j) : 0 ≤ f.unitTime V w j := by
  apply ge_of_tendsto (W.time_limit A hc hr hj)
  filter_upwards [tiny_pos,f.dur_nonneg.filter_mono tiny_le] with s hs ht
  exact div_nonneg (ht j) (pow_pos hs _).le

lemma time_pos (hj : h.InWindow l r j) :
    0 < f.unitTime V w j ↔ V.factor w (i j) ≲ₐ f.span j :=
  positive_iff (W.time_order A hc hr hj) (f.span_nonneg _)

lemma moving (hj : h.InWindow l r j) (ht : 0 < f.unitTime V w j) :
    f.Live j ∧ 0 < V.δ w (i j) := by
  have hp := (W.time_pos A hc hr hj).mp ht
  constructor
  · by_contra hn
    rw [span_dead hn] at hp
    obtain ⟨_,hh⟩ := hp
    simp [abs_of_pos (V.factor_pos w _),(V.factor_pos w _).not_ge] at hh
  have hx := W.time_order A hc hr hj
  by_contra! hn
  have he := Nat.eq_zero_of_le_zero hn
  rw [he] at hx
  exact ht.ne ((congrFun f.dur_zero j).symm.trans hx.value)

lemma moves (ht : GroupLimit X D B) (hl : l ≤ g.val) (hg : g.val < r) :
    ∃ x : Fin (h.count g), 0 < f.unitTime V w (h.index g x) := by
  obtain ⟨x,hx,_⟩ := W.positive_piece A hc hr ht hl hg
  exact ⟨x,(W.time_pos A hc hr (InWindow.index x hl hg)).mpr hx⟩

end Weighted
end Node
end Hierarchy.Family

end STLC3
