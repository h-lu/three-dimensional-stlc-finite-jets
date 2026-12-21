/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceCompare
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


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {M T : Value tiny} {θ : ℝ → ℝ} {d₀ : ℝ → State} {q : ℝ → Times n}


lemma retained (f : Family B D F i X univ K) (h : x < z) (y : Fin n) (q : ℝ → Times n) :
    f.levy (fun s => f.splice y z s (q s)) + f.paid x ≤
      f.levy f.dur + (f.paid y + f.levy q) := by
  rw [levy,paid_charge,levy,paid_charge,levy,← along_add,← along_add,← along_add,along_le]
  filter_upwards [f.dur_nonneg.filter_mono tiny_le,f.toll_pos.filter_mono tiny_le]
    with s hs ht
  simp only [splice,add_charge]
  have he : charge (f.toll s) (Times.last z.val (f.dur s)) +
      charge (f.toll s) ((Visit.after f x).pre s) ≤ charge (f.toll s) (f.dur s) := by
    rw [← add_charge]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (ht.1 j).le
    rw [Pi.add_apply,Times.last,Visit.after_pre]
    split_ifs <;> first | omega | simp [show 0 ≤ f.dur s j from hs j]
  linarith

lemma Scene.splice_compare (A : f.Scene b α μ R k) (h : (f.spot C z 0).Basic)
    (hm : M ≪ₐ 1) (hz : (f.spot C z 0).z ≲ₐ M) (hθ : along tiny θ ≲ₐ M)
    (hq : Tendsto q tiny (𝓝 0)) (hp : ∀ᶠ s in tiny, 0 ≤ q s)
    (hs : ∀ᶠ s in tiny, Supported y z (q s))
    (hy : y < z) (hx : x < z)
    (he : ∀ᶠ s in tiny, endpoint i X ((Visit.after f y).q s) (q s) =
      C.write (landing (f.spot C z 0) θ s)) :
    Slack ((f.spot C z 0).z+f.paid x) (along tiny θ+(f.paid y+f.levy q)) M := by
  have hh : ∀ᶠ s in tiny, endpoint i X (f.start s) (f.splice y z s (q s)) =
      f.exitMap C z (s,landing (f.spot C z 0) θ s) := by
    filter_upwards [f.splice_flow hy tiny_limit hq,hs,he] with s hf hd he'
    simp only [id_eq] at hf
    rw [hf (fun _ hk => hd _ (fun h => hk.not_gt h.1))
      (fun _ hk => hd _ (fun h => hk.not_gt h.2)),he']
    rfl
  obtain ⟨e,he',hr⟩ := A.exit_compare h hm hz hθ (f.splice_small y z hq) (f.splice_nn y z hp) hh
  exact ⟨e,he',by linarith only [hr,f.retained hx y q]⟩

end Hierarchy.Family

end STLC3
