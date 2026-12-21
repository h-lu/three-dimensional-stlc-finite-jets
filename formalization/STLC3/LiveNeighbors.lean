/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StrictCost
public import STLC3.SegmentPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α : Type} {u : Ultrafilter α} {s : α → ℝ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] 
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale


structure Adjoins (f : Family B D F i X univ K) (j k : Fin n) : Prop where
  lt : j < k
  before : f.Live j
  next : f.Live k
  gap : ∀ l, j < l → l < k → ¬ f.Live l

lemma toll_strict (f : Family B D F i X univ K) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), StrictMono (f.toll s) := by
  filter_upwards [(vertical f.theta).eventually f.local_conditions,self_mem_nhdsWithin]
    with s hs hs' j k hj
  have h := hs hs'
  have hp := h.2.1
  exact mul_lt_mul_of_pos_left ((le_mul_of_one_le_left (hp.1 j).le f.lower).trans_lt
    (hp.2 j k hj)) h.2.2.2.2.2.price.1

namespace Adjoins
variable (h : f.Adjoins j k)
include h

lemma different : i j ≠ i k := by
  intro he
  obtain ⟨s,⟨hq,hp⟩,hj,hk,ht⟩ := ((f.common_endpoint j h.lt h.gap).and
    ((f.price_end j h.before).and ((f.segment_price k h.next).and f.toll_strict))).exists
  have hy := hk 0 (left_mem_Icc.mpr zero_le_one)
  rw [Sheet.payment,hq,hp,he] at hj
  rw [Sheet.payment] at hy
  exact (ht h.lt).ne (neg_injective (hj.symm.trans hy))

lemma vanishes :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ l, j < l → l < k → f.dur s l = 0 ∧ f.speed s l = 0 := by
  obtain ⟨C,_,hc⟩ := f.speed_bound
  apply eventually_all.mpr
  intro l
  by_cases hl : j < l ∧ l < k
  · filter_upwards [hc,f.dead_zero (h.gap _ hl.1 hl.2)] with s hs hd _ _
    exact ⟨hd,le_antisymm ((hs l).2.2.2.trans (by rw [hd,mul_zero])) (hs l).2.2.1⟩
  exact Eventually.of_forall fun _ h₁ h₂ => (hl ⟨h₁,h₂⟩).elim

lemma no_gap : ∀ᶠ s in 𝓝[>] (0:ℝ), f.intervening s j k = 0 := by
  filter_upwards [h.vanishes] with s hs
  apply Finset.sum_eq_zero
  intro l _
  split_ifs with h₁ h₂
  · rw [(hs _ h₁ h₂).2,zero_mul]
  · exact mul_zero _
  rfl

lemma suffix_eq : ∀ᶠ s in 𝓝[>] (0:ℝ), f.suffix s (j.val+1) = f.suffix s k.val := by
  filter_upwards [h.vanishes] with s hs
  have hlt := h.lt
  have he : Times.last (j.val+1) (f.dur s) = Times.last k.val (f.dur s) := by
    ext l
    simp only [Times.last]
    split_ifs <;> first | rfl | omega | exact (hs l (by omega) (by omega)).1
  unfold Family.suffix
  rw [he]


lemma both : ∀ᶠ s in 𝓝[>] (0:ℝ),
    Relates (f.suffix s (j.val+1)) ((Visit.after f j).q s)
      (X.vertex (i j)) (f.terminal s j) ∧
    Relates (f.suffix s (j.val+1)) ((Visit.after f j).q s)
      (X.vertex (i k)) (f.terminal s k) := by
  have ht : Tendsto (fun s => (s,(Visit.after f j).q s)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds (Visit.after f j).q_limit
  filter_upwards [ht.eventually (f.suffix_relates j),ht.eventually (f.suffix_enters k),
    h.suffix_eq] with s hj hk he
  exact ⟨hj,by rw [he]; exact hk⟩

lemma skew_eq : ∀ᶠ s in 𝓝[>] (0:ℝ), f.skew s j k =
    (Visit.after f j).p s (VectorField.lieBracket ℝ (X.vertex (i j))
      (X.vertex (i k)) ((Visit.after f j).q s)) := by
  have hi (l : Fin n) := (Visit.after f j).q_limit.eventually
    (show AnalyticAt ℝ (X.vertex (i l)) 0 from X.velocity_analytic _).eventually_analyticAt
  filter_upwards [h.both,f.suffix_covector j,f.suffix_end j,f.moving_regular,hi j,hi k]
    with s ⟨hj,hk⟩ hp he hg hd hd'
  rw [← hp,hj.lie hk hd.differentiableAt hd'.differentiableAt
    (by rw [he]; exact (f.terminal_analytic j hg).differentiableAt)
    (by rw [he]; exact (f.terminal_analytic k hg).differentiableAt),he]
  rfl

lemma aligns {p : Switch ℝ n} (hj : p.j = j) (hk : p.k = k) {Z : Field}
    (hz : AnalyticAt ℝ Z 0) (hn : f.covector 0 (Z 0) ≠ 0)
    (he : ∀ᶠ s in tiny, ∃ t : ℝ,
      p.σ s • radial (Visit.after f j).q s +
        p.l s • X.vertex (i j) ((Visit.after f j).q s) +
        p.h s • X.vertex (i k) ((Visit.after f j).q s) =
        t • Z ((Visit.after f j).q s)) :
    ∀ᶠ s in tiny, p.Aligns f id Z s := by
  filter_upwards [he,h.both.filter_mono tiny_le,(f.suffix_end j).filter_mono tiny_le,
    (f.suffix_part j).filter_mono tiny_le,(f.suffix_column j hz hn).filter_mono tiny_le]
    with s ⟨t,ht⟩ ⟨hi,hl⟩ hs hp hc g
  have hh := congrArg (fderiv ℝ (f.suffix s (j.val+1)) ((Visit.after f j).q s)) ht
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,hi.atPoint,hl.atPoint,
    hs,hc,smul_smul] at hh
  use t*(Visit.after f j).p s (Z ((Visit.after f j).q s))
  simp only [id_eq,Data.variation,map_add,map_smul,hj,hk,f.terminal_eq,hp]
  exact hh

end Adjoins
end Hierarchy.Family
end STLC3
