/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SheetPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q : Domain → G} {s u : ℝ}

lemma delta_eq (hq : AnalyticAt ℝ q (s,u)) (w : ℝ) :
    delta q w (s,u) = w • deriv (fun t => q (t,u)) s := by
  have he : HasDerivAt (fun t => q (t,u)) (fderiv ℝ q (s,u) (1,0)) s :=
    hq.differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s u))
  rw [delta,he.deriv,← map_smul]
  simp

end Transport

namespace Hierarchy.Family
open Times Param Hinge
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c s : ℝ}
    (f : Family B D F i X univ K) (j : Fin n)

open Visit

open Transport


lemma last_state (s : ℝ) : (f.segment j).q (s,1) = (after f j).q s := by
  simp only [segment,elapsed,one_mul]
  rfl

lemma last_dual (s : ℝ) : (f.segment j).p (s,1) = (after f j).p s := by
  simp only [segment,elapsed,one_mul]
  rfl

lemma common_endpoint {k : Fin n} (hjk : j < k)
    (he : ∀ l, j < l → l < k → ¬ f.Live l) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      (f.segment j).q (s,1) = (f.segment k).q (s,0) ∧
      (f.segment j).p (s,1) = (f.segment k).p (s,0) := by
  filter_upwards [after_next (f := f) hjk he,after_slot (f := f) (j := j)] with s hs hd
  have ht : spent k (f.dur s) 0 = (after f j).pre s := by
    ext l
    rw [spent_eq]
    rcases lt_or_ge l k with h|h
    · have hh : f.dur s l - (after f j).pre s l = 0 := hs.2 l h
      rw [ite_eq_left h,sub_eq_zero.mp hh]
    simp only [ite_eq_right h.not_gt,ite_self]
    symm
    exact hd.1 l (hjk.trans_le h)
  rw [f.last_state,f.last_dual]
  simp only [segment,elapsed,zero_mul,stripDual,stripData,strip,rest,ht]
  exact ⟨rfl,rfl⟩

lemma common_tangent {k : Fin n} (hjk : j < k)
    (he : ∀ l, j < l → l < k → ¬ f.Live l) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ w,
      delta (f.segment j).q w (s,1) = delta (f.segment k).q w (s,0) ∧
      delta (f.segment j).p w (s,1) = delta (f.segment k).p w (s,0) := by
  have ht (u : ℝ) : Tendsto (fun t => (t,u)) (𝓝[>] (0:ℝ)) (𝓝 (0,u)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [right_open (f.common_endpoint j hjk he),
    (ht 1).eventually (f.segment_state j 1).eventually_analyticAt,
    (ht 1).eventually (f.segment_dual j 1).eventually_analyticAt,
    (ht 0).eventually (f.segment_state k 0).eventually_analyticAt,
    (ht 0).eventually (f.segment_dual k 0).eventually_analyticAt] with s hh hq hp hq' hp' w
  have hg : (fun t => (f.segment j).q (t,1)) =ᶠ[𝓝 s] (fun t => (f.segment k).q (t,0)) :=
    hh.mono fun _ h => h.1
  have hd : (fun t => (f.segment j).p (t,1)) =ᶠ[𝓝 s] (fun t => (f.segment k).p (t,0)) :=
    hh.mono fun _ h => h.2
  rw [delta_eq hq,delta_eq hp,delta_eq hq',delta_eq hp',hg.deriv_eq,hd.deriv_eq]
  exact ⟨rfl,rfl⟩

end Hierarchy.Family
end STLC3
