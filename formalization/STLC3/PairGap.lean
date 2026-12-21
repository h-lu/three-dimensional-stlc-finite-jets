/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParallelFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

lemma positive_pair (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hg : Generic A.frame X a)
    (hn : Distinct X (T A.frame a))
    (hi : 0 < X.speed (T A.frame a) i) (hj : X.speed (T A.frame a) j < 0) :
    Positive A.frame a H (joined X (T A.frame a) i j) := by
  rcases pair_either H ha hc hd ho hX hfail hi hj with he|he
  · exact he
  have hu := unit_pair hi.ne' hj.ne
  have hd' := FlatPair.det_zero he ha hc hu (hg.unit_det hi.ne' hj.ne)
  obtain ⟨B,hb,hne,ht,hp⟩ := nonzero_line hn hi hj hd'
  obtain ⟨k,hk⟩ := parallel_floor H ha hc (joined_regular hi.ne' hj.ne)
    (hg.unit_mag hi.ne' hj.ne) (distinct_mag hn hi hj) hb hne ht hp
  obtain ⟨n,hr,hk⟩ := ((he k).and_eventually hk).exists
  obtain ⟨r,⟨h₁,_⟩,h₂⟩ := (hr.and_eventually hk).exists
  exact (h₁.not_gt h₂).elim

/-- Appendix D, (pairgap), for every sufficiently late upper cut,
with one common integer exponent for all ordered pairs of vertices. -/
theorem pair_gap (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hd : A.dir = direction a) (ho : A.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hg : Generic A.frame X a)
    (hn : Distinct X (T A.frame a)) :
    ∃ d : ℕ, 1 < d ∧ ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j,
      0 < X.speed (T A.frame a) i → X.speed (T A.frame a) j < 0 →
      r^d < residue A.frame a (H.U n) (joined X (T A.frame a) i j) r := by
  let L := T A.frame a
  have he (p : X.Opposite L) :
      ∀ᶠ d : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ r in 𝓝[>] (0:ℝ),
        r^d < residue A.frame a (H.U n) (joined X L p.i p.j) r := by
    obtain ⟨k,hk⟩ := positive_pair H ha hc hd ho hX hfail hg hn p.pos p.neg
    filter_upwards [eventually_ge_atTop k] with d hd
    filter_upwards [hk] with n he
    filter_upwards [he,Ioo_mem_nhdsGT one_pos] with r h hr
    exact (pow_le_pow_of_le_one hr.1.le hr.2.le hd).trans_lt h
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop 1).and (eventually_all.mpr he)).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_all.mpr h] with n hh
  filter_upwards [eventually_all.mpr hh] with r hr i j hi hj
  exact hr ⟨i,j,hi,hj⟩


end Cut
end System
end STLC3
