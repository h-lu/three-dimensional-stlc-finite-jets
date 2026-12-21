/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageSorting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Scale
open Tame.Preparation Transport Transport.Sheet
variable {p : ℝ → ℝ} {d : ℝ} {x y M : Value tiny}

lemma HasOrder.euler (hm : HasOrder M d) (h : AnalyticAt ℝ p 0) (hz : p 0 = 0)
    (hp : along tiny p ≲ₐ M) :
    along tiny (radial p) - scalar tiny d*along tiny p ≪ₐ M := by
  by_cases hh : along tiny p ≪ₐ M
  · exact ((real_radial h).faint hh).sub (Faint.unit_mul (scalar_size _ _) hh)
  have hs : along tiny p ≍ₐ M := ⟨hp,by_contra fun hn => hh (smaller hn)⟩
  obtain ⟨n,_,he,hv⟩ := analytic_exponent h hz (hs.ne hm.ne)
  rw [hm.eq (.of_pow hv) hs.symm]
  exact he.error.trans ((scalar_size _ _).unit_mul hp)

lemma Slack.ratio {c : ℝ} (hd : 0 < d)
    (h : Slack (scalar tiny c*x) (scalar tiny d*y) M) :
    Slack (scalar tiny (c/d)*x) y M := by
  have he : scalar tiny d * (scalar tiny (c/d)*x) = scalar tiny c*x := by
    rw [← mul_assoc,show scalar tiny d*scalar tiny (c/d) = scalar tiny (d*(c/d)) from rfl,
      mul_div_cancel₀ c hd.ne']
  rw [← he] at h
  exact h.cancel (scalar_pos.mpr hd) (scalar_lower hd.ne')

end Scale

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

def paid (f : Family B D F i X univ K) (j : Fin n) :=
  along tiny (Visit.after f j).gamma

lemma paid_charge (f : Family B D F i X univ K) (j : Fin n) :
    f.paid j = along tiny (fun s => charge (f.toll s) ((Visit.after f j).pre s)) := rfl

lemma paid_nonneg (f : Family B D F i X univ K) (j : Fin n) : 0 ≤ f.paid j := by
  apply along_nn.mpr
  filter_upwards [(Visit.after f j).chosen.filter_mono tiny_le,
    (Visit.after f j).tolls_positive.filter_mono tiny_le] with s hs ht
  exact Finset.sum_nonneg (s := Finset.univ) fun k _ => mul_nonneg (ht k).le (hs.1 k)

lemma paid_size (f : Family B D F i X univ K) (j : Fin n) : f.paid j ≲ₐ f.bill j := by
  obtain ⟨_,_,hh⟩ := (Visit.after f j).B₀_bounds
  rw [paid,bill_after]
  refine Slot.limited (C := 2) ?_
  filter_upwards [hh.filter_mono tiny_le,along_nn.mp (f.paid_nonneg j)] with s hs ht
  rw [abs_of_nonneg ht,abs_of_nonneg hs.1]
  exact hs.2.1

lemma paid_lower {M : Value tiny} {c : ℝ} (f : Family B D F i X univ K) (j : Fin n)
    (hm : HasOrder M c) (hb : f.bill j ≲ₐ M) :
    Slack (f.bill j) (scalar tiny c*f.paid j) M := by
  let w := Visit.after f j
  have he := hm.euler w.gamma_analytic w.gamma_zero ((f.paid_size j).trans hb)
  apply Slack.trans _ (Slack.of_error he)
  apply Slack.of_le
  rw [bill_after]
  apply along_le.mpr
  filter_upwards [w.gamma_deriv.filter_mono tiny_le,along_nn.mp (f.paid_nonneg j)] with s hs ht
  exact (le_add_of_nonneg_right (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2))).trans hs

end Hierarchy.Family

end STLC3
