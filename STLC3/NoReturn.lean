/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SelectedWord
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

variable {f}

lemma Realizes.light (h : f.Realizes P Q b c) (hb : 0 < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ o : f.Observation P Q b c s,
      PriceData.Optimal.Light (P.assign i (f.coeffs s) o.lower) F b (f.priced s) := by
  have ht := h.time_zero.const_mul (F.restartRate b P.B)
  rw [mul_zero] at ht
  have ht' := ht.mul_const (1+2*(b:ℝ))
  rw [zero_mul] at ht'
  filter_upwards [ht.eventually_lt_const one_pos,ht'.eventually_le_const
    (show 0 < (b:ℝ) from hb)] with s hs hs' o
  exact ⟨hs,hs'⟩

variable {G : Stage F X Y α M N n n}

/-- No positive prefix, even one truncated inside a slot, meets the
fixed cut. The projected initial point is also distinct from zero. -/
theorem Realizes.no_return (h : f.Realizes G.left G.right b c) (hc : 0 < c)
    (hb : 0 < b) (hB : 0 < B) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ {u v}, (f.priced s).Slice X (f.start s) u v →
      F.P (u.finish X (f.start s)) ≠ 0 ∧
        (0 < u.time → ∀ r ∈ Icc 0 G.cut.η, F.P (u.finish X (f.start s)) ≠ G.cut.arc r) := by
  have ht := f.tolerance_limit.const_mul (2 * G.cut.C)
  rw [mul_zero] at ht
  filter_upwards [h.observe,h.light hb,f.nonidle hB,ht.eventually_le_const hc]
    with s hs hl hn he u v g
  obtain ⟨o⟩ := hs
  have hw := o.forward
  have hp := o.pos
  have hz : 2*G.cut.C*o.weight ≤ f.price s :=
    hw.low_weight hc G.cut.rate.le he hp.le
  have hh : (table i (f.coeffs s)).length ≤ n := by simp [table]
  refine ⟨G.off_origin (table_pos o.lower) hh hw.optimal hp (hl o) hn g,?_⟩
  intro hu r hr
  exact G.cut.left.avoid (D := G.left.assign i (f.coeffs s) o.lower)
    hp G.forward hh hw.optimal hz (hl o).1 g hu hr

theorem Realizes.source_bounds (h : f.Realizes G.left G.right b c) (hb : 0 < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ {u v}, (f.priced s).Slice X (f.start s) u v →
      let q := u.finish X (f.start s)
      (∀ r ∈ G.left.S, f.price s * u.cost ≤
        (1 + F.restartRate b G.left.B*v.time) *
          (F.Z r.1 - F.Z q + 2*b*‖F.P r.1 - F.P q‖)) ∧
      ∀ r ∈ G.right.S, F.gain α q r.1 ≤ 0 := by
  filter_upwards [h.observe,h.light hb] with s hs hl u v g
  obtain ⟨o⟩ := hs
  have hw := o.forward.optimal
  have hh : (table i (f.coeffs s)).length ≤ n := by simp [table]
  refine ⟨fun r hr => hw.saved g hr o.pos.le (hl o),?_⟩
  intro r hr
  have hn : u.length ≤ (table i (f.coeffs s)).length := by
    simpa [priced,plan,table] using g.length
  exact G.protected_left (table_pos o.lower) hh _ hw.source u hn g.before
    (g.time_le.trans hw.time) _ ⟨r,hr,rfl⟩

end Hierarchy.Family
end STLC3
