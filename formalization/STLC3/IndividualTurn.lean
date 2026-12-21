/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.IndividualBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

variable {J : Individual C j}

namespace Turn
variable (w : S.Turn D P i j T M) (hi : i = V.ref.val) (hj : J.Leads D)
include w hi

lemma exact_radius (hm : D.mass ≲ₐ R) (ht : T*D.x ≲ₐ R) :
    D.P C - T*D.x ≪ₐ R := by
  have he := (w.close.signed C (no_size _) hm).1.reverse
  rw [w.horizontal.reference_P hi] at he
  apply he.step
  rw [← mul_sub]
  exact (w.close.radial.error.mul_left _).trans ht

include hj

lemma individual_mass (hf : J.amount D ≲ₐ R) (ht : T*D.x ≲ₐ R) (hl : M*C.l₀ j D ≲ₐ R) :
    D.mass ≲ₐ R := by
  by_contra hn
  have hh := smaller hn
  have hp := (w.exact_radius hi (same _) (ht.trans hh.weak)).resume (ht.faint hh)
  have hq := (w.lateral.value hj (same _) (hf.trans hh.weak) (hl.trans hh.weak)).resume
    ((hf.add hl).faint hh)
  exact unit_of_ne (x := D.mass) (fun h₀ => hn (h₀.symm ▸ no_size _)) (mass_small hp hq)

lemma individual (hf : J.amount D ≲ₐ R) (ht : T*D.x ≲ₐ R) (hl : M*C.l₀ j D ≲ₐ R) :
    D.P C - T*D.x ≪ₐ R ∧ D.Q C - (J.amount D + M*C.l₀ j D) ≪ₐ R := by
  have hm := w.individual_mass hi hj hf ht hl
  exact ⟨w.exact_radius hi hm ht,w.lateral.value hj hm hf hl⟩

end Turn

lemma exit_individual (J : Individual C j) (hn : C.ε < 0) (he : T ≍ₐ M)
    (hh : Slack (S.contest C i j T M) (-(C.sign*S.thrust J M)) R) :
    Slack (scalar tiny (J.a:ℝ)*J.amount S+S.radialCost C i T) (S.slopeCost C j M) R := by
  rw [exit_formula he,C.sign_neg hn,neg_one_mul,neg_one_mul,neg_neg] at hh
  have hh' := hh.reverse
  rw [neg_neg,thrust,neg_add_rev,neg_neg,← sub_eq_neg_add] at hh'
  rw [slopeCost,add_mul,add_comm (scalar tiny (V.height j)*_)]
  exact hh'.move

end Spot
end FastSector

end STLC3
