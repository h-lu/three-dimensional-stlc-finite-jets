/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BridgeUnit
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
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

namespace Zoom
variable (Z : S.Zoom w L)
include Z

variable {J : Individual C i}

omit Z in
lemma cutoff (L : ℕ) : Cutoff (grain^L) L :=
  ⟨same _,fun _ h => grain_index h⟩

lemma realize (h : S.Report P) (hr : AxisChoice.Ready F X)
    (hg : V.factor w i*S.atPlane (C.G i) ≲ₐ grain^L) :
    Nonempty (C.Model w 0 L i) :=
  Lens.model hr Z.weight (Nat.zero_le _) (Nat.zero_le _)
    (h.admits Z.fits (cutoff _) hg)

lemma radial (h : S.Charged P i true T) (hj : J.Leads S)
    (hg : S.x*S.atPlane (C.G i) ≪ₐ grain^L) :
    ∃ A : C.Model w 0 L i, A.Explicit (Lens.Model.line (C.U i)) := by
  have hh := h.horizontal h.member
  have ht := ((Z.fits.unit V i).fast hh.1).mul_right (S.atPlane (C.G i))
  obtain ⟨A⟩ := Z.realize h.toReport h.valid.ready (ht.faint hg).weak
  exact ⟨A,A.linear h.valid.ready hh h.toBasic Z.fits (A.flat hj Z.fits (ht.faint hg) h.toBasic)⟩

lemma fee_scaled (hn : C.ε < 0) (h : S.Charged P i false T)
    (hj : J.Leads S) (hg : J.amount S ≲ₐ grain^L) (hz : S.z ≲ₐ grain^L)
    (A : C.Model w 0 L i) :
    AtScale (J.amount S) (grain^L) (Z.step C i * (A.limit (Z.q 0)).2.2) := by
  have hc := (Z.model_z A).scale (Z.step C i)
  rw [← mul_assoc] at hc
  have he := (Z.duration hn h).mul_right (S.vz (C.vector i))
  have hu := (h.toBasic.trace_error (C.g_an i)).mul_left (C.l₀ i S)
  rw [mul_sub] at hu
  apply hc.changed
  have ht : C.l₀ i S*S.vz (C.vector i)-C.l₀ i S*S.atPlane (C.G i) ≪ₐ grain^L :=
    hu.faint (((h.unit h.valid h.member).bounded _).trans hz)
  exact (((hj.amount h.toBasic).error.trans hg).reverse.step ht.reverse).step
    (he.error.trans hc.bound)

open PolynomialFlow

lemma vertical (hn : C.ε < 0) (h : S.Charged P i false T)
    (hj : J.Leads S) (hg : J.amount S ≲ₐ grain^L) (hz : S.z ≲ₐ grain^L) :
    ∃ (A : C.Model w 0 L i) (c : ℝ),
      A.Explicit (rise (V.height i) J.key.1 J.key.2 (C.side i (V.height i)) c) ∧
      AtScale (J.amount S) (grain^L)
        (Z.step C i * (c * (Z.q 0).1^J.key.1 * (Z.q 0).2.1^J.key.2)) := by
  have he := (h.factor h.valid h.member Z.fits).2.mul_right (S.atPlane (C.G i))
  obtain ⟨A⟩ := Z.realize h.toReport h.valid.ready
    (he.trans ((hj.amount h.toBasic).upper.trans hg))
  obtain ⟨c,hc⟩ := A.vertical_shape h.valid.ready (h.lateral h.member) h.toBasic Z.fits hj
  refine ⟨A,c,Lens.Model.upward hc,?_⟩
  have hm := Z.fee_scaled hn h hj hg hz A
  have ht := hc (Z.q 0)
  rw [ht] at hm
  exact hm

end Zoom
end Spot
end FastSector

end STLC3
