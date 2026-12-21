/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowDeviations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame.Preparation Tame.OnStrip SecondOrder

open Tame Tame.Radius

namespace FlowWord
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {i j a : Fin n}
    {L : Axis} {r M N : Value tiny} {u v : ℝ → ℝ} {w : ℝ} {b e : κ}
    {W V : Field}

variable {o : State}

/-- M measures transverse error in the units of the vector fields.
The undivided skew error is of order radius times M. -/
structure Maximum (G : FlowWord κ n) (a : Fin n) (o : State) (M : Value tiny) : Prop
    extends G.Long a o where
  all : ∀ b i w, w ∈ Icc (0:ℝ) 1 →
    G.err o i (fun _ => w) (G.Y b) ≲ₐ G.radius a*M
  peak : ∃ b i, ∃ w ∈ Icc (0:ℝ) 1, G.radius a*M = G.err o i (fun _ => w) (G.Y b)

lemma Long.maximum (H : G.Long a o) : ∃ M, G.Maximum a o M := by
  obtain ⟨b,i,w,hw,he⟩ := highest_family (fun b =>
    H.slow.deviations (area G.F o) (H.slow.field b)) a (G.l a)
  let M := G.err o i (fun _ => w) (G.Y b)/G.radius a
  have hh : G.radius a*M = G.err o i (fun _ => w) (G.Y b) :=
    mul_div_cancel₀ _ H.slow.radius_ne
  exact ⟨M,H,fun b j v hv => by rw [hh]; exact he b j v hv,b,i,w,hw,hh⟩

namespace Maximum
variable (H : G.Maximum a o M)
include H

lemma curve (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) :
    Skew.Curve (area G.F o) (G.q i (fun _ => w)) (G.J i (fun _ => w)) (G.radius a) :=
  H.toLong.curve _ hw

lemma align (i : Fin n) (hw : w ∈ Icc (0:ℝ) 1) (b : κ) :
    Skew.Aligned (area G.F o) (G.q i (fun _ => w)) (G.J i (fun _ => w))
      (G.radius a*M) (G.Y b) :=
  ⟨H.slow.field _,H.slow.slow _,H.all _ _ _ hw⟩

lemma max_solid : Solid (G.radius a*M) := by
  have hz := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  exact (solid_mag (strip_slice ((H.slow.deviations (area G.F o) (H.slow.field (G.l a))).analytic
    a 0 hz)) (H.toLong.error_ne a (fixed_inside hz))).trans (H.all _ a _ hz)

lemma solid : Solid M :=
  H.max_solid.trans ((mag_limit (H.slow.limit a (fixed_inside
    (left_mem_Icc.mpr zero_le_one)))).bounded _)

lemma within : M ≲ₐ G.radius a := by
  obtain ⟨b,i,w,hw,he⟩ := H.peak
  have ht := Skew.bounded (area G.F o) (H.curve i hw).tangent.size
    ((H.curve i hw).size (H.align i hw b))
  change G.err o i (fun _ => w) (G.Y b) ≲ₐ G.radius a*G.radius a at ht
  rw [← he] at ht
  exact ht.swap.cancel H.slow.radius_ne

lemma fee : G.charge ≲ₐ M := by
  have hz := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := (H.slow.plane.mul_right _).trans
    ((H.slow.crossing a (u := 0) (fixed_inside hz)).trans
      ((H.toLong.area_le ..).trans (H.all _ _ _ hz)))
  rw [mul_comm (G.radius a) M] at ht
  exact ht.swap.cancel H.slow.radius_ne

end Maximum
end FlowWord
end Transport
end STLC3
