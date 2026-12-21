/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransverseNorm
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

def site (G : FlowWord κ n) (e : κ) (i : Fin n) (u : ℝ → ℝ) : Site tiny :=
  ⟨fun s => (G.A i).based G.F (G.Y e) s (s,u s),1,G.charge⟩

def sample (G : FlowWord κ n) (i : Fin n) (u : ℝ → ℝ) (W : Field) (s : ℝ) :=
  jet W (G.q i u s)

lemma coord_eq (G : FlowWord κ n) (e : κ) (i : Fin n) (u : ℝ → ℝ) (W : Field) :
    (G.site e i u).a (G.sample i u W) = G.det i u W/G.det i u (G.Y e) :=
  along_eq.mpr (Eventually.of_forall fun _ => row_eq ..)

namespace Reference
variable (H : G.Reference a o M e)
include H

lemma ne (i : Fin n) (hu : Inside u) : G.det i u (G.Y e) ≠ 0 :=
  det_nonzero H.max_solid.ne (H.lower i _ hu)

lemma reversed (i : Fin n) (hu : Inside u) :
    G.radius a*M ≲ₐ determinant G.F (G.value i u (G.Y e)) (G.J i u) := by
  rw [det_reverse,Dominated.neg_right]
  exact H.lower i _ hu

lemma row₁ (i : Fin n) (hu : Inside u) : M*(G.site e i u).π ≲ₐ 1 :=
  row_size H.slow.radius_ne H.solid.ne (H.slow.column_size i hu) (H.lower i _ hu)

lemma size (i : Fin n) (hu : Inside u) (b : κ) :
    mag tiny (G.value i u (G.Y b)) ≲ₐ G.radius a :=
  (Skew.field_bound (H.slow.limit i hu) (H.slow.field b) (H.slow.slow b)).trans
    (H.slow.size _ hu)

lemma row₂ (i : Fin n) (hu : Inside u) : M*(G.site e i u).ψ ≲ₐ 1 :=
  row_size H.slow.radius_ne H.solid.ne (H.size _ hu e) (H.reversed _ hu)

lemma coordinates (i : Fin n) (hu : Inside u) (b : κ) (k : ℕ) :
    let Z := ad (G.Y e) (G.Y b) k
    (G.site e i u).a (G.sample i u Z) ≲ₐ 1 ∧ (G.site e i u).b (G.sample i u Z) ≲ₐ 1 := by
  let Z := ad (G.Y e) (G.Y b) k
  have he := H.error_ad i hu e b k
  have hz : Z 0 = 0 :=
    ((H.toMaximum.curve i (left_mem_Icc.mpr zero_le_one)).iterates
      (H.align i (left_mem_Icc.mpr zero_le_one) e) (H.align i (left_mem_Icc.mpr zero_le_one) b) k).zero
  have hs : mag tiny (G.value i u Z) ≲ₐ G.radius a :=
    (Skew.field_bound (H.slow.limit i hu)
      (ad_analytic (H.slow.field e) (H.slow.field b) k) hz).trans (H.slow.size i hu)
  have hv : G.err o i u (G.Y e) ≲ₐ G.radius a*M := H.error_ad i hu e e 0
  have hh := (H.tangent i hu).pair (H.size i hu e) hs hv he
  exact ⟨row_value H.max_solid.ne (H.lower i u hu) (area_control H.nonzero he),
    row_value H.max_solid.ne (H.reversed _ hu) (area_control H.nonzero hh)⟩

lemma letter (i : Fin n) (hu : Inside u) (b : κ) :
    (G.site e i u).Letter (G.sample i u (G.Y b)) :=
  ⟨(H.coordinates i hu b 0).1,(H.coordinates i hu b 0).2,
    mag_limit ((H.slow.field b).fderiv.continuousAt.tendsto.comp (H.slow.limit i hu))⟩

end Reference
end FlowWord
end Transport
end STLC3
