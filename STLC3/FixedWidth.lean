/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LongSizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Transport.FlowWord
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip SecondOrder
variable {κ : Type} {n m : ℕ} {G : FlowWord κ n} {e b : κ}
    {o : κ → Option ℕ} {i j a : Fin n} {u v : ℝ → ℝ}
    {w : ℝ} {L : Axis} {R S M H : Value tiny} {W : Field}

def Fixed (G : FlowWord κ n) (L : Axis) (M : Value tiny) :=
  ∀ i j u v, Inside u → Inside v → G.coordAt i u L - G.coordAt j v L ≪ₐ M

namespace Fast
variable (h : G.Fast e o)

lemma fixed_lower (hM : G.Extent L M) (hf : G.Fixed L M) (i : Fin n) (hu : Inside u) :
    M ≲ₐ G.coordAt i u L := by
  obtain ⟨j,w,hw,he⟩ := hM.attained
  have hh := hf i j _ _ hu (fixed_inside hw)
  rw [← he,Faint.abs_right] at hh
  rw [← he,Dominated.abs_left]
  exact hh.close.2

include h
lemma fixed_columns (hM : G.Extent L M) (hf : G.Fixed L M)
    (i j : Fin n) (hu : Inside u) (hv : Inside v) :
    G.columnAt i u L - G.columnAt j v L ≪ₐ M := by
  have hh (x : Fin n) {z} (hz : Inside z) : G.columnAt x z L - G.columnAt j 0 L ≪ₐ M :=
    h.columns L hM.solid (fun w hw => hf x j _ _ (fixed_inside hw) left_in) hz
  exact (hh i hu).step (hh j hv).reverse

lemma column_unit (hM : G.Extent L M) (hf : G.Fixed L M) (i : Fin n) (hu : Inside u) :
    M ≲ₐ G.columnAt i u L := by
  have he : M ≲ₐ G.columnAt i 0 L := (fixed_lower hM hf i left_in).trans
    (h.column_lower i (left_mem_Icc.mpr zero_le_one) L)
  exact he.trans (((h.fixed_columns hM hf i i hu left_in).trans he).close.2)

lemma det_ref (i : Fin n) (hu : Inside u) : G.det i u (G.Y e) = -G.jy i u := by
  apply along_eq.mpr
  filter_upwards [(h.limit i hu).eventually h.axis] with s hs
  change Transport.area G.F _ (G.Y e (G.q i u s)) = -G.F.Y₁ _
  rw [hs,G.F.det_eq,G.F.xx,G.F.yx,mul_zero,mul_one,zero_sub]

lemma turned (hM : G.Extent G.F.Y₁ S) (hf : G.Fixed G.F.Y₁ S) (i : Fin n) (hu : Inside u) :
    0 < G.sweep i u / -G.jy i u := by
  obtain ⟨j,hj⟩ := h.occurs e
  obtain ⟨ε,hε⟩ := h.common
  have hp := hε j _ left_in
  rw [sweep,hj,h.det_ref _ left_in] at hp
  have he := (h.fixed_columns hM hf i j hu left_in).trans (h.column_unit hM hf j left_in)
  have hd : -G.jy i u - -G.jy j 0 ≪ₐ -G.jy j 0 := by
    rw [neg_sub_neg]
    simpa only [Faint,abs_neg] using! he.reverse
  have hr := hd.mul_left (scalar tiny ε)
  rw [mul_sub] at hr
  rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hp.ne')]
  exact div_pos (hε i _ hu) (positive_close hr hp)

end Fast

structure Transverse (G : FlowWord κ n) (e : κ) (o : κ → Option ℕ) (R S : Value tiny) : Prop
    extends G.Fast e o, G.Sizes o R S where
  fixed : G.Fixed G.F.Y₁ S

lemma LongSizes.transverse_data (h : G.LongSizes e o R S) : G.Transverse e o R S :=
  ⟨h.toFast,h.toSizes,fun i j _ _ => h.variation i j⟩

end Transport.FlowWord

end STLC3
