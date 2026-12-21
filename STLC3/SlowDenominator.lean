/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowReference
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

/-- One field supplies a signed denominator of maximal order at every
point. The sign is fixed by an actual use of that field. -/
structure Reference (G : FlowWord κ n) (a : Fin n) (o : State) (M : Value tiny) (e : κ) :
    Prop extends G.Maximum a o M where
  lower : ∀ i u, Inside u → G.radius a*M ≲ₐ G.det i u (G.Y e)
  positive : ∀ i u, Inside u → 0 < G.det i u (G.Y (G.l i))/G.det i u (G.Y e)

lemma Maximum.choose (H : G.Maximum a o M) : ∃ e, G.Reference a o M e := by
  obtain ⟨e,i,w,hw,he⟩ := H.reference
  have hd (j : Fin n) (u) (hu : Inside u) : G.radius a*M ≲ₐ G.det j u (G.Y e) :=
    he.trans (((H.area_motion e j i hu (fixed_inside hw)).trans he).close.2)
  refine ⟨e,H,hd,?_⟩
  intro j u hu
  obtain ⟨ε,hε⟩ := H.slow.common
  obtain ⟨k,hk⟩ := H.slow.occurs e
  have hz := fixed_inside (left_mem_Icc.mpr (zero_le_one (α := ℝ)))
  have hp := hε k _ hz
  rw [hk] at hp
  have hr := ((H.area_motion e j k hu hz).trans (hd k _ hz)).mul_left (scalar tiny ε)
  rw [mul_sub] at hr
  have hs := positive_close hr hp
  rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hp.ne')]
  exact div_pos (hε _ _ hu) hs

lemma Slow.choose (h : G.Slow a) : ∃ o M e, G.Reference a o M e := by
  obtain ⟨o,ho⟩ := h.long
  obtain ⟨M,hm⟩ := ho.maximum
  exact ⟨o,M,hm.choose⟩

lemma area_control {F : Frame} {j w : ℝ → State} (ho : F.P o ≠ 0)
    (he : Skew.errorSize (area F o) j w ≲ₐ N) :
    along tiny (fun s => area F (j s) (w s)) ≲ₐ N := by
  have hh := fixed_map F.P (f := fun s => skew (area F o) (j s) (w s)) he
  simp_rw [Skew.project] at hh
  rw [mag_smul,along_neg,abs_neg] at hh
  have hg : 1 ≲ₐ mag tiny (fun _ => F.P o) := mag_unit tendsto_const_nhds ho
  have h := (hg.mul_left _).trans hh
  rwa [mul_one,Dominated.abs_left] at h

end FlowWord
end Transport
end STLC3
