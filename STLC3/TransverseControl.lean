/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.VerticalIntegral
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

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {N : Value tiny}


structure VBound (S : Spot) (P₀ : Pattern C) (i : Label m) (T N : Value tiny) : Prop
    extends S.Charged P₀ i false T where
  control : ∀ R, P₀.G S ≲ₐ R → N*S.x ≲ₐ R → T*C.l₀ i S ≲ₐ R → S.mass ≲ₐ R

lemma Turn.v_bound (w : S.Turn D P₀ i j T M) (ht : T ≲ₐ N) : D.VBound P₀ j M N := by
  refine ⟨w.lateral,fun R hg hr hm => w.close.symm.mass (no_size _) ?_⟩
  apply w.mass ((w.close.profile _).upper.trans hg) _
    (((w.close.coord C (j,false)).upper.mul_left _).trans hm)
  exact (ht.mul ((w.horizontal.valid.d_size w.horizontal.member S).1.trans
    w.close.radial.upper)).trans hr

end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

variable {d : Label m × Bool} {P₀ : Pattern C} {a b c : Value tiny}

variable {N : Value tiny}

namespace VBound
variable (h : S.VBound P₀ i T N)
include h


lemma q_formula (hg : P₀.G S ≲ₐ R) (hr : N*S.x ≲ₐ R) (ht : T*C.l₀ i S ≲ₐ R) :
    S.Q C - (scalar tiny (P₀.B i)*P₀.G S + T*C.l₀ i S) ≪ₐ R :=
  h.transverse (h.control R hg hr ht) hg ht

lemma isolated (hg : P₀.G S ≪ₐ T*C.l₀ i S) (hr : N*S.x ≲ₐ T*C.l₀ i S) :
    S.Q C ∼ₐ T*C.l₀ i S := by
  have hh := (h.q_formula hg.weak hr (same _)).add (Faint.unit_mul (scalar_size _ (P₀.B i)) hg)
  rw [add_comm (_ * P₀.G S),← sub_sub,sub_add_cancel] at hh
  exact hh

lemma next_control (hd : D.Charged P₀ j false M) (he : S.Close D 0)
    (hg : P₀.G D ≲ₐ R) (hr : N*D.x ≲ₐ R) (hm : M*C.l₀ j D ≲ₐ R) :
    T*C.l₀ i S ≲ₐ R := by
  by_contra hn
  have ht := smaller hn
  have hg' := (he.profile P₀).upper.trans hg
  have hr' := (he.radial.upper.mul_left N).trans hr
  have hh := h.control _ (hg'.trans ht.weak) (hr'.trans ht.weak) (same _)
  have hu := he.symm.mass (no_size _) hh
  have hv := hd.transverse hu (hg.trans ht.weak) (hm.trans ht.weak)
  have hq := (he.signed C (no_size _) hu).2.step hv
  have hhq := hq.add ((((scalar_size _ (P₀.B j)).unit_mul hg).add hm).faint ht)
  rw [sub_add_cancel] at hhq
  exact hhq.not_ge (mul_ne_zero h.pos.ne' h.positive.ne')
    (h.isolated (hg'.faint ht) (hr'.trans ht.weak)).lower

lemma next (hd : D.Charged P₀ j false M) (he : S.Close D 0) : D.VBound P₀ j M N := by
  refine ⟨hd,fun R hg hr hm => he.symm.mass (no_size _) ?_⟩
  exact h.control _ ((he.profile P₀).upper.trans hg) ((he.radial.upper.mul_left _).trans hr)
    (h.next_control hd he hg hr hm)

end VBound
end Spot
end FastSector

end STLC3
