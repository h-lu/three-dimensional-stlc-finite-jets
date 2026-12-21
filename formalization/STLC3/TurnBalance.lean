/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChargedSpot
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


lemma Close.profile (h : S.Close D T) (P₀ : Pattern C) : P₀.G S ∼ₐ P₀.G D := by
  rw [Pattern.G,Pattern.G]
  split
  · exact equivalent_self _
  exact ((h.radial.pow _).mul (h.lateral.pow _)).div (h.radial.pow _)

structure Turn (S D : Spot) (P₀ : Pattern C) (i j : Label m) (T M : Value tiny) : Prop where
  horizontal : S.Charged P₀ i true T
  lateral : D.Charged P₀ j false M
  price : T ≍ₐ M
  close : S.Close D 0
  link : S.pay (C.vector j) = -M ∨ T ≪ₐ S.mass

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

namespace Turn
variable (w : S.Turn D P₀ i j T M)
include w


lemma mass (hg : P₀.G S ≲ₐ R) (ht : T*C.d₀ i S ≲ₐ R) (hm : M*C.l₀ j S ≲ₐ R) :
    S.mass ≲ₐ R := by
  by_contra hn
  have he := smaller hn
  have hp := w.horizontal.radial (same _) (hg.trans he.weak) (ht.trans he.weak)
  have hx := w.close.symm.mass (no_size _) (same _)
  have hq := w.lateral.transverse hx
    ((w.close.profile P₀).lower.trans (hg.trans he.weak))
    (((w.close.coord C (j,false)).lower.mul_left M).trans (hm.trans he.weak))
  have hu := (w.close.signed C (no_size _) hx).2.step hq
  have ha := (((scalar_size _ (P₀.A i)).bounded _).trans hg).add ht
  have hb := (((scalar_size _ (P₀.B j)).bounded _).trans ((w.close.profile P₀).lower.trans hg)).add
    (((w.close.coord C (j,false)).lower.mul_left M).trans hm)
  have h₁ := hp.add (ha.faint he)
  have h₂ := hu.add (hb.faint he)
  rw [sub_add_cancel] at h₁
  rw [Lens.l₀,sub_add_cancel] at h₂
  exact unit_of_ne (by intro hz; rw [hz] at hn; exact hn (no_size _)) (mass_small h₁ h₂)

lemma across (hg : P₀.G S ≲ₐ R) (ht : T*C.d₀ i S ≲ₐ R) (hm : M*C.l₀ j S ≲ₐ R) :
    S.P C - (scalar tiny (P₀.A i)*P₀.G S + T*C.d₀ i S) ≪ₐ R ∧
    S.Q C - (scalar tiny (P₀.B j)*P₀.G S + M*C.l₀ j S) ≪ₐ R := by
  have hs := w.mass hg ht hm
  have hx := w.close.symm.mass (no_size _) hs
  have hq := w.lateral.transverse hx
    ((w.close.profile P₀).lower.trans hg)
    (((w.close.coord C (j,false)).lower.mul_left M).trans hm)
  refine ⟨w.horizontal.radial hs hg ht,((w.close.signed C (no_size _) hx).2.step hq).step ?_⟩
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  exact (Faint.unit_mul (scalar_size _ _) ((w.close.profile P₀).symm.error.trans hg)).add
    (((w.close.coord C (j,false)).symm.error.mul_left M).trans hm)

end Turn
end Spot
end FastSector

end STLC3
