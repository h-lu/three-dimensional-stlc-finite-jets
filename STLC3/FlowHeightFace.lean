/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowLimits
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}


open Monom PolynomialFlow
variable {J : Individual C i} {Φ : ℝ → Space}

lemma contributing (h : J.Leads S) (hw : S.Fits w)
    (he : A.c.coeff k ≠ 0) :
    k = J.key.2 ∧ w.level (V.δ w i) J.key.1 J.key.2 = L ∧ A.c.coeff k = J.coeff := by
  obtain ⟨l,hl⟩ := A.third.face.used k he
  have ht := A.third.face.read _ _ hl
  have ha : (l,k) ∈ support (C.G i) := fun hh => he (ht.trans hh)
  have hf := h.resolve_right fun hh => hh ⟨_,ha⟩
  have hh := A.allowed J.key.1 J.key.2 hf.1
  have hm : (l,k) = J.key := by
    by_contra hn
    have := (hf.congr hw.1 hw.2).strict ha hn
    unfold wt level at this
    unfold level at hh hl
    dsimp at this
    omega
  exact ⟨congrArg Prod.snd hm,by rw [← hm]; exact hl,by rw [Individual.coeff,← hm]; exact ht⟩

lemma face_shape (h : J.Leads S) (hw : S.Fits w) :
    A.c = 0 ∨ (A.c = Polynomial.monomial J.key.2 J.coeff ∧
      w.level (V.δ w i) J.key.1 J.key.2 = L) := by
  by_cases hn : ∀ k, A.c.coeff k = 0
  · exact .inl (by ext k; simp [hn])
  obtain ⟨k,hk⟩ := not_forall.mp hn
  obtain ⟨rfl,hl,hc⟩ := A.contributing h hw hk
  right
  refine ⟨?_,hl⟩
  ext j
  rw [Polynomial.coeff_monomial,Finsupp.single_apply]
  split
  · next hj => rw [← hj]; exact hc
  next hj => exact Classical.byContradiction fun hu => hj (A.contributing h hw hu).1.symm

lemma flat (h : J.Leads S) (hw : S.Fits w)
    (hg : V.factor w i * S.atPlane (C.G i) ≪ₐ grain^L) (hb : S.Basic) : A.c = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  by_contra hn
  obtain ⟨_,he,hc⟩ := A.contributing h hw hn
  have hf := ((h.read hb).lower.mul_left _).faint hg
  have hz : J.coeff ≠ 0 := fun h₀ => hn (hc.trans h₀)
  have hu : val J.key w.R w.S ≲ₐ J.raw S :=
    ((hw.1.2.pow _).mul (hw.2.2.pow _)).trans ((scalar_factor hz _).2)
  have hs := (hu.mul_left _).faint hf
  rw [val_wt,View.factor,← pow_add] at hs
  have : V.δ w i + wt w J.key = L := by simpa [wt,level,add_assoc] using he
  rw [this] at hs
  exact hs.not_ge (pow_ne_zero _ grain_pos.ne') (same _)

end Lens.Model
end FastSector

end STLC3
