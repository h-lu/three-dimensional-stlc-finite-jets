/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RibbonCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

open Scale
variable {K L M H J : R} {Q₀ : ι → R} {c : κ → R} {p q : ι} {r t : R}

namespace Tape
variable {B : Tape ι κ R}


variable {f : ι → R}


/-- The selected and fixed-fraction velocities may differ by O(Ta).
Only the low-order value estimate uses the selected velocity f. -/
structure Adjusted (B : Tape ι κ R) (f : ι → R) : Prop where
  letters : Chained B.l
  peaks : Peaks univ B.size
  pmax : Peaks univ (fun x => |B.P x|)
  active : B.marked.Nonempty
  pos : 0 < B.ξ
  unit : 0 < B.σ
  upper : B.σ ≤ 1
  short : B.T ≪ₐ 1
  nn : 0 ≤ B.T
  ref : ∀ x, B.a B.E x = 1
  bounded : ∀ i x, B.a i x ≲ₐ 1
  moving : ∀ x, 0 < B.speed x
  low : ∀ x, B.l x ∈ B.marked → B.speed x ≲ₐ B.σ
  high : ∀ x, B.l x ∉ B.marked → (1:R) ≲ₐ B.speed x
  mass : ∀ u v, u ≤ v → 0 ≤ B.A u v ∧ B.A u v ≲ₐ B.σ ∧ B.A u v ≪ₐ 1
  mono : ∀ a b x y, a ≤ x → x ≤ y → y ≤ b → B.A x y ≤ B.A a b
  joint : ∀ a x b, a ≤ x → x ≤ b → B.A a b = B.A a x + B.A x b
  spread : ∀ i a b, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    B.a i y-B.a i x ≲ₐ B.T*|B.a i x| + B.A a b
  stable : ∀ u v, u ≤ v → Single B.l u v → B.speed u ≲ₐ B.speed v ∧ B.speed v ≲ₐ B.speed u
  travel : ∀ u v, u ≤ v → Single B.l u v → B.A u v ≪ₐ B.speed u
  change : ∀ u v, Switch B.l u v → B.A u v = 0
  order : ∀ u v, Switch B.l u v →
    (B.l u ∈ B.marked ∨ B.l v ∈ B.marked →
      B.S v < B.S u ∧ B.ξ ≪ₐ B.speed u^2*(B.S u-B.S v) ∧
      B.ξ ≪ₐ B.speed v^2*(B.S u-B.S v)) ∧
    (B.l u ∉ B.marked → B.l v ∉ B.marked → max (B.S v-B.S u) 0 ≲ₐ B.ξ)
  pivot : ∀ x, B.l x = B.E → B.P x ≲ₐ B.ξ
  zero : ∀ x, B.Z B.E x = 0
  velocity : ∀ x, 0 < f x
  close : ∀ x, f x - B.speed x ≲ₐ B.T * B.speed x
  fixed : ∀ x, B.l x = B.E → f x = 1
  value : ∀ x, B.Z (B.l x) x - f x * B.S x ≲ₐ |B.P x|+B.ξ
  integral : ∀ u v, u ≤ v → ∀ H J : R, 0 ≤ H → 0 ≤ J →
    (∀ x ∈ Icc u v, B.size x ≤ H) → (∀ x ∈ Icc u v, |B.P x| ≤ J) →
    B.P v - B.P u ≲ₐ B.A u v*H + B.T*(J+B.ξ)
  shift : ∀ u v, u ≤ v → Single B.l u v → ∀ H J K : R, 0 ≤ H → 0 ≤ J → 0 ≤ K →
    (∀ x ∈ Icc u v, B.size x ≲ₐ H) → (∀ x ∈ Icc u v, B.P x ≲ₐ J) →
    (∀ x ∈ Icc u v, B.Y (B.l x) x ≲ₐ K) →
    B.S v - B.S u ≲ₐ B.T * (H + (K + B.ξ/B.speed u + J)/B.σ)


/-- The selected velocity is used only on the active letter. -/
def tune (B : Tape ι κ R) (f : ι → R) : Tape ι κ R := by
  classical
  exact { B with a := fun i x => if B.l x = i then f x else B.a i x }

omit [LinearOrder ι] [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R] in
lemma tune_speed (B : Tape ι κ R) (f : ι → R) (x : ι) : (B.tune f).speed x = f x := by
  simp [speed,tune]

namespace Adjusted
variable (h : B.Adjusted f)
include h

lemma difference (i : κ) (x : ι) :
    (B.tune f).a i x-B.a i x ≲ₐ B.T*B.a i x := by
  classical
  by_cases hi : B.l x = i
  · subst i
    exact (show (B.tune f).speed x-B.speed x ≲ₐ B.T*B.speed x by
      rw [tune_speed]; exact h.close x)
  simp [tune,hi]

lemma similar (i : κ) (x : ι) :
    (B.tune f).a i x ≲ₐ B.a i x ∧ B.a i x ≲ₐ (B.tune f).a i x :=
  ((h.difference i x).faint (h.short.bounded _)).close

lemma near (x : ι) : (B.tune f).speed x ≲ₐ B.speed x ∧ B.speed x ≲ₐ (B.tune f).speed x :=
  h.similar (B.l x) x

omit [IsStrictOrderedRing R] in
lemma reference (x : ι) : (B.tune f).a B.E x = 1 := by
  classical
  by_cases hi : B.l x = B.E
  · simp [tune,hi,h.fixed x hi]
  simp [tune,hi,h.ref]

lemma variation (i : κ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (B.tune f).a i y-(B.tune f).a i x ≲ₐ B.T*|(B.tune f).a i x| + B.A a b := by
  have hm := (h.mass _ _ (hx.1.trans hx.2)).1
  have ht := mul_nonneg h.nn (abs_nonneg ((B.tune f).a i x))
  have hx' := (h.similar i x).2
  have hp := (Dominated.abs_left.mpr (Dominated.abs_right.mpr hx')).mul_left B.T
  have ha := hp.trans (first ht hm)
  have hb := ((Dominated.abs_right.mpr hx').mul_left B.T).trans (first ht hm)
  have hxy := (h.spread i _ _ _ hx _ hy).take ha (last ht hm)
  have hz := ((h.short.weak.bounded _).trans hxy).add hb
  rw [mul_sub,sub_add_cancel] at hz
  have hh := (((h.difference i y).trans hz).add hxy).sub ((h.difference i x).trans hb)
  convert hh using 1
  ring

lemma stable' (hu : u ≤ v) (hs : Single B.l u v) :
    (B.tune f).speed u ≲ₐ (B.tune f).speed v ∧ (B.tune f).speed v ≲ₐ (B.tune f).speed u := by
  have he := h.stable u v hu hs
  exact ⟨(h.near u).1.trans (he.1.trans (h.near v).2),
    (h.near v).1.trans (he.2.trans (h.near u).2)⟩

end Adjusted
end Tape
end IntervalChain
end STLC3
