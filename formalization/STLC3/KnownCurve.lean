/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Excursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {α : Type} {l : Filter α} {K : Base l}

lemma VectorTest.forall_last [FiniteDimensional ℝ H] {Q : α → E → H → Prop}
    (h : VectorTest K (fun a (z : E × H) => Q a z.1 z.2)) :
    VectorTest K (fun a x => ∀ y, Q a x y) := by
  intro β g L e he hL x hx
  have ht : VectorTest L (fun b y => ¬ Q (e b) (x b) y) := by
    intro γ j M u hu hM y hy
    have hv : M.Tuple (fun c => x (u c)) := fun f => hM (hx f)
    exact (h M (he.comp hu) (fun _ ha => hM (hL ha)) (hv.prod hy)).map Not
  apply (ht.fixed.map Not).congr
  exact Eventually.of_forall fun _ => propext (by simp)

namespace Radius

/-- A family of curves with a definable germ of parameters. The
time coordinate is free and may be quantified over separately. -/
def KnownCurve (p : ℝ → ℝ → E) :=
  ∀ ⦃β : Type⦄ ⦃g : Filter β⦄ (L : Base g) ⦃e : β → ℝ⦄, Tendsto e g (𝓝[>] 0) →
    (∀ ⦃a⦄, one.known a → L.known (fun x => a (e x))) →
    ∀ ⦃b⦄, L.known b → L.Tuple (fun x => p (e x) (b x))

namespace KnownCurve
variable {p q : ℝ → ℝ → E} {f g : ℝ → ℝ}

lemma at_time (hp : KnownCurve p) (hf : one.known f) : one.Tuple (fun y => p y (f y)) :=
  hp one tendsto_id (fun _ h => h) hf

lemma reparam (hp : KnownCurve p) (hf : Zoom f) : KnownCurve (fun r => p (f r)) :=
  fun _ _ L _ he hL _ hx => hp L (hf.tends.comp he) (fun _ ha => hL (hf.pull ha)) hx

lemma congr (hp : KnownCurve p) (he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s, p r s = q r s) :
    KnownCurve q := by
  intro β l L e ht hL x hx
  exact (hp L ht hL hx).congr ((ht.eventually he).mono fun _ h => h _)

lemma shift (hp : KnownCurve p) (hf : one.known f) :
    KnownCurve (fun r s => p r (s-f r)) :=
  fun _ _ L _ he hL _ hx => hp L he hL (L.sub hx (hL hf))

lemma branch (hp : KnownCurve p) (hq : KnownCurve q) (hf : one.known f) :
    KnownCurve (fun r s => if s ≤ f r then p r s else q r s) := by
  intro β l L e he hL x hx
  rcases L.dichotomy hx (hL hf) with h|h
  · exact (hp L he hL hx).congr (h.mono fun _ h => (ite_eq_left h).symm)
  exact (hq L he hL hx).congr (h.mono fun _ h => (ite_eq_right h.not_ge).symm)

lemma coord (hp : KnownCurve p) (B : E →L[ℝ] ℝ) :
    KnownCurve (fun y t => B (p y t)) :=
  fun _ _ L _ he hL _ hx => (hp L he hL hx).linear B

lemma level_test (hp : KnownCurve p) (B : E →L[ℝ] ℝ) (hf : one.known f) :
    VectorTest one (fun y t => B (p y t) = f y) :=
  fun _ _ L _ he hL _ hx => L.eq (hp L he hL hx.scalar B) (hL hf)

end KnownCurve
end Radius
end Tame


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}


lemma visit_test {α : Type} {l : Filter α} {K : Base l} {q : α → State}
    (h : K.Tuple q) (F : Frame) (a : ℝ) : Sturm.Fixed l (fun i => Visit F a (q i)) :=
  (K.eq (h (T F a)) (K.const 0)).map₂ (K.lt (K.const 0) (h (Y F))) And

lemma known_visit {p : ℝ → ℝ → State} (h : KnownCurve p) (F : Frame) (a : ℝ) :
    VectorTest one (fun r s => Visit F a (p r s)) :=
  fun _ _ L _ he hL _ hx => visit_test (h L he hL hx.scalar) F a


end Cut
end System
end STLC3
