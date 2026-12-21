/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CycleCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {κ : Type} {n k p q : ℕ} {i j a b : Fin n} {l : Fin n → κ} {r : κ}
    {P : Fin n → Fin n → Prop}

variable {Q R : Fin n → Fin n → Prop}

def Events (P : Fin n → Fin n → Prop) (k : ℕ) :=
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (u v : ι → Fin n),
    (∀ a, (u a).val+1 = (v a).val) →
    (∀ a b, a < b → v a ≤ u b) → (∀ a, P (u a) (v a)) → Fintype.card ι ≤ k

lemma Events.limited (h : Events P k) : Limited P k := by
  intro q u v he hs hp
  simpa only [Fintype.card_fin] using h (Fin q) u v he hs hp

lemma Events.merge (h : Events P p) (g : Events Q q)
    (he : ∀ i j : Fin n, i.val+1 = j.val → R i j → P i j ∨ Q i j) :
    Events R (p+q) := by
  classical
  intro ι _ _ u v ht hs hr
  let A := fun a => P (u a) (v a)
  have hp : Fintype.card {a // A a} ≤ p :=
    h _ (fun a => u a.val) (fun a => v a.val) (fun a => ht _)
      (fun a b hab => hs a.val b.val hab) (fun a => a.property)
  have hq : Fintype.card {a // ¬A a} ≤ q :=
    g _ (fun a => u a.val) (fun a => v a.val) (fun a => ht _)
      (fun a b hab => hs a.val b.val hab)
      (fun a => (he _ _ (ht a.val) (hr a.val)).resolve_left a.property)
  rw [Fintype.card_subtype_compl] at hq
  omega

end IntervalChain
end STLC3
