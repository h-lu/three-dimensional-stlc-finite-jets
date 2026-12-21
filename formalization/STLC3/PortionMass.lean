/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PortionLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation Tame.OnStrip
open IntervalChain IntervalChain.Place Slot Times

namespace Portion
variable {κ : Type} {n m : ℕ} {B : Portion κ n} {i j k : Fin n} {r : κ}
    {x y z : Place n (Value tiny)} {s t u v L : ℝ}

variable {f : Fin n → Domain → ℝ}

/-- With a fixed finite word, the cost of any subinterval can be
checked separately on each letter occurrence at its start. -/
def Budget (B : Portion κ n) :=
  ∀ i, along tiny (B.slot i).span * OnStrip.observe (fun _ => 0) (B.slot i).speed
    ≲ₐ along tiny B.σ

namespace Profile
variable (H : B.Profile m)

lemma speed_eq (he : x.slot = i) :
    H.tape.speed x = OnStrip.observe x.frac (B.slot i).speed := by
  subst i
  rfl

lemma stable_same (hxy : x ≤ y) (he : x.slot = y.slot) :
    H.tape.speed y - H.tape.speed x ≪ₐ H.tape.speed x := by
  rw [H.speed_eq he.symm,H.speed_eq (x := x) rfl]
  have p := Place.range hxy he
  exact (H.geometry.checked x.slot).stable (H.geometry.length _) p p.start p.stop

lemma stable (hxy : x ≤ y) (he : Single H.tape.l x y) :
    H.tape.speed x ≲ₐ H.tape.speed y ∧ H.tape.speed y ≲ₐ H.tape.speed x :=
  (H.stable_same hxy ((Place.single H.geometry.reduced hxy).mp he)).close.symm

lemma travel (hxy : x ≤ y) (he : Single H.tape.l x y) :
    H.mass x y ≪ₐ H.tape.speed x :=
  (H.mass_bounds hxy ((Place.single H.geometry.reduced hxy).mp he)).2.faint
    (((H.geometry.positive.span hxy).faint H.geometry.short).bounded _)

lemma entry (x : Place n (Value tiny)) :
    H.tape.speed x ≲ₐ OnStrip.observe (fun _ => 0) (B.slot x.slot).speed := by
  have p : Slot.Range (fun _ => 0) x.frac :=
    ⟨inside_iff.mpr (left_mem_Icc.mpr zero_le_one),x.inside,
      (inside_iff.mp x.inside).1⟩
  exact ((H.geometry.checked x.slot).stable (H.geometry.length _) p p.start p.stop).close.1

lemma whole_mass (hb : B.Budget) (hxy : x ≤ y) :
    H.mass x y ≲ₐ H.tape.σ ∧ H.mass x y ≪ₐ 1 := by
  refine pieces hxy (fun a b => H.mass a b ≲ₐ H.tape.σ ∧ H.mass a b ≪ₐ 1)
    ?_ ?_ ?_
  · intro a _ b _ hab he
    have h₁ := (H.mass_bounds hab he).2
    have h₂ : B.atTime b-B.atTime a ≲ₐ along tiny (B.slot a.slot).span := by
      rw [B.time_diff he]
      have p := Place.range hab he
      have ht := H.geometry.positive.duration a.slot
      exact below (p.positive ht) (p.upper ht)
    exact ⟨h₁.trans ((h₂.mul (H.entry a)).trans (hb _)),
      h₁.faint ((h₂.faint (H.geometry.length _)).mul_bound (H.bounded _ _))⟩
  · intro a _ b _ hj
    rw [H.change hj]
    exact ⟨no_size _,no_cost _⟩
  intro a b c ha hb h₁ h₂
  rw [H.joint ha hb]
  exact ⟨h₁.1.add h₂.1,h₁.2.add h₂.2⟩

end Profile
end Portion
end Transport
end STLC3
