/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PriceProfile
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Param

variable {m n : ℕ} {X : System m} {F : Frame} {b : ℝ≥0} {S : Set (Times n)}
    {i : Fin n → Label m} {p : Times n} {Q : Set State} {K : ℝ}

def Box (K : ℝ) (n : ℕ) : Set (Times n) :=
  {ρ | (∀ k, 1 < ρ k) ∧ ∀ k r, k < r → K * ρ k < ρ r}

lemma box_spread (hp : p ∈ Box K n) (i : Fin n → Label m) (t : Times n) :
    (plan i p t).layout.Spread K := by
  rw [layout,Layout.Spread,List.pairwise_ofFn]
  exact fun k r h => hp.2 k r h

lemma box_open (K : ℝ) (n : ℕ) : IsOpen (Box K n) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
  apply Eventually.and
  · apply eventually_all.mpr
    intro k
    exact (continuous_apply k).continuousAt.eventually (lt_mem_nhds (hp.1 k))
  · apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro r
    by_cases h : k < r
    · have ht : ContinuousAt (fun q : Times n => q r - K*q k) p := by fun_prop
      exact (ht.eventually (lt_mem_nhds (sub_pos.mpr (hp.2 k r h)))).mono
        (fun _ hh _ => sub_pos.mp hh)
    exact Eventually.of_forall (fun _ hh => (h hh).elim)

lemma box_large (hK : 1 ≤ K) (n : ℕ) : Large (Box K n) := by
  have ha : 1 < K+1 := by linarith
  refine open_large (box_open K n) ⟨fun k => (K+1)^(k.val+1),fun _ => one_lt_pow₀ ha
    (Nat.succ_ne_zero _),?_⟩
  intro k r h
  have he : k.val+1+1 ≤ r.val+1 := Nat.succ_le_succ h
  have h₁ := pow_le_pow_right₀ ha.le he
  rw [pow_succ, mul_comm] at h₁
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one K)
    (pow_pos (zero_lt_one.trans ha) _)) h₁

def HasProfile (F : Frame) (i : Fin n → Label m) (X : System m)
    (Q : Set State) (S : Set (Times n)) :=
  ∃ j p, p ∈ S ∧ Nonempty (Profile F i X j Q p)

theorem has_profile (hs : Large S) (hq : FiniteTest (fun x => x ∈ Q))
    (hp : ∀ ρ ∈ S, ∃ j, Possible F i X j b Q ρ) : HasProfile F i X Q S := by
  obtain ⟨j,hj⟩ := hs.choose (R := fun ρ j => Possible F i X j b Q ρ) hp
  obtain ⟨p,hp',he⟩ := profile hj hq (fun _ hp => hp.2)
  exact ⟨j,p,hp'.1,he⟩

/-- Independent price vectors in the two directions allow one direction
to be fixed on the entire indicated set of multipliers. -/
theorem profile_origin (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (i : Fin n → Label m)
    (hs : Large S) (hr : ∀ ρ ∈ S, ∀ k, 1 ≤ ρ k) :
    HasProfile F i X {0} S ∨ HasProfile F.flip i X.opposite {0} S := by
  have hq : FiniteTest (fun x : State => x ∈ ({0} : Set State)) :=
    FiniteTest.vector_eq analyticAt_id analyticAt_const
  by_cases hp : ∀ ρ ∈ S, ∃ j, Possible F i X j 1 {0} ρ
  · exact Or.inl (has_profile hs hq hp)
  push Not at hp
  obtain ⟨ρ,hρ,hp⟩ := hp
  refine Or.inr (has_profile (b := 1) hs hq fun σ hσ => ?_)
  exact (possible_origin ho hX hf hst one_pos i (hr ρ hρ) (hr σ hσ)).resolve_left
    (not_exists.mpr hp)

theorem spread_profile (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hf : ¬ X.PowerBall) (hst : X.STLC) (i : Fin n → Label m) (hK : 1 ≤ K) :
    HasProfile F i X {0} (Box K n) ∨ HasProfile F.flip i X.opposite {0} (Box K n) :=
  profile_origin ho hX hf hst i (box_large hK n) (fun _ hp k => (hp.1 k).le)

end Times
end STLC3
