/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Successive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy
open Tame
variable {D k : ℕ} {R S : Times D → Prop} {d : Fin D}
    {p y : Fin D → ℕ}

def powersAt (d : Fin D) (y p : Fin D → ℕ) (s : ℝ) : Times D :=
  fun i => if i < d then reciprocal y i else s^(p i)

lemma powers_func (d : Fin D) (y p : Fin D → ℕ) : Func (powersAt d y p) := by
  apply Func.pi
  intro i
  by_cases hi : i < d
  · simpa only [powersAt,ite_eq_left hi] using Func.const (E := ℝ) (reciprocal y i)
  simpa only [powersAt,ite_eq_right hi] using Func.id.pow (E := ℝ) (p i)

def Powers (d : Fin D) (p : Fin D → ℕ) (k : ℕ) :=
  p d = 1 ∧ ∀ i, d ≤ i → i.val < k → 0 < p i

theorem Levels.powers (he : Levels k R) (hr : Rel R) (hd : d.val < k) :
    ∃ y p, Powers d p k ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), R (powersAt d y p s) := by
  induction k generalizing R with
  | zero => omega
  | succ k ih =>
    have hf := levels_succ.mp he
    rcases (Nat.le_of_lt_succ hd).eq_or_lt with h|h
    · subst k
      obtain ⟨y,hy,ht⟩ := hf.freeze
      let p := fun i : Fin D => if i = d then 1 else 0
      have hp : Powers d p (d.val+1) := by
        refine ⟨by simp [p],?_⟩
        intro i hi hk
        have hx : i = d := by omega
        simp [p,hx]
      refine ⟨y,p,hp,?_⟩
      filter_upwards [ht] with s hs
      suffices powersAt d y p s = enter d.val (reciprocal y) s by rwa [this]
      funext i
      rcases lt_trichotomy i d with hi|rfl|hi
      · simp [powersAt,enter,hi,show i.val ≠ d.val by omega]
      · simp [powersAt,enter,p]
      simp [powersAt,enter,not_lt.mpr hi.le,p,hi.ne',reciprocal,
        show i.val ≠ d.val by omega,hy i hi.le]
    obtain ⟨y,p,hp,ht⟩ := ih hf (enter_rel hr k).right h
    obtain ⟨n,hn,hg⟩ := (enter_rel hr k).power (powers_func d y p) ht
    let u := fun i : Fin D => if i.val = k then n else p i
    refine ⟨y,u,⟨by simp [u,h.ne,hp.1],?_⟩,?_⟩
    · intro i hi hk
      unfold u
      split
      · exact hn
      exact hp.2 _ hi (by omega)
    filter_upwards [hg] with s hs
    have hu : powersAt d y u s = enter k (powersAt d y p s) (s^n) := by
      funext i
      by_cases hi : i.val = k
      · simp [powersAt,enter,u,hi,show ¬i < d by omega]
      simp [powersAt,enter,u,hi]
    rw [hu]
    exact hs

lemma Powers.layers (hp : Powers d p D) (y : Fin D → ℕ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    Layers d y (powersAt d y p s) s := by
  refine ⟨?_,by simp [powersAt,hp.1],fun _ hi => ite_eq_left hi,?_⟩
  · intro i
    unfold powersAt
    split
    · exact valid_reciprocal _ _
    exact ⟨pow_pos hs.1 _,pow_le_one₀ hs.1.le hs.2⟩
  intro i hi
  rw [powersAt,ite_eq_right (not_lt.mpr hi)]
  exact (pow_le_pow_of_le_one hs.1.le hs.2 (hp.2 i hi i.isLt)).trans (pow_one _).le

theorem freeze {ι : Type} [Finite ι] {W : ι → Times D × ℝ → Prop}
    (hw : ∀ i, Rel (W i))
    (he : ∀ h, Valid h → ∃ᶠ l in 𝓝[>] (0:ℝ), ∃ i, W i (h,l))
    (d : ι → Fin D) :
    ∃ i y p, ∃ L : ℕ, Powers (d i) p D ∧ 0 < L ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), W i (powersAt (d i) y p s,s^L) := by
  let A := fun i h => ∀ᶠ r in 𝓝[>] (0:ℝ), W i (h,r)
  have h₁ : ∀ i, Rel (A i) := fun i => (hw i).right
  have h₂ : Levels D (fun h => ∃ i, A i h) := by
    apply (levels_valid D D).mono
    intro h hv
    obtain ⟨i,hi⟩ := frequently_exists.mp (he h hv)
    exact ⟨i,(hw i).upgrade hi⟩
  obtain ⟨i,hi⟩ := levels_choose h₁ h₂
  obtain ⟨y,p,hp,hu⟩ := hi.powers (h₁ _) (d i).isLt
  obtain ⟨L,hL,hv⟩ := (hw i).power (powers_func _ _ _) hu
  exact ⟨i,y,p,L,hp,hL,hv⟩

end Hierarchy
end STLC3
