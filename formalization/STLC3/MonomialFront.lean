/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MovementWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : Plane → ℝ} {Ξ : Finset Power}

namespace Monom


def front (s : Set (ℕ × ℕ)) := {a | Minimal (· ∈ s) a}

lemma front_finite (s : Set (ℕ × ℕ)) : (front s).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain
    (fun _ ha _ hb hne hle => hne (le_antisymm hle (hb.2 ha.1 hle)))

lemma minimal (ha : a ∈ s) : ∃ b ∈ front s, b ≤ a := by
  obtain ⟨b,hb,h⟩ := (isPWO_of_wellQuasiOrderedLE s).exists_le_minimal ha
  exact ⟨b,h,hb⟩

lemma ne_le (ha : a ∈ front s) (hb : b ∈ front s) (hne : a ≠ b) : ¬a ≤ b :=
  fun hle => hne (le_antisymm hle (hb.2 ha.1 hle))

lemma opposed (ha : a ∈ front s) (hb : b ∈ front s) (hne : a ≠ b) :
    (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2) := by
  have h₁ := ne_le ha hb hne
  have h₂ := ne_le hb ha hne.symm
  rcases lt_or_ge a.1 b.1 with h|h
  · exact .inl ⟨h,lt_of_not_ge fun he => h₁ ⟨h.le,he⟩⟩
  have he := lt_of_not_ge fun he => h₂ ⟨h,he⟩
  exact .inr ⟨lt_of_not_ge fun hh => h₁ ⟨hh,he.le⟩,he⟩

def tie (a b : ℕ × ℕ) : Power :=
  ⟨b.1 - a.1,max 1 (a.2-b.2),lt_of_lt_of_le one_pos (le_max_left ..)⟩

def tests (s : Set (ℕ × ℕ)) : Finset Power :=
  let M := (front_finite s).toFinset
  M.biUnion fun a => M.image (tie a)

lemma tie_mem (ha : a ∈ front s) (hb : b ∈ front s) : tie a b ∈ tests s :=
  Finset.mem_biUnion.mpr ⟨a,Finite.mem_toFinset _ |>.mpr ha,
    Finset.mem_image_of_mem _ (Finite.mem_toFinset _ |>.mpr hb)⟩

def val (a : ℕ × ℕ) (x y : Value tiny) := x^a.1*y^a.2

lemma val_pos (a : ℕ × ℕ) (hx : 0 < x) (hy : 0 < y) : 0 < val a x y :=
  mul_pos (pow_pos hx _) (pow_pos hy _)

lemma val_add (a b : ℕ × ℕ) (x y : Value tiny) :
    val (a+b) x y = val a x y * val b x y := by
  simp only [val,Prod.fst_add,Prod.snd_add,pow_add]; ring

lemma val_equiv (a : ℕ × ℕ) (hx : x ∼ₐ u) (hy : y ∼ₐ v) : val a x y ∼ₐ val a u v :=
  (hx.pow _).mul (hy.pow _)

lemma val_lt (hx : x ≪ₐ 1) (hy : y ≪ₐ 1) (h : a ≤ b) (hne : a ≠ b) :
    val b x y ≪ₐ val a x y := by
  rcases h.1.eq_or_lt with h₁|h₁
  · exact (powers_le hx h.1).mul_faint
      (less_power hy (h.2.lt_of_ne fun he => hne (Prod.ext h₁ he)))
  exact (less_power hx h₁).mul (powers_le hy h.2)

def First (s : Set (ℕ × ℕ)) (a : ℕ × ℕ) (x y : Value tiny) :=
  a ∈ s ∧ ∀ b ∈ s, b ≠ a → val b x y ≪ₐ val a x y

end Monom
end FastSector

end STLC3
