/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlotTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale Tame Tame.Radius Tame.Preparation SecondOrder Sheet

namespace Slot
variable {B : Slot} {u t : ℝ → ℝ} {W : Field} {s v : ℝ} {k : ℕ}

variable {κ : Type} {n : ℕ} {Y : κ → Field} {d : κ → ℝ → ℝ}
    {z : Domain} {a b f : Domain → ℝ}

open OnStrip

open IntervalChain
variable {a₀ τ₀ τ₁ t₀ v₀ C D L M : ℝ} {g : Domain → ℝ}

variable {x y : ℝ} {l r : ℝ → ℝ} {G : ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    {A : ℝ → ℝ}

lemma Checked.uniform_speed (h : B.Checked Y d n) (hs : along tiny B.span ≪ₐ 1) (hu : Inside u) :
    ∀ᶠ s in tiny, ∀ v ∈ Icc (0:ℝ) 1,
      B.speed (s,u s)/2 ≤ B.speed (s,v) ∧ B.speed (s,v) ≤ 2*B.speed (s,u s) := by
  apply take_forall
  intro v hv
  have pp : Range (fun _ => 0) (fun _ => 1) :=
    ⟨inside_iff.mpr (left_mem_Icc.mpr zero_le_one),inside_iff.mpr
      (right_mem_Icc.mpr zero_le_one),zero_le_one⟩
  have he := h.stable hs pp (inside_iff.mp hu) (inside_iff.mp hv)
  have ht := he.bound 2 (h.moving hu).le
  norm_num only [Nat.cast_ofNat] at ht
  have hm := h.moving hu
  have hl : observe u B.speed / 2 ≤ observe v B.speed ∧
      observe v B.speed ≤ 2*observe u B.speed := by
    constructor <;> linarith [le_abs_self (observe v B.speed-observe u B.speed),
      neg_le_abs (observe v B.speed-observe u B.speed)]
  unfold observe at hl
  rwa [← along_num tiny 2,← along_div,← along_mul,along_le,along_le,← eventually_and] at hl

namespace Valid
variable (h : B.Valid Y d n C L M g s)
include h

lemma mass (he : EqOn (B.pull s a₀ g) G (Ioo a₀ (a₀+B.span s)))
    (hx : x ∈ Icc a₀ (a₀+B.span s)) (hy : y ∈ Icc a₀ (a₀+B.span s)) (hxy : x ≤ y)
    (hr : ∀ v ∈ Icc (0:ℝ) 1, v₀/2 ≤ B.speed (s,v) ∧ B.speed (s,v) ≤ 2*v₀) :
    (y-x)*v₀/4 ≤ (∫ t in x..y, G t)*B.σ s ∧
    (∫ t in x..y, G t)*B.σ s ≤ 4*((y-x)*v₀) := by
  have hi := (patch_integrable h.width (h.integral _) he).mono_set
    (subset_interval hx.1 hxy hy.2)
  have ha : ∀ᵐ t ∂volume.restrict (Icc x y),
      v₀/4/B.σ s ≤ G t ∧ G t ≤ 4*v₀/B.σ s := by
    filter_upwards [interior_ae x y] with t ht
    have ht' := Ioo_subset_Ioo hx.1 hy.2 ht
    have hu := B.fraction_mem _ _ h.pos (Ioo_subset_Icc_self ht')
    rw [← he ht',pull]
    exact ⟨(div_le_div_of_nonneg_right (by linarith [(hr _ hu).1]) h.unit.1.le).trans
      (h.bounds hu).1,(h.bounds hu).2.trans
        (div_le_div_of_nonneg_right (by linarith [(hr _ hu).2]) h.unit.1.le)⟩
  have hl := intervalIntegral.integral_mono_ae_restrict hxy
    (intervalIntegrable_const (c := v₀/4/B.σ s)) hi (ha.mono fun _ ht => ht.1)
  have hu := intervalIntegral.integral_mono_ae_restrict hxy hi
    (intervalIntegrable_const (c := 4*v₀/B.σ s)) (ha.mono fun _ ht => ht.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  constructor
  · rw [← div_le_iff₀ h.unit.1]
    convert hl using 1
    ring
  rw [← le_div_iff₀ h.unit.1]
  convert hu using 1
  ring

end Valid

def clock (B : Slot) (A u : ℝ → ℝ) (s : ℝ) := B.instant s (A s) (u s)
def mass (B : Slot) (A : ℝ → ℝ) (p : ℝ → ℝ → ℝ) (l r : ℝ → ℝ) :=
  along tiny (fun s => ∫ v in B.clock A l s..B.clock A r s, p s v) * along tiny B.σ

lemma clock_diff (B : Slot) (A l r : ℝ → ℝ) :
    along tiny (B.clock A r) - along tiny (B.clock A l) = B.elapsed l r := by
  unfold clock instant elapsed
  rw [along_add,along_add,along_mul,along_mul]
  ring

lemma Checked.mass (h : B.Checked Y d (n+2)) (hs : along tiny B.span ≪ₐ 1)
    (hv : ∀ᶠ s in tiny, B.Valid Y d n C L M g s)
    (he : ∀ᶠ s in tiny, EqOn (B.pull s (A s) g) (p s) (Ioo (A s) (A s+B.span s)))
    (q : Range l r) :
    B.elapsed l r * observe l B.speed ≲ₐ B.mass A p l r ∧
      B.mass A p l r ≲ₐ B.elapsed l r * observe l B.speed := by
  have hd := (B.clock_diff A l r).symm
  have ht : B.elapsed l r * observe l B.speed / 4 ≤ B.mass A p l r ∧
      B.mass A p l r ≤ 4*(B.elapsed l r * observe l B.speed) := by
    rw [hd]
    unfold Slot.mass observe
    rw [← along_num tiny 4,← along_mul,← along_sub]
    simp only [← along_div,← along_mul,along_le,← eventually_and]
    filter_upwards [hv,he,q.left,q.right,along_le.mp q.order,h.uniform_speed hs q.left]
      with s h₁ h₂ h₃ h₄ h₅ h₆
    exact h₁.mass h₂ (B.instant_mem s _ h₁.pos h₃) (B.instant_mem s _ h₁.pos h₄)
      (add_le_add_right (mul_le_mul_of_nonneg_left h₅ h₁.pos.le) _) h₆
  have nn := mul_nonneg (q.positive h.duration) (h.moving q.left).le
  have hn := (div_nonneg nn (by norm_num : (0:Value tiny) ≤ 4)).trans ht.1
  constructor
  · refine ⟨4,?_⟩
    norm_num only [Nat.cast_ofNat,abs_of_nonneg nn,abs_of_nonneg hn]
    linarith [ht.1]
  refine ⟨4,?_⟩
  simpa only [Nat.cast_ofNat,abs_of_nonneg nn,abs_of_nonneg hn] using ht.2

end Slot
end Transport
end STLC3
