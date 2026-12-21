/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveGlue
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

variable {A : κ → ℝ} {D : ℝ → ℝ}

variable (H : ∀ i, (B.slot i).PositiveRun B.Y B.d D m (B.start i))


def roof := ∑ i, 2*(H i).M

lemma height_cap :
    ∀ᶠ s in tiny, ∀ t, shift H s t ≤ roof H/B.σ s := by
  have hu := eventually_all.mpr (fun i => (H i).valid)
  filter_upwards [hu] with s hs t
  have hn (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ 2*(H i).M :=
    mul_nonneg (by norm_num) (hs i).limit
  rw [shift,opened]
  split
  next he =>
    have ht := Ioo_subset_Icc_self (Classical.choose_spec he)
    let i := Classical.choose he
    have hi := hs i
    have hm : 2*(H i).M ≤ roof H :=
      Finset.single_le_sum (f := fun j => 2*(H j).M) hn (Finset.mem_univ i)
    exact (hi.cap ((B.slot i).fraction_mem _ _ hi.pos ht)).trans
      (div_le_div_of_nonneg_right hm hi.unit.1.le)
  by_cases h : Nonempty (Fin n)
  · obtain ⟨i⟩ := h
    exact div_nonneg (Finset.sum_nonneg hn) (hs i).unit.1.le
  let _ : IsEmpty (Fin n) := not_nonempty_iff.mp h
  simp [roof]

lemma integral_error (h : B.Limits m A D) (i : Fin n) (C : ℝ) :
    Tendsto (fun s => ∫ _ in (0:ℝ)..B.total s, C*B.β s) (tiny : Filter ℝ) (𝓝 0) := by
  have hg := (infinitesimal.mp (h.fourth i).2.1).const_mul C
  rw [mul_zero] at hg
  apply hg.congr'
  filter_upwards [along_pos.mp (h.duration i)] with s hs
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,β]
  field_simp

namespace Limits
variable (h : B.Limits m A D)
include h

lemma mass [Finite κ] (i : Fin n) :
    ∃ C : ℝ, ∀ᶠ s in tiny, (∫ t in (0:ℝ)..B.total s, shift H s t) ≤ C := by
  have hs : 0 < along tiny B.σ :=
    (h.segments i).start.core.lower
  have hh := h.width.right (along tiny B.σ)
  rw [div_self hs.ne'] at hh
  have hg : along tiny (fun s => B.total s*(roof H/B.σ s)) ≲ₐ 1 := by
    rw [along_mul,along_div,← mul_div_assoc,mul_comm (along tiny B.total),mul_div_assoc]
    exact (scalar_size tiny _).unit_mul hh
  obtain ⟨C,_,hu⟩ := at_most hg
  refine ⟨C,?_⟩
  filter_upwards [hu,height_cap H,h.rows H i] with s hc ha hr
  apply (intervalIntegral.integral_mono_on hr.le hr.alpha
    (intervalIntegrable_const (c := roof H/B.σ s)) (fun x _ => ha x)).trans
  rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

lemma differential [Fintype κ] (i : Fin n) :
    ∀ᶠ s in tiny, Differential (B.W m A D s) (m+2) (shift H s)
      (fun _ => Fintype.card (κ ⊕ Option κ) * B.β s) 0 0 (B.total s) :=
  (h.rows H i).mono fun _ hs => hs.differential

end Limits
end Portion
end Transport
end STLC3
