/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveRun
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

variable {D : ℝ → ℝ}

open IntervalChain
variable {a₀ y T ε θ m : ℝ → ℝ} {A : κ → ℝ}

namespace PositiveRun
variable (H : B.PositiveRun Y d D n a₀)


lemma shift_bound (i : κ) (hk : k < n+2)
    (hy : along tiny y ∈ Icc (along tiny a₀) (along tiny H.stop)) :
    ErrorRate H.Z H.α i k y ≲ₐ
      |along tiny (fun s => H.Z s i k (y s))| +
      |along tiny (fun s => H.Z s H.active 0 (y s))| +
      (|along tiny (fun s => H.P s H.reference (y s))| + along tiny H.ζ)/along tiny B.σ := by
  simp only [← along_abs,← along_add,← along_div]
  apply limited (C := H.C)
  filter_upwards [H.valid,along_icc.mp hy] with s hs hx
  have hu := B.fraction_mem _ _ hs.pos hx
  have hd := ((hs.all _ hu).Z k (hs.fields _ hu i)).differentiableAt
  rw [H.reference_pay,H.active_Z,Z,column,B.pull_deriv _ _ hd]
  exact (hs.fits _ hu).2 (i,⟨k,hk⟩)

lemma tail (i : κ) (hy : along tiny y ∈ Icc (along tiny a₀) (along tiny H.stop))
    (hA : ∀ i, 0 < A i) (hh : History (H.rows A ε) (n+1) y m) :
    along tiny (fun s => H.α s (y s)*H.Z s i (n+2) (y s)) ≲ₐ along tiny m := by
  have hp := (scalar_size tiny (A i)).bounded (along tiny m)
  rw [← along_const,← along_mul] at hp
  apply Dominated.trans _ hp
  apply limited (C := 2*H.M*((n+1:ℕ):ℝ)*H.L)
  filter_upwards [H.valid,along_icc.mp hy,hh] with s hs hx hm
  rw [abs_of_nonneg (mul_nonneg (hA i).le hm.1)]
  apply hs.tail_bound i (B.fraction_mem _ _ hs.pos hx)
  intro j
  have hj := hm.2 (.inl i) (j.val+1) (by omega)
  rw [rows,weighted,ite_eq_left (by omega),abs_div,abs_of_pos (hA i),div_le_iff₀ (hA i),
    mul_comm (m s)] at hj
  exact hj

lemma remove_last (i : κ) (hk : k < n+2)
    (hy : along tiny y ∈ Icc (along tiny a₀) (along tiny H.stop))
    (hA : ∀ i, 0 < A i) (hh : History (H.rows A ε) k y m) :
    excess n H.Z H.α i k y - ErrorRate H.Z H.α i k y ≲ₐ along tiny m := by
  rcases (show k ≤ n+1 by omega).eq_or_lt with rfl|hl
  · simp only [excess,ErrorRate,lt_self_iff_false,ite_false,mul_zero,sub_zero,
      along_sub,sub_sub_cancel]
    exact H.tail i hy hA hh
  simp only [excess,ErrorRate,ite_eq_left (show k+1<n+2 by omega),sub_self,no_size]

lemma rate (i : κ) (hk : k < n+2)
    (hy : along tiny y ∈ Icc (along tiny a₀) (along tiny H.stop))
    (hA : ∀ i, 0 < A i) (he : 0 < along tiny ε)
    (ht : along tiny T ≲ₐ along tiny ε) (hσ : along tiny T ≲ₐ along tiny B.σ)
    (hh : History (H.rows A ε) k y m) :
    along tiny T * excess n H.Z H.α i k y ≲ₐ along tiny ε * along tiny m := by
  have hs : 0 < along tiny B.σ := along_pos.mpr (H.valid.mono fun _ hs => hs.unit.1)
  have hz := H.shift_bound i hk hy
  have hF := Dominated.abs_left.mpr (hh.Z_bound i (hA i) hk le_rfl)
  have hG := Dominated.abs_left.mpr (hh.Z_bound H.active (hA _) hk (Nat.zero_le _))
  have hP := (Dominated.abs_left.mpr (hh.P_bound H.reference he)).add (hh.fee he)
  have hd := (hσ.right (along tiny B.σ))
  rw [div_self hs.ne'] at hd
  have h₁ := (hz.mul_left (along tiny T))
  rw [mul_add,← mul_div_assoc,← div_mul_eq_mul_div] at h₁
  have h₂ := h₁.take (ht.mul (hF.add hG)) (hd.unit_mul hP)
  have h₃ := ht.mul (H.remove_last i hk hy hA hh)
  rw [mul_sub] at h₃
  simpa only [sub_add_cancel] using h₃.add h₂

end PositiveRun
end Slot
end Transport
end STLC3
