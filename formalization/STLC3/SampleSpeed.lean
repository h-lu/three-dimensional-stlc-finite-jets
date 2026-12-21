/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale
variable {Ω : Type} {U : Ultrafilter Ω} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Ω → ℕ → ℝ → E} {Z : Ω → ℕ → ℝ → ℝ}
  {x y z C : Ω → ℝ} {M N H K : Value U} {d n : ℕ}

namespace Sample
variable {F : Sample Ω}


def increment (F : Sample Ω) (x y : Ω → ℝ) (i : Ω) :=
  ∫ t in x i..y i, F.α i t

lemma relative (h : M ≪ₐ N) : M/N ≪ₐ 1 := by
  by_cases he : N = 0
  · simp [he]
  exact Faint.div (by rwa [one_mul]) he

theorem Uniform.ends (h : F.Uniform U) (hd : 1 < d) (hz : F.Drives U d Z)
    (ha : along U (trace Z 0 F.a) ≲ₐ M) (hb : along U (trace Z 0 F.b) ≲ₐ M)
    (hc : along U F.cost ≲ₐ M) (hm : along U F.mass*H ≲ₐ M) (hs : F.SignedAt U Z H) :
    along U F.mass * along U (trace Z 1 F.b) ≲ₐ M := by
  obtain ⟨L,hL,he⟩ := hz.signed_bound hd hs
  obtain ⟨k,_,hk⟩ := h.speed hd hz
  let R := fun i => |trace Z 0 F.a i| + |trace Z 0 F.b i|
  have hR : along U R ≲ₐ M := by
    unfold R
    rw [along_add,along_abs,along_abs]
    exact (Dominated.abs_left.mpr ha).add (Dominated.abs_left.mpr hb)
  have hl : |along U F.mass * along U (trace Z 1 F.b)| ≤
      scalar U k * (along U R + along U F.mass * along U L + along U F.cost) := by
    rw [abs_mul,abs_of_nonneg hz.base,← along_abs,← along_mul,scalar,← along_mul,
      ← along_add,← along_add,← along_mul,along_le]
    filter_upwards [hk,he] with i hi hl
    exact hi.1 _ _ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hl.1
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)) hl.2
  exact (via hl).trans (((scalar_size U k).bounded _).trans
    ((hR.add ((hL.mul_left _).trans hm)).add hc))

lemma Drives.peak (hz : F.Drives U d Z) (hd : 0 < d)
    (hm : ∀ t, F.during U t → along U (trace Z 0 t) ≲ₐ M) :
    ∃ L : Ω → ℝ, along U L ≲ₐ M ∧ ∀ᶠ i in U, 0 ≤ L i ∧
      ∀ t ∈ Icc (F.a i) (F.b i), |Z i 0 t| ≤ L i := by
  obtain ⟨L,hL,h₁⟩ := interval_max (U := U)
    (f := fun i t => |Z i 0 t|)
    ((hz.cont hd).mono fun _ h => ⟨h.1,h.2.abs⟩)
    (K := M) (fun x hx => by rw [along_abs]; exact Dominated.abs_left.mpr (hm x hx))
  refine ⟨L,hL,?_⟩
  filter_upwards [h₁,hz] with i hi hg
  exact ⟨(abs_nonneg _).trans (hi _ (left_mem_Icc.mpr hg.le)),hi⟩

theorem Uniform.variation (h : F.Uniform U) (hd : 1 < d) (hz : F.Drives U d Z)
    (hx : F.during U x) (hy : F.during U y) (hxy : along U x ≤ along U y)
    (ha : along U (F.increment x y) ≪ₐ along U F.mass)
    (hc : along U F.cost ≪ₐ M)
    (hm : ∀ t, F.during U t → along U (trace Z 0 t) ≲ₐ M) :
    along U (trace Z 0 y)-along U (trace Z 0 x) ≪ₐ M := by
  obtain ⟨L,hL,he⟩ := hz.peak (by omega) hm
  obtain ⟨k,_,hk⟩ := h.speed hd hz
  let eps := fun i => F.C i*(F.b i-F.a i)
  have hl : |along U (trace Z 0 y)-along U (trace Z 0 x)| ≤
      along U (F.increment x y)/along U F.mass *
        (scalar U k * (along U L + along U F.cost)) +
        (along U eps * along U L + along U F.cost) := by
    rw [← along_sub,← along_abs,scalar,← along_div,← along_add,← along_mul,← along_mul,
      ← along_mul,← along_add,← along_add,along_le]
    filter_upwards [hk,he,along_icc.mp hx,along_icc.mp hy,along_le.mp hxy] with i hi hl hu hv ht
    exact hi.2 _ hl.1 hl.2 _ hu _ hv ht
  have ht := ((scalar_size U k).bounded _).trans (hL.add hc.weak)
  exact (via hl).faint (((relative ha).bounded _ |>.trans ht).add
    (((h.epsilon.bounded _).trans hL).add hc))

end Sample
end IntervalChain
end STLC3
