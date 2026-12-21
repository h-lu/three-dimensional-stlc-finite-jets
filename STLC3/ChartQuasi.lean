/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChartBundle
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
variable {Ω : Type} {U : Ultrafilter Ω} {ι : Type} [LinearOrder ι] {κ : Type}
  {u v w x y z p q : ι} {M H K A : Value U} {d n : ℕ} {i : κ}
  {Q : ι → Value U} {D : Set κ} {c : κ → Value U}
namespace Tape
variable {B : Tape ι κ (Value U)}

variable [Fintype D]
namespace Chart
variable (F : Chart B d u v)

variable {G : Ω → ℝ → ℝ} {δ : ℝ}

def Repeats (F : Chart B d u v) (D : Set κ) [Fintype D] (c : κ → Value U)
    (G : Ω → ℝ → ℝ) (δ : ℝ) (x y : ι) :=
  ∃ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in U, Good (F.matrix D c i 0) (G i) δ ε (F.τ x i) (F.τ y i)


include F

lemma compare {s t : ι} (hs : s ∈ Icc u v) (ht : t ∈ Icc u v)
    (hg : ∃ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in U,
      ‖F.matrix D c i 0 (F.τ s i)‖ ≤ 2*‖F.matrix D c i 0 (F.τ t i)‖ + ε * G i (F.τ z i))
    (hb : along U (fun i => G i (F.τ z i)) ≲ₐ H) (hp : 0 ≤ H) :
    B.length D c s ≤ 2*B.length D c t + H/100 := by
  obtain ⟨ε,hε,he⟩ := (hg.and_eventually (small_scalar hb hp)).exists
  have hh := along_le.mpr hε
  rw [along_add,along_mul,along_num,along_mul,F.matrix_norm hs,F.matrix_norm ht] at hh
  exact hh.trans (add_le_add_right he _)

lemma quasi (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (hh : F.Repeats D c G δ x y)
    (hc : ∀ t ∈ Icc u v, along U (fun i => G i (F.τ t i)) ≲ₐ Q t)
    (hp : ∀ t ∈ Icc u v, 0 ≤ Q t) :
    Rises (B.length D c) Q x y ∨ Falls (B.length D c) Q x y := by
  have hf := hh.mono fun ε h => Ultrafilter.eventually_or.mp
    (h.mono fun _ he => he.2)
  have hi := Icc_subset_Icc hx.1 hy.2
  rcases frequently_or_distrib.mp hf with hg|hg
  · left
    intro r hr t ht hrt
    refine F.compare (G := G) (z := t) (hi hr) (hi ht) ?_ (hc _ (hi ht)) (hp _ (hi ht))
    apply hg.mono
    intro ε h
    filter_upwards [h,F.timed hx hy hr,F.timed hx hy ht,
      along_le.mp (F.mono (hi hr) (hi ht) hrt)] with i hi' ha hb he
    exact hi' _ ha _ hb he
  right
  intro r hr t ht hrt
  refine F.compare (G := G) (z := t) (hi ht) (hi hr) ?_ (hc _ (hi ht)) (hp _ (hi ht))
  apply hg.mono
  intro ε h
  filter_upwards [h,F.timed hx hy hr,F.timed hx hy ht,
    along_le.mp (F.mono (hi hr) (hi ht) hrt)] with i hi' ha hb he
  exact hi' _ ha _ hb he

lemma visible (hz : z ∈ Icc u v) (hp : 0 < B.length D c z)
    (hb : Q z ≤ 10*B.length D c z) (hn : 0 ≤ Q z)
    (hg : along U (fun i => G i (F.τ z i)) ≲ₐ Q z) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in U, Visible (F.matrix D c i 0) (G i) ε (F.τ z i) := by
  filter_upwards [small_scalar hg hn] with ε he
  rw [← F.matrix_norm (c := c) hz] at hp hb
  have hx := he.trans (show Q z / 100 ≤ along U
      (fun i => ‖F.matrix D c i 0 (F.τ z i)‖) by linarith)
  rw [scalar,← along_mul,along_le] at hx
  filter_upwards [along_pos.mp hp,hx] with i hi hi'
  exact ⟨norm_pos_iff.mp hi,hi'⟩

lemma straight (hx : x ∈ Icc u v) (hy : y ∈ Icc u v)
    (hh : F.Repeats D c G δ x y)
    (hc : ∀ t ∈ Icc u v, along U (fun i => G i (F.τ t i)) ≲ₐ Q t)
    (hp : ∀ t ∈ Icc u v, 0 ≤ Q t) :
    B.Straight D c (B.length D c) Q (scalar U δ) x y := by
  refine ⟨F.quasi hx hy hh hc hp,?_⟩
  intro p h₁ q h₂ he hf ha hb j hj
  have hi := Icc_subset_Icc hx.1 hy.2
  have h₃ := hi h₁
  have h₄ := hi h₂
  obtain ⟨ε,hg,hl,hr⟩ := (hh.and_eventually
    ((F.visible h₃ he ha (hp _ h₃) (hc _ h₃)).and
      (F.visible h₄ hf hb (hp _ h₄) (hc _ h₄)))).exists
  let k : D := ⟨j,hj⟩
  rw [← F.matrix_unit (c := c) h₃ k,← F.matrix_unit (c := c) h₄ k,
    ← along_sub,← along_abs,scalar,along_le]
  filter_upwards [hg,hl,hr,F.timed hx hy h₁,F.timed hx hy h₂] with i h₅ h₆ h₇ h₈ h₉
  exact (vec_coord _ k).trans (h₅.1.distance h₉ h₈ h₇ h₆).le

end Chart
end Tape
end IntervalChain
end STLC3
