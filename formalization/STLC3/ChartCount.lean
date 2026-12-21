/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChartQuasi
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


lemma tolerance_le (n : ℕ) : tolerance ℝ n ≤ 1/16 := by
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]

lemma scalar_tol (U : Ultrafilter Ω) (n : ℕ) :
    scalar U (tolerance ℝ n) = tolerance (Value U) n := by
  simp only [scalar,tolerance,along_div,along_mul,along_pow,along_add,along_one,along_num,along_nat]

namespace Chart
variable (F : Chart B d u v) [Fintype κ] [Fintype D] [Nonempty D]
include F

lemma hits (W : B.Window u v D c Q)
    (hb : Sample.Budget (d+2) (tolerance ℝ (Fintype.card κ)) n) :
    Hits (Icc u v) n (B.Straight D c (B.length D c) Q (tolerance (Value U) (Fintype.card κ))) := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset D) (fun k => c k)
    Finset.univ_nonempty
  have hd := F.rescale_driven (D := D) (c := c) (W.pos j)
    (fun i hi => hj ⟨i,hi⟩ (Finset.mem_univ _))
  have hu := F.rescale_uniform W.reg D (c j)
  have hl : 0 < along U (factor B (c j)) := by
    unfold factor
    rw [along_div,along_repr,along_repr]
    exact div_pos W.reg.unit (W.pos j)
  have he := F.rescale_light D (W.small j j.property)
  let δ := tolerance ℝ (Fintype.card κ)
  let G := (F.rescale D (c j)).threshold (factor B (c j))
  have ht (ε : ℝ) (hε : 0 < ε) :
      Hits (Icc u v) n (fun x y => ∀ᶠ i in U,
        Good (F.matrix D c i 0) (G i) δ ε (F.τ x i) (F.τ y i)) :=
    hits_transfer F.left F.right F.mono (hb.strong hu hd hl he hε)
  intro Y hy
  obtain ⟨k,hk,hg⟩ := hits_frequently
    (R := fun ε x y => ∀ᶠ i in U, Good (F.matrix D c i 0) (G i) δ ε (F.τ x i) (F.τ y i))
    ht Y hy
  rw [← scalar_tol]
  exact ⟨k,hk,F.straight (hy _ hk).1 (hy _ hk).2 hg
    (fun _ hx => F.rescale_cost W j j.property hx) (fun _ hx => (W.posQ hx).le)⟩

end Chart

theorem Charts.vector [Fintype κ] (hc : B.Charts d)
    (hb : Sample.Budget (d+2) (tolerance ℝ (Fintype.card κ)) n) : B.VectorEstimate n := by
  classical
  intro u v D c Q W
  let : Nonempty D := ⟨B.E,W.main⟩
  obtain ⟨F⟩ := hc u v W.le
  exact ⟨B.length D c,magnitude B c,F.hits W hb⟩

lemma Charts.estimates [Fintype κ] {m : ℕ} (hc : B.Charts d) (hr : B.Regular)
    (hs : Sample.Budget (d+1) (1/16) n)
    (hv : Sample.Budget (d+2) (tolerance ℝ (Fintype.card κ)) m) : B.Estimates n m :=
  ⟨hr,hc.endpoint hr,hc.sides hr le_rfl hs,hc.variation hr,hc.vector hv⟩

/-- All four high-order estimates are consequences of the real chains.
The bound is uniform in the word, its constants, its number of slots
and the ultrafilter. The order of the chain is d+2. -/
theorem chart_count (k d : ℕ) : ∃ N : ℕ, 0 < N ∧
    ∀ {Ω : Type} {U : Ultrafilter Ω} {ι : Type} [LinearOrder ι] {κ : Type} [Fintype κ]
      (B : Tape ι κ (Value U)), Fintype.card κ = k → B.Regular →
      B.Charts d → B.reverse.Charts d → ¬ Blocks univ N B.block := by
  obtain ⟨n,hn,h₁⟩ := Sample.budget d (by norm_num : (0:ℝ)<1/16) le_rfl
  obtain ⟨m,_,h₂⟩ := Sample.budget (d+1) (tol_pos ℝ k) (tolerance_le k)
  refine ⟨blockCount k n m,by unfold blockCount; positivity,?_⟩
  intro Ω U ι _ κ _ B hk hr hf hb
  subst k
  exact (hf.estimates hr h₁ h₂).limit (hb.estimates hr.reverse h₁ h₂) hn

end Tape
end IntervalChain
end STLC3
