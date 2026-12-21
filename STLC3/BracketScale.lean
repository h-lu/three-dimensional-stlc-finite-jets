/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BracketOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
variable {κ : Type} {E V W : Field} {x y : State} {d k : ℕ} {s t : ℝ}

variable {φ : State → State} {J Y : Field} {c : Fin (d+1) → State → ℝ}

/-- Both the spatial coordinates and the two time units may change. -/
lemma scaled_ad (he : AnalyticAt ℝ E x) (hv : AnalyticAt ℝ V x)
    (hj : AnalyticAt ℝ J (φ x)) (hy : AnalyticAt ℝ Y (φ x))
    (hre : Relates φ x (s • E) J) (hrv : Relates φ x (t • V) Y) (k : ℕ) :
    ad J Y k (φ x) = fderiv ℝ φ x ((s^k*t) • ad E V k x) := by
  have hs : AnalyticAt ℝ (s • E) x := analyticAt_const.smul he
  have ht : AnalyticAt ℝ (t • V) x := analyticAt_const.smul hv
  have hh := (ad_related hs ht hj hy hre hrv k).atPoint
  rw [(ad_scale he hv k s t).eq_of_nhds,Pi.smul_apply] at hh
  exact hh.symm

def scaled (c : Fin (d+1) → State → ℝ) (x : State) (s : ℝ) (j : Fin (d+1)) :=
  s^(d+1-j.val)*c j x

theorem Closure.transport (hc : Closure E V d c x) (he : AnalyticAt ℝ E x)
    (hv : AnalyticAt ℝ V x) (hj : AnalyticAt ℝ J (φ x)) (hy : AnalyticAt ℝ Y (φ x))
    (hre : Relates φ x (s • E) J) (hrv : Relates φ x (t • V) Y) :
    ad J Y (d+3) (φ x) = ∑ j, scaled c x s j • ad J Y (j.val+2) (φ x) := by
  have hh := scaled_ad he hv hj hy hre hrv
  unfold Closure at hc
  rw [hh,hc,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hh,← map_smul,smul_smul,smul_smul,scaled]
  congr 2
  rw [show d+3 = d+1-i.val + (i.val+2) by omega,pow_add]
  ring

lemma scaled_bound {L : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hc : ∀ j, |c j x| ≤ L) (i) : |scaled c x s i| ≤ L := by
  rw [scaled,abs_mul,abs_pow,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans (hc i)

lemma last_pairing {L M σ : ℝ} (p : State →L[ℝ] ℝ) (E V : Field)
    (hd : Fin (d+1) → ℝ) (he : ad E V (d+3) x =
      ∑ j, hd j • ad E V (j.val+2) x)
    (hσ : σ ∈ Icc (0:ℝ) 1) (hl : ∀ j, |hd j| ≤ L)
    (hm : ∀ j : Fin (d+1), |σ^(j.val+1)*p (ad E V (j.val+2) x)| ≤ M) :
    |σ^(d+1)*p (ad E V (d+3) x)| ≤ ((d+1:ℕ):ℝ)*(L*M) := by
  rw [he,map_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (d+1), L*M := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul,smul_eq_mul,mul_left_comm,abs_mul]
      refine mul_le_mul (hl j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hl j))
      refine le_trans ?_ (hm j)
      rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hσ.1]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hσ.1 hσ.2 (by omega)) (abs_nonneg _)
    _ = _ := by simp

lemma uniform_closure [Finite κ] (V : κ → Field) (h : ∀ i, AnalyticAt ℝ (V i) 0) :
    ∃ (d : ℕ) (L : ℝ), 1 ≤ L ∧ ∀ᶠ x in 𝓝 (0:State),
      ∀ i j (s t : ℝ), s ∈ Icc (0:ℝ) 1 → ∀ (φ : State → State) (J Y : Field),
      AnalyticAt ℝ J (φ x) → AnalyticAt ℝ Y (φ x) →
      Relates φ x (s • V i) J → Relates φ x (t • V j) Y →
      ∃ c : Fin (d+1) → ℝ, (∀ k, |c k| ≤ L) ∧
        ad J Y (d+3) (φ x) = ∑ k, c k • ad J Y (k.val+2) (φ x) := by
  obtain ⟨d,c,hc,he⟩ := common_order V h
  obtain ⟨r,hr⟩ := Finite.bddAbove_range (fun j => |c j 0|)
  let L := max 1 (r+1)
  have hl (j) : |c j 0| < L :=
    (lt_of_le_of_lt (hr (mem_range_self j)) (lt_add_one r)).trans_le (le_max_right _ _)
  have hd : ∀ᶠ x in 𝓝 (0:State), ∀ j, |c j x| ≤ L :=
    eventually_all.mpr fun j => ((hc j).continuousAt.abs.eventually
      (gt_mem_nhds (hl j))).mono fun _ h' => h'.le
  refine ⟨d,L,le_max_left _ _,?_⟩
  filter_upwards [hd,he,eventually_all.mpr fun i => (h i).eventually_analyticAt]
    with x hx hh hv
  intro i j s t hs φ J Y hj hy hre hrv
  exact ⟨scaled c x s,scaled_bound hs hx,
    (hh i j).transport (hv i) (hv j) hj hy hre hrv⟩

end Transport
end STLC3
