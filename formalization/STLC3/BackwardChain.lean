/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Segments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact endpoints by countable concatenation

Join controls on shrinking disjoint time intervals. Solve a *single* terminal
value problem in the same neighborhood. On each segment uniqueness identifies
the terminal solution with the chosen arc. Continuity pins down its initial
state. No closedness or compactness assertion about reachable sets is needed.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

variable {m : ℕ}

/-- Pasting shifted signals on a descending sequence of open intervals.
Unused times, including switch points, get the zero control. -/
theorem Signal.paste {t : ℕ → ℝ} (ht : Antitone t) (v : ℕ → Signal m) :
    ∃ w : Signal m, ∀ n, ∀ r ∈ Ioo 0 (t n - t (n+1)), w (r + t (n+1)) = v n r := by
  classical
  let I := fun n => Ioo (t (n+1)) (t n)
  let f : ℕ → Control m := fun n z => v n (z - t (n+1))
  let w : Control m := fun z => if h : ∃ n, z ∈ I n then f h.choose z else 0
  have uniq {z : ℝ} {i j : ℕ} (hi : z ∈ I i) (hj : z ∈ I j) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hi.1.not_ge (hj.2.le.trans (ht h)))
    · exact h
    · exact False.elim (hj.1.not_ge (hi.2.le.trans (ht h)))
  have he (n : ℕ) (z : ℝ) (hz : z ∈ I n) : w z = f n z := by
    have hex : ∃ i, z ∈ I i := ⟨n, hz⟩
    simp only [w, dite_eq_left hex, uniq hex.choose_spec hz]
  have mw : Measurable w := by
    intro A hA
    have eq : w ⁻¹' A = (⋃ i, I i ∩ (f i ⁻¹' A)) ∪
        ((⋃ i, I i)ᶜ ∩ ((0 : Control m) ⁻¹' A)) := by
      ext z
      by_cases h : ∃ i, z ∈ I i
      · obtain ⟨i, hi⟩ := h
        rw [mem_preimage, he i z hi, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff,
          mem_iUnion]
        refine ⟨fun h' => Or.inl ⟨i, hi, h'⟩, ?_⟩
        rintro (⟨j, hj, hj'⟩ | h')
        · rwa [uniq hi hj]
        · exact (h'.1 ⟨i, hi⟩).elim
      · have hn : ∀ i, z ∉ I i := not_exists.mp h
        simp [w, hn]
    rw [eq]
    have hm (i : ℕ) : Measurable (f i) := (v i).measurable.comp (measurable_id.sub_const _)
    exact (MeasurableSet.iUnion fun i => measurableSet_Ioo.inter (hm i hA)).union
      ((MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl.inter (measurable_const hA))
  have hw (z) : InCube (w z) := by
    unfold w
    split
    · exact (v _).cube _
    · intro i; simp
  refine ⟨⟨w, mw, hw⟩, ?_⟩
  intro n r hr
  have h : r + t (n+1) ∈ I n := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  change w _ = _
  rw [he n _ h]
  simp [f]

namespace System

variable {X : System m}

/-- A decreasing chain of local arcs converging to the origin defines one
genuine trajectory with the prescribed final point, even if the switching
times accumulate at zero. -/
theorem backward_chain (B : Region X) {t : ℕ → ℝ} {x : ℕ → State}
    (ht : Antitone t) (hp : ∀ n, 0 ≤ t n)
    (ht0 : Tendsto t atTop (𝓝 0)) (hx0 : Tendsto x atTop (𝓝 0))
    (hr : ‖x 0‖ + B.M * t 0 ≤ B.r) (hk : B.K * t 0 ≤ 1 / 2)
    (step : ∀ n, ∃ (u : Signal m) (p : ℝ → State),
      X.Solves u.val (x (n+1)) (t n - t (n+1)) p ∧ p (t n - t (n+1)) = x n ∧
      ∀ r ∈ Icc 0 (t n - t (n+1)), ‖p r‖ ≤ B.r) :
    x 0 ∈ X.reachable (t 0) := by
  choose u p hsol hend hb using step
  obtain ⟨w, hw⟩ := Signal.paste ht u
  obtain ⟨q, hq, he, hqB⟩ := B.solve_back (hp 0) (w.admissible _) hr hk
  have peaks (n : ℕ) : q (t n) = x n := by
    induction n with
    | zero => exact he
    | succ n ih =>
      have hdiff := sub_nonneg.mpr (ht (Nat.le_succ n))
      have hnt := ht (Nat.zero_le n)
      have hlen : t (n+1) + (t n - t (n+1)) ≤ t 0 := by linarith
      have hs := hq.segment B (w.admissible _) hqB (hp (n+1)) hdiff hlen (hw n)
      have hkn : B.K * (t n - t (n+1)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left ((sub_le_self _ (hp _)).trans hnt) B.Kpos.le).trans hk
      have hh := hs.agree (hsol n) B ((u n).admissible _) hkn
        (fun r h => hqB _ ⟨add_nonneg h.1 (hp _), by linarith [h.2]⟩) (hb n)
        (right_mem_Icc.mpr hdiff) (by simp [hend n, ih]) (left_mem_Icc.mpr hdiff)
      simpa [(hsol n).initial] using hh
  have hts : Tendsto t atTop (𝓝[Icc 0 (t 0)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall fun n => ⟨hp n, ht (Nat.zero_le n)⟩⟩
  have hinit : q 0 = 0 := tendsto_nhds_unique
    ((hq.continuousOn 0 (left_mem_Icc.mpr (hp 0))).tendsto.comp hts)
    (hx0.congr' (Eventually.of_forall fun n => (peaks n).symm))
  exact ⟨t 0, hp 0, le_rfl, w.val, q, w.admissible _, hinit ▸ hq, he⟩

end System
end STLC3
