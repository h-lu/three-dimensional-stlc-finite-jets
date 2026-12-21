/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PullTests

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m n k : ℕ} {X : System m} {F : Frame} {c : ℝ}

/-- Uniformize over both list lengths and both independent letter assignments. -/
lemma uniform_letters {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] (N : ℕ)
    (P : ∀ {n k : ℕ}, (Fin n → Label m) → (Fin k → Label m) → E n → E k → Prop)
    (h : ∀ (n k : ℕ) (j : Fin n → Label m) (l : Fin k → Label m),
      ∀ᶠ z in 𝓝 (0:E n × E k), P j l z.1 z.2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ n ≤ N, ∀ k ≤ N, ∀ (j : Fin n → Label m) (l : Fin k → Label m)
      (x : E n) (y : E k), ‖x‖ ≤ r → ‖y‖ ≤ r → P j l x y := by
  have hs : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ n ∈ Finset.range (N+1), ∀ k ∈ Finset.range (N+1),
      ∀ (j : Fin n → Label m) (l : Fin k → Label m) (x : E n) (y : E k),
      ‖x‖ ≤ r → ‖y‖ ≤ r → P j l x y := by
    refine (eventually_all_finset _).mpr (fun n _ => (eventually_all_finset _).mpr
      (fun k _ => eventually_all.mpr fun j => eventually_all.mpr fun l => ?_))
    obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff_ball.mp (h n k j l)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr x y hx hy
    exact he (x,y) (by rw [mem_ball,dist_zero_right,Prod.norm_def]
                       exact (max_le hx hy).trans_lt hr.2)
  simpa only [Finset.mem_range,Nat.lt_succ_iff] using hs

namespace JumpWord

abbrev Values (n : ℕ) := Fin n → ℝ × State

def independent (j : Fin n → Label m) : JumpWord m (Values n) :=
  List.ofFn fun i => (j i,fun t => (t i).1,fun t => (t i).2)

lemma independent_based (j : Fin n → Label m) : (independent j).Based := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  have hh := (ContinuousLinearMap.proj i : Values n →L[ℝ] ℝ × State).analyticAt 0
  exact ⟨⟨(analytic_fst _).comp hh,rfl⟩,(analytic_snd _).comp hh,rfl⟩

theorem bounded_comparison (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (R : ℝ) (hc : 0 < c) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ n ≤ N, ∀ k ≤ N, ∀ (j : Fin n → Label m) (l : Fin k → Label m)
      (x : Values n) (y : Values k), ‖x‖ ≤ r → ‖y‖ ≤ r →
      (independent j).Allowed F.Z R x → (independent l).Allowed (-F.Z) R y →
      F.gain c ((independent j).finish X x 0) ((independent l).finish X.opposite y 0) ≤ 0 :=
  uniform_letters (m := m) (E := Values) N (fun j l x y =>
    (independent j).Allowed F.Z R x → (independent l).Allowed (-F.Z) R y →
    F.gain c ((independent j).finish X x 0) ((independent l).finish X.opposite y 0) ≤ 0)
    (fun _ _ j l => compare ho hX hfail (independent_based j) (independent_based l) R hc)

end JumpWord

namespace Frame.Oriented

theorem compare_slots (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hc : 0 < c) (j : Fin n → Label m) (l : Fin k → Label m) :
    ∀ᶠ z in 𝓝 (0:(Fin n → ℝ) × (Fin k → ℝ)),
      (slots j).Positive z.1 → (slots l).Positive z.2 →
      F.gain c (X.run (slots j) z.1 0) (X.opposite.run (slots l) z.2 0) ≤ 0 :=
  (System.RouteFamily.word (R := 0) (slots_based j) analyticAt_const rfl).compare_pair
    (System.RouteFamily.word (slots_based l) analyticAt_const rfl) ho hX hf
      (X.run0_analytic (slots_based j)) (X.run_zero (slots_based j))
      (X.opposite.run0_analytic (slots_based l)) (X.opposite.run_zero (slots_based l)) hc

theorem compare_schedules (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hc : 0 < c) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w v : Schedule m, w.length ≤ N → v.length ≤ N →
      w.Positive () → v.Positive () → w.time () ≤ r → v.time () ≤ r →
      F.gain c (X.run w () 0) (X.opposite.run v () 0) ≤ 0 := by
  have hh := uniform_letters (m := m) (E := fun n => Fin n → ℝ) N (fun j l x y =>
    (slots j).Positive x → (slots l).Positive y →
    F.gain c (X.run (slots j) x 0) (X.opposite.run (slots l) y 0) ≤ 0)
    (fun _ _ => ho.compare_slots hX hf hc)
  filter_upwards [hh] with r hr w v hw hv hp hq hs ht
  obtain ⟨j,x,he⟩ := slots_rep w
  obtain ⟨l,y,he'⟩ := slots_rep v
  rw [← he] at hp hs ⊢
  rw [← he'] at hq ht ⊢
  rw [Word.time_pull] at hs ht
  rw [Word.positive_pull] at hp hq
  rw [System.run_pull,System.run_pull]
  exact hr _ hw _ hv j l x y ((slots_norm hp).trans hs) ((slots_norm hq).trans ht) hp hq

end Frame.Oriented
end STLC3
