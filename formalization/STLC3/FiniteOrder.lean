/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GermTail
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

variable {d : ℕ} {p : E} {c : Fin d → ℝ} {b : Fin d → E × ℝ → ℝ}

def jetValue (b : Fin d → E × ℝ → ℝ) (p : E) (c : Fin d → ℝ) (t : ℝ) :=
  ∑ i, c i * (t ^ i.val + t ^ d * b i (p,t))

lemma jet_lead (hb : ∀ i, AnalyticAt ℝ (b i) (p,0)) (hc : c ≠ 0) :
    ∃ j : Fin d, c j ≠ 0 ∧ Leading j.val (jetValue b p c) (c j) := by
  classical
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := s.min' hs
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have he {i : Fin d} (hi : c i ≠ 0) : j.val ≤ i.val :=
    Finset.min'_le s _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  let u := fun (i : Fin d) (t : ℝ) =>
    c i * (t^(i.val-j.val)+t^(d-j.val)*b i (p,t))
  have ha (i : Fin d) : AnalyticAt ℝ (u i) 0 :=
    analyticAt_const.fun_mul ((analyticAt_id.fun_pow _).fun_add
      ((analyticAt_id.fun_pow _).fun_mul ((hb i).comp (f := fun t => (p,t)) (x := (0:ℝ))
        (analyticAt_const.prod analyticAt_id))))
  refine ⟨j,hj,fun t => ∑ i, u i t,Finset.analyticAt_fun_sum _ (fun i _ => ha i),?_,?_⟩
  · have hd : 0 < d-j.val := Nat.sub_pos_of_lt j.isLt
    dsimp only
    rw [Finset.sum_eq_single j]
    · simp [u,hd.ne']
    · intro i _ hij
      by_cases hi : c i = 0
      · simp [u,hi]
      have hh := lt_of_le_of_ne (he hi) (Ne.symm (mt Fin.ext hij))
      simp [u,hd.ne',(Nat.sub_pos_of_lt hh).ne']
    simp
  apply Eventually.of_forall
  intro t
  rw [jetValue,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c i = 0
  · simp [u,hi]
  unfold u
  rw [mul_left_comm (t^j.val),mul_add (t^j.val),← pow_add,← mul_assoc (t^j.val),
    ← pow_add,Nat.add_sub_of_le (he hi),Nat.add_sub_of_le j.isLt.le]

lemma jet_regular (hb : ∀ i, AnalyticAt ℝ (b i) (p,0)) (hc : c ≠ 0) :
    ¬∀ᶠ t in 𝓝 (0:ℝ), jetValue b p c t = 0 := by
  obtain ⟨j,hj,h⟩ := jet_lead hb hc
  intro he
  exact hj (h.unique ((Leading.zero _).congr (EventuallyEq.symm he)))

theorem finite_order [FiniteDimensional ℝ E] {f : E × ℝ → ℝ}
    (hf : AnalyticAt ℝ f (p,0)) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ x in 𝓝 p,
      (∀ᶠ t in 𝓝 (0:ℝ), f (x,t) = 0) ∨
        ∃ k < d, ∃ v : ℝ, v ≠ 0 ∧ Leading k (fun t => f (x,t)) v := by
  obtain ⟨d,hd,a,b,_,hb,he⟩ := truncate hf
  have ht : Tendsto (fun x : E => (x,(0:ℝ))) (𝓝 p) (𝓝 (p,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨d,hd,?_⟩
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr he),
    ht.eventually (eventually_all.mpr fun i => (hb i).eventually_analyticAt)] with x hx ha
  have ht' : Tendsto (fun t : ℝ => (x,t)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h : (fun t => f (x,t)) =ᶠ[𝓝 (0:ℝ)] jetValue b x (fun i => a i x) := ht'.eventually hx
  by_cases h₀ : (fun i => a i x) = 0
  · rw [h₀] at h
    exact Or.inl (by simpa [jetValue,EventuallyEq] using h)
  obtain ⟨j,hj,hl⟩ := jet_lead ha h₀
  exact Or.inr ⟨_,j.isLt,_,hj,hl.congr h.symm⟩

end AnalyticGerm
end STLC3
