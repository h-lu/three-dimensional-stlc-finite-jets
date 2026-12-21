/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SpreadProfile
public import STLC3.SubH

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Times
open Param Module

variable {m n : ℕ} {X : System m} {F : Frame} {i : Fin n → Label m}
    {a : Label m} {p : Times n} {Q : Set State} {ι : Type*} [Fintype ι]

def extendByZero (j : ι ↪ Fin n) : EuclideanSpace ℝ ι →L[ℝ] Times n :=
  ContinuousLinearMap.pi (fun k => ∑ r, if k = j r then EuclideanSpace.proj r else 0)

lemma analytic_adjust (j : ι ↪ Fin n) (p : Times n) (r : ℝ) (y : EuclideanSpace ℝ ι) :
    AnalyticAt ℝ (adjust j p r) y := by
  have he : adjust j p r = fun w => p + r • extendByZero j w := by
    funext w k
    simp only [adjust,Pi.add_apply,Pi.smul_apply,smul_eq_mul,extendByZero,
      ContinuousLinearMap.pi_apply,sum_apply]
    congr 2
    apply Finset.sum_congr rfl
    intro u _
    split <;> rfl
  rw [he]
  exact analyticAt_const.fun_add (analyticAt_const.fun_smul ((extendByZero j).analyticAt _))

/-- An independent multiplier for every selected active slot. -/
theorem Profile.lower [Nonempty ι] (h : Profile F i X a Q p)
    (j : ι ↪ Fin n) (hj : ∀ k, h.ActiveAt (j k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      ∃ G : Submodule ℝ (EuclideanSpace ℝ ι), Fintype.card ι ≤ finrank ℝ G + 7 ∧
        ∀ v, Active (h.duration (p,s)) v →
          F.horizontalDeriv (endpoint i X (h.start (p,s))) (h.duration (p,s)) v = 0 →
          c * s^h.exponent / longest j (h.duration (p,s)) *
            ‖G.starProjection (select j v)‖^2 ≤
            F.H (h.normal (p,s)) (endpoint i X (h.start (p,s))) (h.duration (p,s)) v v := by
  let R := fun z : ℝ × EuclideanSpace ℝ ι => (adjust j p 1 z.2,z.1)
  have hp := analytic_adjust j p 1 0
  have ha : AnalyticAt ℝ R 0 := (hp.comp (f := Prod.snd)
    (x := (0 : ℝ × EuclideanSpace ℝ ι)) (analytic_snd _)).prod (analytic_fst _)
  have h₀ : R 0 = (p,0) := by simp [R]
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s^h.exponent ∧ (0:ℝ) < 1 ∧
      ∀ᶠ y in 𝓝 (0:EuclideanSpace ℝ ι), Critical F i X (s^h.exponent) (adjust j p 1 y)
        (h.start (R (s,y))) (h.normal (R (s,y))) (h.duration (R (s,y))) := by
    filter_upwards [(vertical p).eventually h.germ.holds.eventually_nhds,
      self_mem_nhdsWithin] with s hs ht
    have ht' : 0 < s := ht
    refine ⟨pow_pos ht' _,one_pos,?_⟩
    have hR : Tendsto (fun y => R (s,y)) (𝓝 0) (𝓝 (p,s)) := by
      have ht := hp.continuousAt.tendsto
      rw [adjust_zero] at ht
      exact ht.prodMk_nhds tendsto_const_nhds
    filter_upwards [hR.eventually hs] with y hy
    exact (hy ht').2.critical
  have hd (k : ι) : ∃ u, PowerUnit (u+1)
      (fun s y => h.duration (R (s,y)) (j k)) :=
    PositiveOrder.pull (hj k) (r := fun z => adjust j p 1 z.2)
      (hp.comp (f := Prod.snd) (x := (0 : ℝ × EuclideanSpace ℝ ι)) (analytic_snd _))
      (by simp)
  have hL := subh (j := j) (l := fun s => s^h.exponent) (r := fun _ => 1)
    (ρ := fun _ => p) (t := fun s y => h.duration (R (s,y)))
    (q := fun s y => h.start (R (s,y))) (g := fun s y => h.normal (R (s,y))) he
    (h.germ.source.comp_of_eq ha h₀) (h.germ.normal.comp_of_eq ha h₀)
    (h.germ.duration.comp_of_eq ha h₀) hd
  simpa only [R,adjust_zero,mul_one] using hL

end Times
end STLC3
