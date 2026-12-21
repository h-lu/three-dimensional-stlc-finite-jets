/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootLimit

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Sturm
open Polynomial Companion

variable {α : Type*} {l : Ultrafilter α} {x y s z : α → ℝ}
    {m k d : ℕ} {u : ℝ → ℝ} {a : ℝ}

/-- On a set in the witness ultrafilter, the same pairs (x,y) belong
to an analytic parametrization (t^n,η(t)) with t positive. -/
def Branch (l : Ultrafilter α) (x y : α → ℝ) :=
  ∃ (n : ℕ) (t : α → ℝ) (η : ℝ → ℝ), 0 < n ∧ Tendsto t l (𝓝[>] 0) ∧
    AnalyticAt ℝ η 0 ∧ η 0 = 0 ∧ ∀ᶠ i in l, x i = t i ^ n ∧ y i = η (t i)

theorem Branch.lift (h : Branch l s z) (hm : 0 < m) (hk : 0 < k)
    (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0)
    (he : ∀ᶠ i in l, x i = s i ^ m ∧ y i = s i ^ k * (z i + a) + u (x i)) :
    Branch l x y := by
  obtain ⟨n,t,η,hn,ht,hη,hη₀,ht'⟩ := h
  have hnm := Nat.mul_pos hn hm
  refine ⟨n*m,t,fun r => (r^n)^k * (η r + a) + u (r^(n*m)),hnm,ht,?_,?_,?_⟩
  · have hu' : AnalyticAt ℝ u ((0:ℝ)^(n*m)) := by rwa [zero_pow hnm.ne']
    exact (((analyticAt_id.fun_pow _).fun_pow _).fun_mul
      (hη.fun_add analyticAt_const)).fun_add (hu'.comp (x := 0) (f := fun r : ℝ => r^(n*m))
        (analyticAt_id.fun_pow _))
  · simp [zero_pow hn.ne',zero_pow hk.ne',zero_pow hnm.ne',hu₀]
  · filter_upwards [he,ht'] with i hi hi'
    rw [hi.2,hi.1,hi'.1,hi'.2,pow_mul]
    exact ⟨rfl,rfl⟩

/-- The reduced equation for the rescaled gap from the center. -/
theorem rescaled_root {c q : ℝ → Coeff d}
    (hs : Tendsto s l (𝓝[>] (0:ℝ))) (ht : ∀ᶠ i in l, x i = s i ^ m)
    (hc : ∀ᶠ i in l, poly (c (x i)) (y i - u (x i)) = 0)
    (he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ v, poly (c (r^m)) (r^k*v) = (r^k)^d * poly (q r) v) :
    ∃ r : α → ℝ, (∀ᶠ i in l, poly (q (s i)) (r i) = 0) ∧
      ∀ᶠ i in l, y i = (s i)^k * r i + u (x i) := by
  let r := fun i => (y i - u (x i))/(s i)^k
  obtain ⟨hs₀,hs'⟩ := tendsto_nhdsWithin_iff.mp hs
  have hmul : ∀ᶠ i in l, s i ^ k * r i = y i - u (x i) :=
    hs'.mono (fun i hi => mul_div_cancel₀ _ (pow_ne_zero _ (show 0 < s i from hi).ne'))
  refine ⟨r,?_,hmul.mono (fun i hi => by rw [hi,sub_add_cancel])⟩
  filter_upwards [hs',hs₀.eventually he,ht,hc,hmul] with i hpos he' ht' hc' hmul'
  have hh := he' (r i)
  rw [← ht',hmul',hc'] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left
    (pow_ne_zero _ (pow_ne_zero _ (show 0 < s i from hpos).ne'))

def LowerBranches (l : Ultrafilter α) (d : ℕ) :=
  ∀ (b : ℕ), b < d → ∀ {f : ℝ × ℝ → ℝ} {v : ℝ}, AnalyticAt ℝ f 0 →
    v ≠ 0 → Leading b (fun r => f (0,r)) v → ∀ {x y : α → ℝ},
    Tendsto x l (𝓝[>] 0) → Tendsto y l (𝓝 0) →
    (∀ᶠ i in l, f (x i,y i) = 0) → Branch l x y

theorem Branch.of_rescale {c : ℝ → Coeff (d+1)} (ih : LowerBranches l (d+1))
    (hx : Tendsto x l (𝓝[>] (0:ℝ))) (hu : AnalyticAt ℝ u 0) (hu₀ : u 0 = 0)
    (hc : ∀ i, AnalyticAt ℝ (fun x => c x i) 0) (hc₀ : c 0 = 0)
    (hl : ∀ x, c x (Fin.last d) = 0) (hn : ¬∀ᶠ x in 𝓝 (0:ℝ), c x = 0)
    (hr : ∀ᶠ i in l, poly (c (x i)) (y i - u (x i)) = 0) : Branch l x y := by
  obtain ⟨k,q,hk,hq,hq₀,hz,he⟩ := scale_poly hc hn hc₀
  have hm := Nat.factorial_pos (d+1)
  obtain ⟨s,hs,ht⟩ := ramify hm hx
  obtain ⟨r,hr',he'⟩ := rescaled_root hs ht hr he
  obtain ⟨a,ha⟩ := root_limit hq (hs.mono_right nhdsWithin_le_nhds) hr'
  let p := fun t => monicPoly (q t)
  have hp : Family p := Family.monic hq
  have hd := multiplicity_drop hq₀ (hz (Fin.last d) hl) a
  obtain ⟨v,hv,hb⟩ := root_order (monic_monic (q 0)).ne_zero a
  let z := fun i => r i - a
  have hzt : Tendsto z l (𝓝 0) := by simpa [z] using ha.sub_const a
  have hze : ∀ᶠ i in l, (p (s i)).eval (z i + a) = 0 := by
    filter_upwards [hr'] with i hi
    rwa [show z i + a = r i from sub_add_cancel _ _,monic_eval]
  have h := ih _ hd (hp.shifted a) hv hb hs hzt hze
  exact h.lift (a := a) hm hk hu hu₀ ((ht.and he').mono
    (fun i hi => ⟨hi.1,by rw [show z i + a = r i from sub_add_cancel _ _,hi.2]⟩))


/-- One real analytic branch carrying the given positive-time root witnesses.
No choice of a simple root, complexification or separability is required. -/
theorem puiseux {f : ℝ × ℝ → ℝ} {v : ℝ} (hf : AnalyticAt ℝ f 0)
    (hv : v ≠ 0) (hb : Leading d (fun r => f (0,r)) v)
    (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 0))
    (hr : ∀ᶠ i in l, f (x i,y i) = 0) : Branch l x y := by
  suffices ∀ n, LowerBranches l n from this (d+1) d d.lt_succ_self hf hv hb hx hy hr
  clear hf hv hb hx hy hr
  intro n
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro e h f v hf hv hb x y hx hy hr
    obtain ⟨c,U,hc,hc₀,hU,hU₀,he⟩ := prepare hf hv hb
    have hx₀ := hx.mono_right nhdsWithin_le_nhds
    have ht : Tendsto (fun i => (x i,y i)) l (𝓝 (0:ℝ × ℝ)) := hx₀.prodMk_nhds hy
    have hp : ∀ᶠ i in l, poly (c (x i)) (y i) = 0 := by
      filter_upwards [ht.eventually he,ht.eventually (hU.continuousAt.eventually_ne
        (hU₀.trans_ne hv)),hr] with i he hn hr
      exact (mul_eq_zero.mp (he.symm.trans hr)).resolve_left hn
    cases e with
    | zero =>
      obtain ⟨i,hi⟩ := hp.exists
      simp [poly,ev_apply] at hi
    | succ d =>
      obtain ⟨u,q,hu,hu₀,hq,hq₀,hl,he⟩ := depress hc hc₀
      have hr' : ∀ᶠ i in l, poly (q (x i)) (y i - u (x i)) = 0 := by
        filter_upwards [hp] with i hi
        rwa [he,sub_add_cancel]
      by_cases hn : ∀ᶠ t in 𝓝 (0:ℝ), q t = 0
      · refine ⟨1,x,u,one_pos,hx,hu,hu₀,?_⟩
        filter_upwards [hx₀.eventually hn,hr'] with i hz hi
        rw [hz,poly,map_zero,add_zero] at hi
        exact ⟨(pow_one _).symm,sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi)⟩
      have ih' : LowerBranches l (d+1) := fun b hb => ih b (lt_of_lt_of_le hb
        (Nat.le_of_lt_succ h))
      exact Branch.of_rescale ih' hx hu hu₀ hq hq₀ hl hn hr'

theorem Family.branch {p : ℝ → ℝ[X]} (hp : Family p)
    (hx : Tendsto x l (𝓝[>] 0)) (hy : Tendsto y l (𝓝 0))
    (hn : ∀ᶠ i in l, p (x i) ≠ 0) (hr : ∀ᶠ i in l, (p (x i)).eval (y i) = 0) :
    Branch l x y := by
  have hn' := (hx.mono_right nhdsWithin_le_nhds).frequently (p := fun t => p t ≠ 0) hn.frequently
  obtain ⟨q,hq,hq₀,he⟩ := hp.normalize hn'
  obtain ⟨v,hv,hb⟩ := root_order hq₀ 0
  refine puiseux (hq.shifted 0) hv hb hx hy ?_
  filter_upwards [hx.eventually he,hr] with i hi hi'
  rw [add_zero]
  exact (hi _).mp hi'

end Sturm
end STLC3
