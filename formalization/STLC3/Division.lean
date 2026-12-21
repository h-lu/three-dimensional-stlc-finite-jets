/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Orbit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Division

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Analytic division by one scalar coordinate, retaining all parameters. -/
theorem last {f : E × ℝ → H} (hf : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ y in 𝓝 (0 : E), f (y,0) = 0) :
    ∃ g : E × ℝ → H, AnalyticAt ℝ g 0 ∧ g 0 = deriv (fun x => f (0,x)) 0 ∧
      ∀ᶠ p in 𝓝 (0 : E × ℝ), f p = p.2 • g p := by
  obtain ⟨J,hJ,hJ₀,he⟩ := factor_state hf
  let A := fun p : E × ℝ => (p.1,p.2,(0:ℝ))
  have ha : AnalyticAt ℝ A 0 := (analytic_fst _).prod ((analytic_snd _).prod analyticAt_const)
  refine ⟨fun p => J (A p) 1, analytic_eval (hJ.comp (f := A) ha) analyticAt_const, ?_, ?_⟩
  · change J 0 1 = _
    rw [hJ₀]
    rfl
  · filter_upwards [ha.continuousAt.tendsto.eventually he,
      (continuousAt_fst (p := (0 : E × ℝ))).tendsto.eventually hz] with p hp hy
    change f p - f (p.1,0) = J (A p) (p.2-0) at hp
    rw [hy, sub_zero, sub_zero] at hp
    rw [hp, ← map_smul, smul_eq_mul, mul_one]

theorem first {f : ℝ × E → H} (hf : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ y in 𝓝 (0 : E), f (0,y) = 0) :
    ∃ g : ℝ × E → H, AnalyticAt ℝ g 0 ∧ g 0 = deriv (fun t => f (t,0)) 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℝ × E), f p = p.1 • g p := by
  have hs : AnalyticAt ℝ (Prod.swap : E × ℝ → ℝ × E) 0 :=
    (analytic_snd _).prod (analytic_fst _)
  obtain ⟨g,hg,he,h⟩ := last (f := f ∘ Prod.swap) (hf.comp (f := Prod.swap) hs) hz
  have hs' : AnalyticAt ℝ (Prod.swap : ℝ × E → E × ℝ) 0 :=
    (analytic_snd _).prod (analytic_fst _)
  exact ⟨g ∘ Prod.swap,hg.comp (f := Prod.swap) hs',he,hs'.continuousAt.tendsto.eventually h⟩

theorem homogeneous {f : ℝ → H} {A : ℝ → H →L[ℝ] H}
    (hf : AnalyticAt ℝ f 0) (ha : AnalyticAt ℝ A 0) (hz : f 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, deriv f t = A t (f t)) : ∀ᶠ t in 𝓝 0, f t = 0 := by
  by_contra hn
  obtain ⟨k,v,hv,h⟩ := Leading.exists_of_nonzero hf hn
  have hk := h.positive hv hz
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    have hh := (h.deriv.congr he).unique ((h.clm ha).mono (Nat.lt_succ_self k))
    exact hv ((smul_eq_zero.mp hh).resolve_left (by positivity))

abbrev Pair := ℝ × ℝ

def dt (f : Pair → H) (p : Pair) := fderiv ℝ f p (1,0)

lemma dt_analytic {f : Pair → H} (h : AnalyticAt ℝ f 0) : AnalyticAt ℝ (dt f) 0 :=
  analytic_eval h.fderiv analyticAt_const

omit [CompleteSpace H] in
lemma dt_spec {f : Pair → H} {p : Pair} (h : AnalyticAt ℝ f p) :
    HasDerivAt (fun s => f (s,p.2)) (dt f p) p.1 := by
  have hd : HasDerivAt (fun s => (s,p.2)) (1,0) p.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasDerivAt
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd

lemma cancel {f g : Pair → H} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ p in 𝓝 (0 : Pair), p.2 • f p = p.2 • g p) : f =ᶠ[𝓝 0] g := by
  let U := {p : Pair | 0 < p.2}
  have hcl : (0 : Pair) ∈ closure U := by
    have ht : Tendsto (fun x : ℝ => ((0:ℝ),x)) (𝓝[>] 0) (𝓝 (0 : Pair)) :=
      (show ContinuousAt (fun x : ℝ => ((0:ℝ),x)) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht self_mem_nhdsWithin
  apply analytic_identity hf hg (U := U) (isOpen_lt continuous_const continuous_snd) hcl
  filter_upwards [he] with p hp hu
  exact smul_right_injective H (show 0 < p.2 from hu).ne' hp

lemma dt_factor {f g : Pair → H} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ p in 𝓝 (0 : Pair), f p = p.2 • g p) :
    ∀ᶠ p in 𝓝 (0 : Pair), dt f p = p.2 • dt g p := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,he.eventually_nhds]
    with p hf' hg' he'
  apply (dt_spec hf').unique
  apply ((dt_spec hg').fun_const_smul p.2).congr_of_eventuallyEq
  have ht : Tendsto (fun t => (t,p.2)) (𝓝 p.1) (𝓝 p) :=
    (show ContinuousAt (fun t => (t,p.2)) p.1 by fun_prop).tendsto
  exact ht.eventually he'


/-- A forced analytic variational equation. The exact monomial factor
holds jointly, including the limiting value on both axes. -/
theorem forced {n : ℕ} {f b : Pair → H} {A : Pair → H →L[ℝ] H}
    (hf : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ b 0) (ha : AnalyticAt ℝ A 0)
    (hz : ∀ᶠ x in 𝓝 (0 : ℝ), f (0,x) = 0)
    (he : ∀ᶠ p in 𝓝 (0 : Pair), dt f p = p.2^n • b p + A p (f p)) :
    ∃ G : Pair → H, AnalyticAt ℝ G 0 ∧ G 0 = b 0 ∧
      ∀ᶠ p in 𝓝 (0 : Pair), f p = (p.1*p.2^n) • G p := by
  induction n generalizing f with
  | zero =>
    obtain ⟨G,hG,hG₀,hg⟩ := first hf hz
    refine ⟨G,hG,?_,by simpa only [pow_zero,mul_one] using hg⟩
    have hd := (dt_spec hf).deriv
    have hz₀ : f 0 = 0 := hz.self_of_nhds
    rw [hG₀]
    exact hd.trans (by simpa only [pow_zero, one_smul, hz₀, map_zero, add_zero] using he.self_of_nhds)
  | succ n ih =>
    let L := fun t : ℝ => (t,(0:ℝ))
    have hL : AnalyticAt ℝ L 0 := analyticAt_id.prod analyticAt_const
    have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), f (t,0) = 0 := by
      apply homogeneous (hf.comp (f := L) hL) (ha.comp (f := L) hL) hz.self_of_nhds
      filter_upwards [hL.continuousAt.tendsto.eventually he,
        hL.continuousAt.tendsto.eventually hf.eventually_analyticAt] with t he' hf'
      exact (dt_spec hf').deriv.trans (by simpa [L] using he')
    obtain ⟨g,hg,_,hfg⟩ := last hf h₁
    have hz' : ∀ᶠ x in 𝓝 (0 : ℝ), g (0,x) = 0 := by
      let R := fun x : ℝ => ((0:ℝ),x)
      have hR : AnalyticAt ℝ R 0 := analyticAt_const.prod analyticAt_id
      apply analytic_identity (hg.comp (f := R) hR) analyticAt_const
        (U := Ioi (0:ℝ)) isOpen_Ioi (by rw [closure_Ioi]; exact le_rfl)
      filter_upwards [hR.continuousAt.tendsto.eventually hfg,hz] with x he' hx hx'
      change f (0,x) = x • g (0,x) at he'
      exact (smul_eq_zero.mp (he'.symm.trans hx)).resolve_left (show 0 < x from hx').ne'
    have he' : ∀ᶠ p in 𝓝 (0 : Pair), dt g p = p.2^n • b p + A p (g p) := by
      apply cancel (dt_analytic hg) ((((analytic_snd _).fun_pow n).fun_smul hb).fun_add
        (analytic_eval ha hg))
      filter_upwards [dt_factor hf hg hfg,he,hfg] with p hd hp hp'
      rw [← hd,hp,hp',pow_succ',mul_smul,smul_add,map_smul]
    obtain ⟨G,hG,hG₀,hg'⟩ := ih hg hz' he'
    refine ⟨G,hG,hG₀,?_⟩
    filter_upwards [hfg,hg'] with p hp hp'
    rw [hp,hp',smul_smul,pow_succ',mul_left_comm]

end Division
end STLC3
