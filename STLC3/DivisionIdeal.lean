/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AnalyticGerm
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AnalyticGerm

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]

def coefficients (p : S →+* R) (u : ι → R) (I : Ideal R) : Submodule S (ι → S) where
  carrier := {a | (∑ i, u i * p (a i)) ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (∑ i, u i * p ((a+b) i)) ∈ I
    simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib]
    exact I.add_mem ha hb
  smul_mem' := by
    intro b a ha
    change (∑ i, u i * p ((b • a) i)) ∈ I
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_left_comm (u _) (p b),← Finset.mul_sum]
    exact I.mul_mem_left _ ha

/-- The coefficient vectors of those remainders that lie in the ideal
form a module over the lower-dimensional base ring. -/
theorem fg_of_division [IsNoetherianRing S] (p : S →+* R) (u : ι → R)
    {I : Ideal R} {g : R} (hg : g ∈ I)
    (h : ∀ f : R, ∃ (Q : R) (a : ι → S), f = Q*g + ∑ i, u i * p (a i)) : I.FG := by
  classical
  let W := fun a : ι → S => ∑ i, u i * p (a i)
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian (coefficients p u I)
  let t := insert g (s.image W)
  let J : Ideal R := Ideal.span (t:Set R)
  have hg' : g ∈ J := Ideal.subset_span (Finset.mem_insert_self _ _)
  have hl : coefficients p u I ≤ coefficients p u J := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro a ha
    show W a ∈ J
    exact Ideal.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem W ha))
  refine ⟨t,le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hh
    · exact hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
    have h₁ : a ∈ coefficients p u I := by
      rw [← hs]
      exact Submodule.subset_span ha
    exact h₁
  intro f hf
  obtain ⟨Q,a,he⟩ := h f
  have ha : a ∈ coefficients p u I := by
    show W a ∈ I
    rw [show W a = f - Q*g by exact (eq_sub_iff_add_eq'.mpr he.symm)]
    exact I.sub_mem hf (I.mul_mem_left _ hg)
  rw [he]
  exact J.add_mem (J.mul_mem_left _ hg') (hl ha)


variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma division_relation {d : ℕ} {g Q f : E → ℝ} {c : H → Companion.Coeff d}
    {v : E → H} {w : E → ℝ} (hg : AnalyticAt ℝ g 0) (hQ : AnalyticAt ℝ Q 0)
    (hf : AnalyticAt ℝ f 0) (hc : AnalyticAt ℝ c 0)
    (hv : AnalyticAt ℝ v 0) (hv₀ : v 0 = 0) (hw : AnalyticAt ℝ w 0)
    (h : ∀ᶠ z in 𝓝 0, f z = Q z * g z + Companion.ev (w z) (c (v z))) :
    ∃ a : Fin d → A H, mk hf = mk hQ * mk hg + ∑ i : Fin d,
      mk (hw.fun_pow i.val) * pull hv hv₀ (a i) := by
  have ha (i : Fin d) : AnalyticAt ℝ (fun x => c x i) 0 :=
    ((ContinuousLinearMap.proj i : Companion.Coeff d →L[ℝ] ℝ).analyticAt _).comp hc
  let F := fun (i : Fin d) (x : E) => w x ^ i.val * c (v x) i
  have hF (i : Fin d) : AnalyticAt ℝ (F i) 0 :=
    (hw.fun_pow _).fun_mul ((ha i).comp_of_eq hv hv₀)
  let hs := Finset.analyticAt_fun_sum Finset.univ (fun i _ => hF i)
  have he : mk hf = mk ((hQ.fun_mul hg).fun_add hs) := by
    apply mk_eq.mpr
    filter_upwards [h] with z hz
    rw [hz,Companion.ev_apply]
  change mk hf = mk hQ * mk hg + mk hs at he
  unfold hs at he
  rw [mk_sum hF] at he
  exact ⟨fun i => mk (ha i),he⟩

theorem fg_axis [CompleteSpace H] [IsNoetherianRing (A H)]
    (U : H × ℝ → E) (V : E → H × ℝ) (hu : AnalyticAt ℝ U 0) (hv : AnalyticAt ℝ V 0)
    (hu₀ : U 0 = 0) (hv₀ : V 0 = 0) (hinv : ∀ x, U (V x) = x)
    {I : Ideal (A E)} {g : E → ℝ} (hg : AnalyticAt ℝ g 0) (hm : mk hg ∈ I)
    (hr : ¬∀ᶠ t in 𝓝 (0:ℝ), g (U (0,t)) = 0) : I.FG := by
  obtain ⟨d,hd⟩ := Companion.divide (hg.comp_of_eq hu hu₀) hr
  have hp : AnalyticAt ℝ (fun x => (V x).1) 0 := (analytic_fst _).comp hv
  have hw : AnalyticAt ℝ (fun x => (V x).2) 0 := (analytic_snd _).comp hv
  have hp₀ : (V 0).1 = 0 := by simp [hv₀]
  apply fg_of_division (pull hp hp₀) (fun i : Fin d => mk (hw.fun_pow i.val)) hm
  intro a
  obtain ⟨Q,c,hQ,hc,he⟩ := hd _ ((analytic a).comp_of_eq hu hu₀)
  have ht := hv.continuousAt.tendsto
  rw [hv₀] at ht
  refine ⟨mk (hQ.comp_of_eq hv hv₀),?_⟩
  rw [← mk_rep a]
  refine division_relation hg _ (analytic a) hc hp hp₀ hw ?_
  filter_upwards [ht.eventually he] with x hx
  simpa only [Function.comp_apply,hinv] using hx

end AnalyticGerm
end STLC3
