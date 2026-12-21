/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Selection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

open Polynomial
variable {A E H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {s : Set A} {ι : Type*} [Finite ι] {g : ι → Data A E → ℝ[X]}
    {σ : ι → SignType} {b : Data A E} {δ : ℝ}
    {U : Set (Data A H)} {P : Data A H → Prop} {R : E × ℝ → H}

def rebuild (R : E × ℝ → H) (z : Data A E) (y : ℝ) : Data A H :=
  ((z.1.1,R (z.1.2,y)),z.2)

def Chart (g : ι → Data A E → ℝ[X]) (σ : ι → SignType) (b : Data A E)
    (R : E × ℝ → H) (U : Set (Data A H)) (P : Data A H → Prop) (δ : ℝ) :=
  ∀ z ∈ ball b δ, ∀ y ∈ Icc (-δ) δ, rebuild R z y ∈ U ∧
    (0 < z.2 → (∀ i, SignType.sign ((g i (z-b)).eval y) = σ i) → P (rebuild R z y))

def Locus (b : Data A E) (δ : ℝ) (p : Data A E → ℝ[X]) (g : ι → Data A E → ℝ[X]) :=
  {z | z ∈ ball b δ ∧ FamilyAt p (z-b) ∧ ∀ i, FamilyAt (g i) (z-b)}

lemma locus_nhds {p : Data A E → ℝ[X]} (hp : Sturm.Family p) (hg : ∀ i, Sturm.Family (g i))
    (b : Data A E) (hd : 0 < δ) :
    Locus b δ p g ∈ 𝓝 b := by
  have ht : Tendsto (fun z => z-b) (𝓝 b) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z => z-b) b by fun_prop).tendsto
  exact inter_mem (ball_mem_nhds _ hd) (ht.eventually
    ((family_iff.mpr hp).near.and (eventually_all.mpr (fun i => (family_iff.mpr (hg i)).near))))

variable [CompleteSpace A] [SecondCountableTopology A]

theorem lift {p : Data A E → ℝ[X]} (hc : Chart g σ b R U P δ)
    (hr : ∀ z, AnalyticAt ℝ R z)
    (h : Selection s (fun z => Sample (p (z-b)) (fun i => g i (z-b)) σ (-δ) δ)
      (Locus b δ p g)) : Selection s P U := by
  obtain ⟨T,n,γ,hT,hL,hn,hγ⟩ := h
  let D := fun z : A × ℝ => ((z.1,γ z),z.2^n)
  have ha (x : A) (hx : x ∈ T) : AnalyticAt ℝ D (x,0) :=
    ((analytic_fst _).prod (hγ x hx).1).prod ((analytic_snd _).fun_pow _)
  have hd (x : A) : D (x,0) = ((x,γ (x,0)),0) := by simp [D,hn.ne']
  let B := fun z => D z - b
  have hb (x : A) (hx : x ∈ T) : AnalyticAt ℝ B (x,0) :=
    (ha x hx).fun_sub analyticAt_const
  obtain ⟨S,m,w,hS,hS',hm,hw⟩ := sample_selection (p := fun z => p (B z))
    (g := fun i z => g i (B z)) (σ := σ) (a := -δ) (b := δ) hL
    (fun x hx => ⟨(hγ x hx).2.1.2.1.comp (hb x hx) (by simp [B,hd]),
      fun i => ((hγ x hx).2.1.2.2 i).comp (hb x hx) (by simp [B,hd]),(hγ x hx).2.2⟩)
  let F := fun z : A × ℝ => (z.1,z.2^m)
  have hf (x : A) : AnalyticAt ℝ F (x,0) :=
    (analytic_fst _).prod ((analytic_snd _).fun_pow _)
  have hf₀ (x : A) : F (x,0) = (x,0) := by simp [F,hm.ne']
  refine ⟨S,m*n,fun z => R (γ (F z),w z),hS.trans hT,hS',Nat.mul_pos hm hn,?_⟩
  intro x hx
  have hw' := hw x hx
  have ht : Tendsto (fun t => (x,t)) (𝓝[>] (0:ℝ)) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hy : w (x,0) ∈ Icc (-δ) δ := isClosed_Icc.mem_of_tendsto
    (hw'.1.continuousAt.tendsto.comp ht) (hw'.2.mono fun _ h => Ioo_subset_Icc_self h.1)
  have hv := (hγ x (hS hx)).2.1.1
  refine ⟨(hr _).comp (((hγ x (hS hx)).1.comp_of_eq (hf x) (hf₀ x)).prod hw'.1),?_,?_⟩
  · simp only [hf₀]
    exact (hc _ hv _ hy).1
  have hh : Tendsto (fun t => D (x,t^m)) (𝓝[>] (0:ℝ)) (𝓝 ((x,γ (x,0)),0)) := by
    rw [← hd]
    exact (ha x (hS hx)).continuousAt.tendsto.comp (ht.comp (pow_near hm))
  filter_upwards [hh.eventually (isOpen_ball.mem_nhds hv),hw'.2,self_mem_nhdsWithin]
    with t hd' hw'' ht'
  rw [pow_mul]
  exact (hc _ hd' _ (Ioo_subset_Icc_self hw''.1)).2
    (pow_pos (pow_pos (show 0 < t from ht') m) n) hw''.2


theorem Selects.project (h : Selects A E) {x : A → E} {u : Ultrafilter (Data A E)}
    (hs : (u : Filter _) ≤ fibres s x) (hb : (u : Filter _) ≤ 𝓝 b)
    (hd : 0 < δ) (hg : ∀ i, Sturm.Family (g i)) (hc : Chart g σ b R U P δ)
    (hr : ∀ z, AnalyticAt ℝ R z)
    (he : ∀ᶠ z in u, ∃ y ∈ Ioo (-δ) δ, ∀ i, SignType.sign ((g i (z-b)).eval y) = σ i) :
    Selection s P U := by
  have hv : ∀ᶠ w in u.map (fun z => z-b), ∃ y ∈ Ioo (-δ) δ,
      ∀ i, SignType.sign ((g i w).eval y) = σ i := by
    rw [Ultrafilter.coe_map,eventually_map]
    exact he
  obtain ⟨p,hp,he'⟩ := Sturm.project (by linarith : -δ < δ) hg hv
  apply lift (p := p) hc hr
  refine h.of_tests hs hb (locus_nhds hp hg b hd) ?_
  simpa only [add_sub_cancel_right,Sample] using he'

end Param
end STLC3
