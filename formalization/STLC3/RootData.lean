/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RootCenter
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Param

abbrev Point (A : Type*) := (A × ℝ) × ℝ

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : Point A → ℝ} {a : A} {y : ℝ} {u : A → ℝ → ℝ} {s : Set A} {k : ℕ}

def rot (z : Point A) : Point A := ((z.1.1,z.2),z.1.2)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
@[simp] lemma rot_rot (z : Point A) : rot (rot z) = z := rfl

lemma analytic_rot (z : Point A) : AnalyticAt ℝ rot z := by
  have h := analytic_fst z
  exact (((analytic_fst _).comp h).prod (analytic_snd _)).prod ((analytic_snd _).comp h)

/-- Division with respect to t in f((p,t),y), retaining the y derivative. -/
theorem time_divide (hf : AnalyticAt ℝ f ((a,0),y))
    (hz : ∀ᶠ z in 𝓝 (a,y), f ((z.1,0),z.2) = 0) :
    ∃ g : Point A → ℝ, AnalyticAt ℝ g ((a,0),y) ∧
      ∀ᶠ z in 𝓝 ((a,(0:ℝ)),y), f z = z.1.2 * g z ∧ dy f z = z.1.2 * dy g z := by
  have hr : AnalyticAt ℝ (f ∘ rot) ((a,y),0) :=
    hf.comp_of_eq (analytic_rot _) rfl
  obtain ⟨v,hv,he⟩ := divide hr hz
  let g := v ∘ rot
  have hg : AnalyticAt ℝ g ((a,0),y) := hv.comp_of_eq (analytic_rot _) rfl
  have h : ∀ᶠ z in 𝓝 ((a,(0:ℝ)),y), f z = z.1.2 * g z :=
    (analytic_rot ((a,0),y)).continuousAt.tendsto.eventually he
  refine ⟨g,hg,?_⟩
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,h.eventually_nhds]
    with z hf' hg' h'
  refine ⟨h'.self_of_nhds,(dy_spec hf').unique ?_⟩
  have ht : Tendsto (fun t => (z.1,t)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ((dy_spec hg').const_mul z.1.2).congr_of_eventuallyEq (ht.eventually h')

/-- Data on a chosen analytic root. The derivative along it is a
nonzero germ, but may vanish at time zero. -/
structure RootData (k : ℕ) (f : Point A → ℝ) (u : A → ℝ → ℝ) (a : A) : Prop where
  branch : AnalyticAt ℝ (u a) 0
  analytic : AnalyticAt ℝ f ((a,0),u a 0)
  eq : ∀ᶠ t in 𝓝 (0:ℝ), f ((a,t),u a t) = 0
  order : ∃ v, v ≠ 0 ∧ Leading k (fun t => dy f ((a,t),u a t)) v

def Interpolates (s : Set A) (u : A → ℝ → ℝ) :=
  ∃ (T : Set A) (w : A × ℝ → ℝ), T ⊆ s ∧ Large T ∧
    ∀ p ∈ T, AnalyticAt ℝ w (p,0) ∧ ∀ᶠ t in 𝓝 (0:ℝ), w (p,t) = u p t

lemma Interpolates.mono {T : Set A} (h : Interpolates T u) (hs : T ⊆ s) :
    Interpolates s u := by
  obtain ⟨S,w,hS,hl,hw⟩ := h
  exact ⟨S,w,hS.trans hs,hl,hw⟩

namespace RootData

lemma along (h : RootData k f u a) :
    AnalyticAt ℝ (fun t => ((a,t),u a t)) 0 :=
  (analyticAt_const.prod analyticAt_id).prod h.branch

lemma regular (h : RootData 0 f u a) : dy f ((a,0),u a 0) ≠ 0 := by
  obtain ⟨v,hv,w,_,hw,he⟩ := h.order
  simpa [hw] using (he.self_of_nhds.trans (by simp [hw]) :
    dy f ((a,0),u a 0) = v).trans_ne hv

lemma singular (h : RootData (k+1) f u a) : dy f ((a,0),u a 0) = 0 := by
  obtain ⟨_,_,hv⟩ := h.order
  exact hv.at_zero (Nat.succ_pos k)

theorem decrease (h : RootData (k+1) f u a)
    (hg : AnalyticAt ℝ g ((a,0),u a 0))
    (he : ∀ᶠ z in 𝓝 ((a,(0:ℝ)),u a 0), f z = z.1.2 * g z ∧ dy f z = z.1.2 * dy g z) :
    RootData k g u a := by
  have he' := h.along.continuousAt.tendsto.eventually he
  refine ⟨h.branch,hg,?_,?_⟩
  · apply analytic_identity (hg.comp (f := fun t => ((a,t),u a t)) (x := 0) h.along)
      (analyticAt_const (v := (0:ℝ))) isOpen_Ioi (by rw [closure_Ioi]; exact le_rfl)
    filter_upwards [h.eq,he'] with t ht ht' hp
    exact (mul_eq_zero.mp (ht'.1.symm.trans ht)).resolve_left (show 0 < t from hp).ne'
  obtain ⟨v,hv,hl⟩ := h.order
  refine ⟨v,hv,Leading.of_scaled ((analytic_dy hg).comp
    (f := fun t => ((a,t),u a t)) (x := 0) h.along) ?_⟩
  apply hl.scaled.congr'
  filter_upwards [self_mem_nhdsWithin,he'.filter_mono nhdsWithin_le_nhds] with t ht he
  change 0 < t at ht
  simp only [smul_eq_mul,he.2,pow_succ]
  field_simp

end RootData
end Param
end STLC3
