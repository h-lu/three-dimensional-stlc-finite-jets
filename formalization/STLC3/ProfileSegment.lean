/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MotionReplay
public import STLC3.MotionProfile
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
namespace Profile

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {v : ι → Input m} {X : System m} {p : E} {K : Set E}
    {f g : ι → E × ℝ → ℝ}

def stretch (f : ι → E × ℝ → ℝ) : ι → (E × ℝ) × ℝ → ℝ :=
  fun i z => f i (z.1.1,z.1.2*z.2)

omit [Fintype ι] in
lemma Regular.stretch (h : Regular f p) (t : UnitTime) :
    Regular (Profile.stretch f) (p,t.val) := by
  intro i s
  have h₁ : t.val * s.val ∈ UnitTime := Icc_subset_Icc_right t.property.2
    (System.time_mem t.property.1 s)
  have hv : AnalyticAt ℝ (fun z : (E × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) ((p,t.val),s.val) :=
    ((analytic_fst _).comp (analytic_fst _)).prod
      (((analytic_snd _).comp (analytic_fst _)).fun_mul (analytic_snd _))
  exact (h i ⟨_,h₁⟩).comp_of_eq hv rfl

omit [Fintype ι] in
lemma square_value (h : Regular f p) (i : ι) (t : UnitTime) :
    square f p i t = f i (p,t.val)^2 := by
  rw [square,ContinuousMap.pow_apply,(sample_analytic (h i)).2.self_of_nhds]

def free (f g : ι → E × ℝ → ℝ) (p : E) (b l : ℝ) : Coeff ι :=
  l • (square f p + b • square g p)

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma free_nonnegative {b l : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l) :
    Nonnegative (free f g p b l) :=
  fun i t => mul_nonneg hl (add_nonneg (nonnegative f p i t)
    (mul_nonneg hb (nonnegative g p i t)))

omit [Fintype ι] in
lemma free_cut (hf : Regular f p) (hg : Regular g p) (b l : ℝ) (t : UnitTime) :
    cut (free f g p b l) start t =
      free (stretch f) (stretch g) (p,t.val) b (l*t.val) := by
  ext i s
  simp only [cut,free,Pi.smul_apply,Pi.add_apply,ContinuousMap.smul_apply,ContinuousMap.comp_apply,
    ContinuousMap.add_apply, smul_eq_mul,square_value hf,square_value hg,
    square_value (hf.stretch t),square_value (hg.stretch t)]
  simp only [slice,start,stretch,ContinuousMap.coe_mk,sub_zero,zero_add]
  ring

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {u : G → E} {b l r : G → ℝ} {x : G → State} {z : G}

lemma free_analytic (hf : Regular f (u z)) (hg : Regular g (u z))
    (hu : AnalyticAt ℝ u z) (hb : AnalyticAt ℝ b z) (hl : AnalyticAt ℝ l z) :
    AnalyticAt ℝ (fun y => free f g (u y) (b y) (l y)) z :=
  hl.fun_smul ((hf.analytic.comp hu).fun_add (hb.fun_smul (hg.analytic.comp hu)))

def atPoint (hv : ∀ i, InCube (v i)) (X : System m) (f g : ι → E × ℝ → ℝ)
    (p : E) (b l : ℝ) (x : State) (r : ℝ) :=
  endpoint hv X (free (stretch f) (stretch g) (p,r) b (l*r),x)

lemma atPoint_analytic (hv : ∀ i, InCube (v i)) (X : System m)
    (hf : Regular f (u z)) (hg : Regular g (u z))
    (hu : AnalyticAt ℝ u z) (hb : AnalyticAt ℝ b z) (hl : AnalyticAt ℝ l z)
    (hx : AnalyticAt ℝ x z) (hr : AnalyticAt ℝ r z) (hm : r z ∈ UnitTime)
    (hl₀ : l z = 0) (hx₀ : x z = 0) :
    AnalyticAt ℝ (fun y => atPoint hv X f g (u y) (b y) (l y) (x y) (r y)) z := by
  have he := free_analytic (u := fun y => (u y,r y)) (z := z)
    (hf.stretch ⟨_,hm⟩) (hg.stretch ⟨_,hm⟩) (hu.prod hr) hb (hl.fun_mul hr)
  exact (endpoint_analytic hv X).comp_of_eq (he.prod hx)
    (by simp [free,hl₀,hx₀,Prod.zero_eq_mk])

theorem atPoint_eq (hv : ∀ i, InCube (v i)) (X : System m) :
    ∀ᶠ z in 𝓝 (0 : Coeff ι × State), ∀ (f g : ι → E × ℝ → ℝ) (p : E) (b l : ℝ),
      Regular f p → Regular g p → z.1 = free f g p b l → ∀ t : UnitTime,
      atPoint hv X f g p b l z.2 t.val = path hv X z t := by
  filter_upwards [prefix_endpoint hv X] with z h f g p b l hf hg hz t
  rw [← h,hz,free_cut hf hg]
  rfl

end Profile
end Motion
end STLC3
