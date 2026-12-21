/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FormCalculus

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l}
    {E H G V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {z : α → V} {w : α → W} {u : α → E} {v : α → H}

variable {I : Type*}

/-- A directed family of small coordinates over one base filter. -/
structure Atlas (K : Base l) (I : Type*) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] where
  start : I
  chart : I → α → V
  small : ∀ i, Tendsto (chart i) l (𝓝 0)
  refine : ∀ i j, ∃ k, Form K (chart k) (chart i) ∧ Form K (chart k) (chart j)

namespace Atlas

def Expr (A : Atlas K I V) (u : α → E) := ∃ i, Form K (A.chart i) u

variable {A : Atlas K I V} {u' : α → E} {f g : α → ℝ}

lemma coord (A : Atlas K I V) (i : I) : A.Expr (A.chart i) := ⟨i,Form.coord K (A.small i)⟩

lemma const (A : Atlas K I V) (a : E) : A.Expr (fun _ => a) :=
  ⟨_,Form.const K (A.small A.start) _⟩

lemma param [FiniteDimensional ℝ E] (A : Atlas K I V) (hu : K.Tuple u) {a : E}
    (ht : Tendsto u l (𝓝 a)) : A.Expr u := ⟨_,Form.param (A.small A.start) hu ht⟩

lemma scalar (A : Atlas K I V) (hf : K.known f) {a : ℝ} (ht : Tendsto f l (𝓝 a)) :
    A.Expr f := A.param (K.tuple_scalar hf) ht

namespace Expr

lemma congr (h : A.Expr u) (he : u =ᶠ[l] u') : A.Expr u' := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.congr he⟩

lemma limit (h : A.Expr u) : ∃ a : E, Tendsto u l (𝓝 a) := by
  obtain ⟨_,hi⟩ := h
  exact hi.limit

lemma prod (h : A.Expr u) (h' : A.Expr v) : A.Expr (fun x => (u x,v x)) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  obtain ⟨k,h₁,h₂⟩ := A.refine i j
  exact ⟨k,(hi.subst h₁).prod (hj.subst h₂)⟩

lemma bind {a : E} {g : E → H} (h : A.Expr u)
    (hu : Tendsto u l (𝓝 a)) (hg : AnalyticAt ℝ g a) : A.Expr (fun x => g (u x)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.bind hu hg⟩

lemma linear (h : A.Expr u) (L : E →L[ℝ] H) : A.Expr (fun x => L (u x)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.linear _⟩

lemma add (h : A.Expr u) (h' : A.Expr u') : A.Expr (fun x => u x + u' x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  obtain ⟨k,h₁,h₂⟩ := A.refine i j
  exact ⟨k,(hi.subst h₁).add (hj.subst h₂)⟩

lemma sub (h : A.Expr u) (h' : A.Expr u') : A.Expr (fun x => u x - u' x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  obtain ⟨k,h₁,h₂⟩ := A.refine i j
  exact ⟨k,(hi.subst h₁).sub (hj.subst h₂)⟩

lemma mul (h : A.Expr f) (h' : A.Expr g) : A.Expr (fun x => f x * g x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  obtain ⟨k,h₁,h₂⟩ := A.refine i j
  exact ⟨k,(hi.subst h₁).mul (hj.subst h₂)⟩

lemma pow (h : A.Expr f) (n : ℕ) : A.Expr (fun x => f x ^ n) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.pow n⟩

lemma inv {a : ℝ} (h : A.Expr f) (ht : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    A.Expr (fun x => (f x)⁻¹) := h.bind ht (analyticAt_id.fun_inv ha)

lemma rpow {a : ℝ} (h : A.Expr f) (ht : Tendsto f l (𝓝 a)) (ha : 0 < a) (b : ℝ) :
    A.Expr (fun x => (f x) ^ b) := h.bind ht (real_power_analytic ha b)

lemma sum {ι : Type} {f : ι → α → E} (s : Finset ι) (h : ∀ i, A.Expr (f i)) :
    A.Expr (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using A.const (0:E)
  | @insert i s hi ih => simpa [hi] using (h i).add ih

lemma pi {ι : Type} [Fintype ι] {p : α → ι → ℝ} (h : ∀ i, A.Expr (fun x => p x i)) :
    A.Expr p := by
  classical
  let s := fun i => ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i
  apply (sum (f := fun i x => s i (p x i)) Finset.univ (fun i => (h i).linear (s i))).congr
  apply Eventually.of_forall
  intro x
  ext i
  dsimp only
  rw [Finset.sum_apply]
  exact Fintype.sum_pi_single _ _

end Expr
end Atlas
end Tame
end STLC3
