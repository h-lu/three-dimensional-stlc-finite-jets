/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DeviceBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Motion
open Tame STLC3.System

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ} {v : ι → Input m} {X : System m} {p : E}
  {a b : Coeff ι} {x y : State} {l C A r : ℝ} {Z : Axis}

variable [FiniteDimensional ℝ E]

lemma cap_model {K : Set E} (hk : IsCompact K) {f : ((ℝ × State) × ℝ) × E → State}
    (hf : ∀ p ∈ K, AnalyticAt ℝ f (0,p)) :
    ∃ g : (ℝ × State) × E → State, Func g ∧
    ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ p ∈ K, f ((z,‖z.2‖),p) = g (z,p) := by
  obtain ⟨g,hg,he⟩ := near_compact (isCompact_singleton.prod hk)
    (f := f) (by rintro ⟨a,p⟩ ⟨(rfl : a = 0),hp⟩; exact hf p hp)
  have h := Func.fst (E := ℝ × State) (F := E)
  refine ⟨fun z => g ((z.1,‖z.1.2‖),z.2),hg.comp
    ((h.prod (Func.snd.comp h).norm).prod Func.snd),?_⟩
  have ht : Tendsto (fun z : ℝ × State => (z,‖z.2‖)) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.snd_zero,norm_zero,← Prod.zero_eq_mk] using
      (show Continuous (fun z : ℝ × State => (z,‖z.2‖)) by fun_prop).tendsto 0
  exact ht.eventually (tube (P := fun z => f z = g z) hk
    (fun p hp => he (0,p) ⟨rfl,hp⟩))

namespace Device
variable {D : Device E ι} {M : System.Move} {hv : ∀ i, InCube (v i)}

lemma model (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) :
    ∃ g : (ℝ × State) × E → State, Func g ∧
      ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ p ∈ D.box, D.run hv X p z.1 z.2 = g (z,p) := by
  apply cap_model D.compact (f := fun z =>
    endpoint hv X (z.1.1.1 • (D.fixed z.2 + z.1.2 • D.scaled z.2),z.1.1.2))
  intro p hp
  let a : ((ℝ × State) × ℝ) × E := (0,p)
  have h := (analytic_fst _).comp (analytic_fst a)
  have hh := ((analytic_fst _).comp h).fun_smul (((D.regular p hp).1.comp
    (analytic_snd a)).fun_add (((analytic_snd _).comp (analytic_fst a)).fun_smul
      ((D.regular p hp).2.comp (analytic_snd a))))
  exact (endpoint_analytic hv X).comp_of_eq (hh.prod ((analytic_snd _).comp h))
    (by simp [Prod.zero_eq_mk])

omit [FiniteDimensional ℝ E] in
lemma param_test (D : Device E ι) {g : (ℝ × State) × E → State} (hg : Func g) :
    Rel (fun z : (ℝ × State × State) × E => z.2 ∈ D.box ∧
      g ((z.1.1,z.1.2.1),z.2) = z.1.2.2) := by
  have h := Func.fst (E := ℝ × State × State) (F := E)
  exact (D.tame.comp Func.snd).and
    ((hg.comp (((Func.fst.comp h).prod (Func.fst.comp (Func.snd.comp h))).prod Func.snd)).eq
      (Func.snd.comp (Func.snd.comp h)))

theorem valid (D : Device E ι) (hv : ∀ i, InCube (v i)) (X : System m) (Z : Axis) :
    ∃ (M : System.Move) (r : ℝ), 0 < r ∧ M.Valid X Z ∧ (D.relation hv X).LocalEq M r := by
  obtain ⟨g,hg,he⟩ := D.model hv X
  obtain ⟨C,s,hs⟩ := D.cost hv X Z
  have hi := (continuousAt_snd (p := (0:ℝ × State))).tendsto.eventually (D.idle_run hv X)
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (he.and hi)
  let M : System.Move := fun z => z.2.1 = z.2.2 ∨
    ∃ p ∈ D.box, g ((z.1,z.2.1),p) = z.2.2
  have ht : Rel M := ((Func.fst.comp Func.snd).eq (Func.snd.comp Func.snd)).or
    (D.param_test hg).ex
  have hh := lt_min hr hs.rad
  have heq : (D.relation hv X).LocalEq M (min r s) := by
    intro t x y ht hx
    obtain ⟨h,h'⟩ := hu (show (t,x) ∈ Metric.closedBall 0 r from by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.1]
      exact (max_le ht.2 hx).trans (min_le_left _ _))
    constructor
    · rintro ⟨p,hp,hy⟩
      exact .inr ⟨p,hp,(h p hp).symm.trans hy⟩
    rintro (hy|⟨p,hp,hy⟩)
    · change x = y at hy
      subst y
      exact h' t
    exact ⟨p,hp,(h p hp).trans hy⟩
  exact ⟨M,_,hh,⟨ht,fun _ _ _ => .inl rfl,0,C,_,
    (hs.mono le_rfl le_rfl hh (min_le_right _ _)).congr heq⟩,heq⟩

open Tame.Radius
lemma select (D : Device E ι) {τ : ℝ → ℝ} {x y : ℝ → State} (ht : one.known τ)
    (hx : one.Tuple x) (hy : one.Tuple y) (hs : Tendsto τ (𝓝[>] 0) (𝓝 0))
    (hz : Tendsto x (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), D.relation hv X (τ r,x r,y r)) :
    ∃ p : ℝ → E, one.Tuple p ∧ ∀ᶠ r in 𝓝[>] (0:ℝ), p r ∈ D.box ∧
      D.run hv X (p r) (τ r) (x r) = y r := by
  obtain ⟨g,hg,hg'⟩ := D.model hv X
  have hu := (hs.prodMk_nhds hz).eventually hg'
  obtain ⟨p,hp,hh⟩ := (D.param_test hg).select ((one.tuple_scalar ht).prod (hx.prod hy))
    (((he.and hu).mono fun r h => by
      obtain ⟨⟨p,hp,hp'⟩,hu⟩ := h
      exact ⟨p,hp,(hu p hp).symm.trans hp'⟩).frequently)
  exact ⟨p,hp,(hh.and hu).mono fun _ h => ⟨h.1.1,(h.2 _ h.1.1).trans h.1.2⟩⟩

end Device
end Motion
end STLC3
