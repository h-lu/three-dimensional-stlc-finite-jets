/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GenericForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

def Regular (g : State → ℝ) (v : State) :=
  (∀ᶠ z in 𝓝 0, g z = 0) ∨ ¬∀ᶠ s in 𝓝 (0:ℝ), g (s • v) = 0

abbrev Tests (m : ℕ) := Option (Label m ⊕ (Label m × Label m × Bool))

def forms (F : Frame) (X : System m) : Tests m → State → ℝ
  | none => Y F
  | some (.inl i) => fun v => area (X₀ F) (Y F) (X.vertex i 0) v
  | some (.inr (i,j,false)) => minors F (X.vertex i) (X.vertex j)
  | some (.inr (i,j,true)) => determinant F (X.vertex i) (X.vertex j)

lemma forms_analytic (F : Frame) (X : System m) (s : Tests m) :
    AnalyticAt ℝ (forms F X s) 0 := by
  have hv (i : Label m) : AnalyticAt ℝ (X.vertex i) 0 := X.velocity_analytic _
  rcases s with _|i|⟨i,j,_|_⟩
  · exact (Y F).analyticAt _
  · exact area_analytic (X₀ F) (Y F) (analyticAt_const (v := X.vertex i 0)) analyticAt_id
  · exact minors_analytic F (hv i) (hv j)
  · exact det_analytic F (hv i) (hv j)

lemma Regular.linear {g : State → ℝ} (h : Regular g v) (hz : g v = 0)
    (hs : ∀ (a : ℝ) p, g (a • p) = a*g p) (p : State) : g p = 0 := by
  have ht := (tendsto_id (x := 𝓝 (0:ℝ))).smul_const p
  rw [zero_smul] at ht
  rcases h with h|h
  · obtain ⟨s,he,hp⟩ := (((ht.eventually h).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    rw [hs] at he
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hp)
  exact (h (Eventually.of_forall fun a => by rw [hs,hz,mul_zero])).elim

lemma coord0 (F : Frame) (p : ℝ × ℝ) :
    X₀ F (F.point (planar.symm p) 0) = p.1 ∧ Y F (F.point (planar.symm p) 0) = p.2 := by
  change (planar (F.P _)).1 = p.1 ∧ (planar (F.P _)).2 = p.2
  simp

lemma generic_of_regular (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (h : ∀ s : Tests m, Regular (forms F X s) v) :
    Generic F X (X₀ F v / Y F v) := by
  have hy : Y F v ≠ 0 := by
    intro hn
    have he := (h none).linear hn (fun a p => (Y F).map_smul a p)
      (F.point (planar.symm (0,1)) 0)
    exact one_ne_zero ((coord0 F (0,1)).2.symm.trans he)
  let a := X₀ F v/Y F v
  have ht : T F a v = 0 := by rw [transverse,div_mul_cancel₀ _ hy,sub_self]
  refine ⟨?_,fun i j => preserves_of_regular (h (some (.inr (i,j,false)))) ht,
    fun i j => preserves_of_regular (h (some (.inr (i,j,true)))) ht⟩
  intro i hi
  change T F a (X.vertex i 0) = 0 at hi
  have h₁ := sub_eq_zero.mp (transverse F a v ▸ ht : X₀ F v - a*Y F v = 0)
  have h₂ := sub_eq_zero.mp (transverse F a _ ▸ hi : X₀ F (X.vertex i 0)-a*Y F (X.vertex i 0) = 0)
  have h₀ : area (X₀ F) (Y F) (X.vertex i 0) v = 0 := by rw [area,h₁,h₂]; ring
  have he : ∀ p, area (X₀ F) (Y F) (X.vertex i 0) p = 0 :=
    (h (some (.inl i))).linear h₀ (by intro t p; simp only [forms,area,map_smul,smul_eq_mul]; ring)
  have hh := he (F.point (planar.symm (1,0)) 0)
  rw [area,(coord0 F (1,0)).1,(coord0 F (1,0)).2] at hh
  exact eq_zero hi (by simpa using hh) (ho.fields hX i)

theorem generic_exists (ho : F.Oriented X) (hX : X.drift 0 = 0) :
    ∃ a, Generic F X a := by
  obtain ⟨v,_,h⟩ := Sturm.regular_axis (forms_analytic F X)
  exact ⟨_,generic_of_regular ho hX h⟩

end Cut
end System
end STLC3
