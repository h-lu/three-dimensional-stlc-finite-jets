/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopInverse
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

variable {M : Move} {k : ℕ} {V W : State} {Q : ℝ → State}

abbrev Changes := (ℝ × ℝ) × ℝ

lemma add_ray (A : Study) (r z l u v : ℝ) :
    A.atRay r z+l • A.atRay u v = A.atRay (r+l*u) (z+l*v) := by
  apply A.frame.injective
  ext1
  · change A.frame.P (_+_) = A.frame.P _
    rw [map_add,map_smul,A.plane,A.plane,A.plane,add_smul,mul_smul]
  · change A.frame.Z (_+_) = A.frame.Z _
    rw [map_add,map_smul,A.height,A.height,A.height,smul_eq_mul]

lemma ray_of_plane (A : Study) (hx : A.frame.P x = u • A.dir) :
    x = A.atRay u (A.frame.Z x) := by
  rw [atRay,← hx,A.frame.point_coord]

lemma analytic_ray (A : Study) : AnalyticAt ℝ (fun p : ℝ × ℝ => A.atRay p.1 p.2) 0 :=
  (A.frame.symm.toContinuousLinearMap.analyticAt _).comp
    (f := fun p : ℝ × ℝ => (p.1 • A.dir,p.2))
      (((analytic_fst _).fun_smul analyticAt_const).prod (analytic_snd _))

/-- Relative change of height in scaled coordinates. -/
structure HeightGraph (A : Study) (M : Move) (f : ℝ → ℝ) (d k : ℕ)
    (g : ℝ × Changes → ℝ) : Prop where
  analytic : AnalyticAt ℝ g 0
  zero : ∀ᶠ s in 𝓝[>] (0:ℝ), g (s,0) = 0
  move : ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ p : Changes in 𝓝 0,
    A.Link M t (s^d+s^k*p.1.1) (f (s^d)+s^k*p.1.2) (s^d+s^k*p.1.1+s^k*p.2)
      (f (s^d)+s^k*p.1.2+s^k*g (s,p))

theorem SplitLoop.heightGraph (D : A.SplitLoop M f) (ht : 0 < t)
    (hp : A.ProtectedRay M t f) (hd : A.dir ≠ 0) :
    ∃ k, k ≤ D.d ∧ ∃ g, A.HeightGraph M f D.d k g := by
  obtain ⟨k,V,hk,hle,hv,h⟩ := D.order hd
  obtain ⟨G,hG⟩ := D.normalize hk hle h
  obtain ⟨h₁,h₂⟩ := D.transverse hp ht hv h hG
  obtain ⟨Y,hY,hz,hy,hm⟩ := hG.solve h₁ h₂
  let S := fun p : Changes => (A.atRay p.1.1 p.1.2,p.2 • A.dir)
  have hs : AnalyticAt ℝ S 0 :=
    by
      have h := A.analytic_ray.comp (f := Prod.fst) (g := fun p : ℝ × ℝ => A.atRay p.1 p.2)
        (analytic_fst (0:Changes))
      exact h.prod ((analytic_snd _).fun_smul (analyticAt_const (v := A.dir)))
  have hs₀ : S 0 = 0 := by simp [S]
  let J := fun p : ℝ × Changes => ((p.1,(S p.2).1),(S p.2).2)
  have hJ : AnalyticAt ℝ J 0 :=
    ((analytic_fst _).prod ((analytic_fst _).comp (hs.comp (f := Prod.snd) (g := S) (analytic_snd (0:ℝ × Changes))))).prod
      ((analytic_snd _).comp (hs.comp (f := Prod.snd) (g := S) (analytic_snd (0:ℝ × Changes))))
  have hJ₀ : J 0 = 0 := by simp [J,hs₀]
  have ha : AnalyticAt ℝ (Y ∘ J) 0 := (show AnalyticAt ℝ Y (J 0) by rwa [hJ₀]).comp hJ
  refine ⟨k,hle,A.frame.Z ∘ Y ∘ J,(A.frame.Z.analyticAt _).comp ha,?_,?_⟩
  · filter_upwards [hz] with s hz
    simp only [Function.comp_apply,J,hs₀,Prod.fst_zero,Prod.snd_zero,hz,map_zero]
  intro b hb
  have h₃ := hJ.continuousAt.tendsto
  rw [hJ₀] at h₃
  have h₄ := hs.continuousAt.tendsto
  rw [hs₀] at h₄
  filter_upwards [D.ray,hm b hb,sections (h₃.eventually hy)] with s hr hm hy
  filter_upwards [h₄.eventually hm,hy] with p hm hy
  change A.frame.P (Y (J (s,p))) = p.2 • A.dir at hy
  change M.upto (b,D.Q s+s^k • A.atRay p.1.1 p.1.2,
    D.Q s+s^k • A.atRay p.1.1 p.1.2+s^k • Y (J (s,p))) at hm
  rwa [hr,A.add_ray,A.ray_of_plane hy,A.add_ray] at hm


end Study
end System
end STLC3
