/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonOrder
public import STLC3.Residual

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame
variable {m : ℕ} {X : System m} {F : Frame}

def horizontal (F : Frame) : Plane →L[ℝ] State :=
  F.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Plane ℝ)

@[simp] lemma horizontal_apply (F : Frame) (y : Plane) : F.horizontal y = F.point y 0 := rfl

@[simp] lemma point_zero (F : Frame) : F.point 0 0 = 0 := map_zero F.symm

def Horizontal (F : Frame) (X : System m) : Prop := ∀ x : Plane, X.WordCone (F.point x 0)

abbrev Params := (ℝ × State) × Plane

/-- Analytic normalized endpoint from initial state s^k a, attaining
the exact projection s^k x. The height is unchanged at s = 0. -/
structure Correction (F : Frame) (X : System m) where
  k : ℕ
  pos : 0 < k
  w : Word m (ℝ × Plane)
  family : w.Family
  y : Params → Plane
  ana : AnalyticAt ℝ y 0
  zero : y 0 = 0
  V : Params → State
  analytic : AnalyticAt ℝ V 0
  center : ∀ᶠ p in 𝓝 (0 : State × Plane), F.Z (V ((0,p.1),p.2)) = F.Z p.1
  hit : ∀ᶠ p in 𝓝 (0 : Params), F.P (V p) = p.2
  realize : ∀ᶠ p in 𝓝 (0 : Params),
    X.run w (p.1.1, y p) (p.1.1^k • p.1.2) = p.1.1^k • V p

theorem Horizontal.correction (h : F.Horizontal X) : Nonempty (F.Correction X) := by
  obtain ⟨k,hk,he⟩ := System.familyOrder_linear (E := Plane) F.horizontal h
  have h₁ := he 1 one_pos id analyticAt_id
  rw [one_mul] at h₁
  obtain ⟨w,hw,V,hV,hV₀,hreal⟩ := h₁
  let A := fun p : Params => ((p.1.1,p.2),p.1.2)
  have ha : AnalyticAt ℝ A 0 :=
    (((analytic_fst _).comp (analytic_fst _)).prod (analytic_snd _)).prod
      ((analytic_snd _).comp (analytic_fst _))
  let f := fun p : Params => F.P (V (A p))
  have hf : AnalyticAt ℝ f 0 :=
    (F.P.analyticAt _).comp ((hV 0).comp (f := A) ha)
  have hf₀ : ∀ᶠ y in 𝓝 0, f (0,y) = y := by
    filter_upwards [hV₀] with y hy
    change F.P (V ((0,y),0)) = y
    simp [hy]
  obtain ⟨y,hy,hy₀,hi,_⟩ := implicit_id hf hf₀
  let B := fun p : Params => A (p.1,y p)
  have hb₀ : B 0 = (0,0) := by simp [B,A,hy₀]
  have hb : AnalyticAt ℝ B 0 :=
    (((analytic_fst _).comp (analytic_fst _)).prod hy).prod ((analytic_snd _).comp (analytic_fst _))
  have ht := hb.continuousAt.tendsto
  rw [hb₀] at ht
  refine ⟨k,hk,w,hw,y,hy,hy₀,V ∘ B,?_,?_,hi,ht.eventually (hreal 0)⟩
  · exact (show AnalyticAt ℝ V (B 0) by rw [hb₀]; exact hV 0).comp hb
  · let C := fun p : State × Plane => (((0:ℝ),p.1),p.2)
    have hc : Tendsto C (𝓝 0) (𝓝 0) := (show ContinuousAt C 0 by unfold C; fun_prop).tendsto
    have ht' := hy.continuousAt.tendsto
    rw [hy₀] at ht'
    filter_upwards [(ht'.comp hc).eventually hV₀] with p hp
    change F.Z (V ((0,(y ∘ C) p),p.1)) = F.Z p.1
    rw [hp]
    simp

end Frame
end STLC3
