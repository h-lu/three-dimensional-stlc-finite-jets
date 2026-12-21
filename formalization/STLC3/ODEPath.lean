/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Primitive
public import STLC3.Evolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace LocalODE
open Average
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {T : ℝ} {x : E} {q : C(UnitTime,E)}

def primitivePath (p : C(UnitTime,E)) : C(UnitTime,E) where
  toFun s := ∫ t in (0:ℝ)..s.val, extPath p t
  continuous_toFun := by
    have h := intervalIntegral.continuousOn_primitive_interval' (extPath_int p) left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at h
    exact h.domRestrict

def primLinear : C(UnitTime,E) →ₗ[ℝ] C(UnitTime,E) where
  toFun := primitivePath
  map_add' p q := by
    ext s : 1
    exact intervalIntegral.integral_add ((extPath_cont p).intervalIntegrable 0 s.val)
      ((extPath_cont q).intervalIntegrable _ _)
  map_smul' c p := by
    ext s : 1
    exact intervalIntegral.integral_smul c (extPath p)

def primOp : C(UnitTime,E) →L[ℝ] C(UnitTime,E) :=
  primLinear.mkContinuous 1 (by
    intro p
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro s
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s.val)
      (f := extPath p) (fun _ _ => p.norm_coe_le_norm _)).trans ?_
    rw [sub_zero,abs_of_nonneg s.property.1,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) s.property.2)

def Integral (F : E → E) (T : ℝ) (x : E) (q : C(UnitTime,E)) :=
  ∀ s : UnitTime, q s = x + T • ∫ r in (0:ℝ)..s.val, F (extPath q r)

/-- Signed autonomous trajectories, including uniqueness in a
neighbourhood of the constant zero path. -/
structure Solver (F : E → E) where
  run : ℝ × E → C(UnitTime,E)
  regular : AnalyticAt ℝ run 0
  start : run 0 = 0
  solves : ∀ᶠ p in 𝓝 (0 : ℝ × E), Integral F p.1 p.2 (run p)
  unique : ∀ᶠ z in 𝓝 (0 : ℝ × C(UnitTime,E)), ∀ x, Integral F z.1 x z.2 → run (z.1,x) = z.2

variable [CompleteSpace E]

theorem solver (hF : AnalyticAt ℝ F 0) : Nonempty (Solver F) := by
  obtain ⟨V,hV,hv⟩ := Superposition.analytic UnitTime hF
  obtain ⟨S,hS,h₀,hs,hu⟩ := OperatorEquation.solve hV
  let L : E →L[ℝ] C(UnitTime,E) := ContinuousLinearMap.const ℝ UnitTime
  let R := fun p : ℝ × E => (p.1 • (primOp (E := E)),L p.2)
  have hR : AnalyticAt ℝ R 0 :=
    ((analytic_fst _).comp (analytic_scale_first _)).prod ((L.analyticAt _).comp (analytic_snd _))
  have hR₀ : R 0 = 0 := by simpa only [R,Prod.fst_zero,Prod.snd_zero,map_zero] using
    (scale_first_zero (H := C(UnitTime,E)) (primOp (E := E)))
  have hA : AnalyticAt ℝ (S ∘ R) 0 := hS.comp_of_eq hR hR₀
  have hA₀ : (S ∘ R) 0 = 0 := by simp [hR₀,h₀]
  have hq : ∀ᶠ p in 𝓝 (0 : C(UnitTime,E)), ∀ s : UnitTime,
      primOp (V p) s = ∫ t in (0:ℝ)..s.val, F (extPath p t) := by
    filter_upwards [hv] with p hp s
    change (∫ t in (0:ℝ)..s.val, extPath (V p) t) = _
    simp only [extPath,hp]
  refine ⟨⟨_,hA,hA₀,?_,?_⟩⟩
  · have ht := hR.continuousAt.tendsto
    have ht' := hA.continuousAt.tendsto
    rw [hR₀] at ht
    rw [hA₀] at ht'
    filter_upwards [ht.eventually hs,ht'.eventually hq] with p hp he s
    rw [← he]
    exact DFunLike.congr_fun hp s
  let W := fun z : ℝ × C(UnitTime,E) => (z.1 • (primOp (E := E)),z.2)
  have hw : Tendsto W (𝓝 0) (𝓝 0) := by
    have he : W 0 = 0 := scale_first_zero (H := C(UnitTime,E)) (primOp (E := E))
    have ht := (show AnalyticAt ℝ W 0 from analytic_scale_first _).continuousAt.tendsto
    rwa [he] at ht
  filter_upwards [hw.eventually hu,continuousAt_snd.tendsto.eventually hq] with z hz hq x hx
  have he : L x = z.2 - (z.1 • primOp) (V z.2) := by
    ext s : 1
    change x = z.2 s - z.1 • primOp (V z.2) s
    rw [hq,hx,add_sub_cancel_right]
  change S (z.1 • primOp,L x) = _
  rw [he]
  exact hz

end LocalODE
end STLC3
