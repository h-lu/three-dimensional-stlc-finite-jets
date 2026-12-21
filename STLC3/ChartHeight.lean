/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StripDerivative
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

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)


abbrev Patch := (ℝ × ℝ) × ℝ × ℝ

def slice (θ : ℝ) (z : (ℝ × ℝ) × ℝ) := D.surface θ ((z.1.1,z.2),z.1.2)

lemma slice_regular (θ : ℝ) : AnalyticAt ℝ (D.slice θ) 0 := by
  have h := analytic_fst (0 : (ℝ × ℝ) × ℝ)
  exact (D.surface_regular θ).comp_of_eq ((((analytic_fst _).comp h).prod
    (analytic_snd _)).prod ((analytic_snd _).comp h)) rfl

lemma slice_vertical (θ : ℝ) : F.Z (fderiv ℝ (fun z => D.slice θ (0,z)) 0 1) = 1 := by
  let φ := (seat F a θ).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have he : (fun z => D.slice θ (0,z)) =ᶠ[𝓝 0] φ :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (D.zero_strip θ)
  rw [he.fderiv_eq,φ.hasFDerivAt.fderiv]
  exact seat_Z ..

lemma slice_factor (θ : ℝ) :
    ∃ J : Patch → State, AnalyticAt ℝ J 0 ∧ F.Z (J 0) = 1 ∧
    ∀ᶠ z in 𝓝 0, D.slice θ (z.1,z.2.1) - D.slice θ (z.1,z.2.2) =
      (z.2.1 - z.2.2) • J z := by
  obtain ⟨J,hJ,he,h⟩ := factor_state (D.slice_regular θ)
  refine ⟨fun z => J z 1,analytic_eval hJ analyticAt_const,by simp only [he,D.slice_vertical],?_⟩
  filter_upwards [h] with z hz
  rw [hz,← map_smul,smul_eq_mul,mul_one]

lemma vertical (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Patch),
      let p := D.slice θ (z.1,z.2.1)
      let q := D.slice θ (z.1,z.2.2)
      ‖p-q‖ ≤ C*|z.2.1-z.2.2| ∧ |z.2.1-z.2.2| ≤ 2*|F.Z p - F.Z q| := by
  obtain ⟨J,hJ,hz,he⟩ := D.slice_factor θ
  have ht : Tendsto (fun z => F.Z (J z)) (𝓝 0) (𝓝 1) := by
    simpa [hz] using! (F.Z.continuous.tendsto _).comp hJ.continuousAt.tendsto
  refine ⟨‖J 0‖+1,by positivity,?_⟩
  filter_upwards [hJ.continuousAt.tendsto.norm.eventually_le_const (lt_add_one _),
    ht.eventually_const_le (show (1:ℝ)/2 < 1 by norm_num),he] with z hj hh he
  dsimp only
  rw [← map_sub,he,norm_smul,Real.norm_eq_abs,mul_comm,map_smul,smul_eq_mul,abs_mul]
  exact ⟨mul_le_mul_of_nonneg_right hj (abs_nonneg _),by
    linarith only [mul_le_mul_of_nonneg_left (hh.trans (le_abs_self _)) (abs_nonneg (z.2.1-z.2.2))]⟩

def Resolves (θ α : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Patch),
    let p := D.slice θ (z.1,z.2.1)
    let q := D.slice θ (z.1,z.2.2)
    ∀ ε : ℝ, |F.Z p - F.Z q| ≤ α*‖p-q‖ + ε → ‖p-q‖ + |z.2.1-z.2.2| ≤ C*ε

lemma resolves (θ : ℝ) : ∃ α : ℝ, 0 < α ∧ ∀ β : ℝ, β ≤ α → D.Resolves θ β := by
  obtain ⟨C,hC,he⟩ := D.vertical θ
  refine ⟨1/(4*C),by positivity,?_⟩
  intro β hβ
  refine ⟨(C+1)*4,by positivity,?_⟩
  filter_upwards [he] with z he
  dsimp only
  intro ε hε
  let p := D.slice θ (z.1,z.2.1)
  let q := D.slice θ (z.1,z.2.2)
  have hm := mul_le_mul_of_nonneg_right hβ (norm_nonneg (p-q))
  have h := hm.trans (mul_le_mul_of_nonneg_left he.1 (by positivity))
  rw [← mul_assoc,show 1/(4*C)*C = 1/4 by field_simp] at h
  have hh : |z.2.1-z.2.2| ≤ 4*ε := by linarith only [he.2,h,hε]
  linarith only [he.1,hh,mul_le_mul_of_nonneg_left hh hC.le]

lemma resolves_pair (θ : ℝ) :
    ∃ α : ℝ, 0 < α ∧ D.Resolves θ α ∧ W.Resolves θ α := by
  obtain ⟨c,hc,he⟩ := D.resolves θ
  obtain ⟨d,hd,hf⟩ := W.resolves θ
  exact ⟨min c d,lt_min hc hd,he _ (min_le_left _ _),hf _ (min_le_right _ _)⟩


end Transit

end Cut
end System
end STLC3
