/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AffineError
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


abbrev Grid := (ℝ × ℝ) × ℝ

def baseY (θ : ℝ) (p : State) := ordinate F θ (D.foot p)
def baseZ (p : State) := F.Z (D.foot p)

def chart (θ : ℝ) (p : State) : Grid := ((D.baseY θ p,D.baseZ p),T F a p)

lemma chart_regular (θ : ℝ) : AnalyticAt ℝ (D.chart θ) 0 :=
  ((((ordinate F θ).analyticAt _).comp D.foot_regular).prod
    ((F.Z.analyticAt _).comp D.foot_regular)).prod ((T F a).analyticAt _)

@[simp] lemma chart_zero (θ : ℝ) : D.chart θ 0 = 0 := by
  simp [chart,baseY,baseZ]

lemma chart_limit (θ : ℝ) : Tendsto (D.chart θ) (𝓝 0) (𝓝 0) := by
  simpa using (D.chart_regular θ).continuousAt.tendsto

lemma baseY_limit (θ : ℝ) : Tendsto (D.baseY θ) (𝓝 0) (𝓝 0) := by
  simpa using! ((ordinate F θ).continuous.tendsto 0).comp D.foot_limit

lemma baseZ_limit : Tendsto D.baseZ (𝓝 0) (𝓝 0) := by
  simpa using! (F.Z.continuous.tendsto 0).comp D.foot_limit

lemma unchart (θ : ℝ) : ∀ᶠ p in 𝓝 0, D.surface θ (D.chart θ p) = p := by
  filter_upwards [D.retrieve,D.foot_section] with p hr he
  change D.flow (seat F a θ (_, _),_) = _
  unfold baseY baseZ
  rwa [seat_restore θ he]

lemma seat_limit (F : Frame) (a θ : ℝ) : Tendsto (seat F a θ) (𝓝 0) (𝓝 0) := by
  simpa using (seat F a θ).continuous.tendsto 0

lemma grid_limit (F : Frame) (a θ : ℝ) :
    Tendsto (fun z : Grid => (seat F a θ z.1,z.2)) (𝓝 0) (𝓝 0) :=
  ((seat_limit F a θ).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto

lemma chart_surface (θ : ℝ) : ∀ᶠ z in 𝓝 0, D.chart θ (D.surface θ z) = z := by
  have ht := grid_limit F a θ
  filter_upwards [ht.eventually D.foot_const,ht.eventually D.shift,
    ((seat_limit F a θ).comp (continuousAt_fst (p := (0:Grid))).tendsto).eventually D.foot_fixed]
    with z he hs hf
  have h₁ : D.foot (D.surface θ z) = seat F a θ z.1 := he.trans (hf (seat_T ..))
  have h₂ : T F a (D.surface θ z) = z.2 := hs.trans (by simp)
  simp only [chart,baseY,baseZ,h₁,h₂,seat_Y,seat_Z]

lemma zero_strip (θ : ℝ) : ∀ᶠ z in 𝓝 0, D.surface θ (z,0) = seat F a θ z :=
  (seat_limit F a θ).eventually D.flow_zero

lemma line_step (θ : ℝ) : ∀ᶠ z in 𝓝 (0 : Grid × ℝ),
    D.surface θ (z.1.1,z.1.2 + z.2) = D.flow (D.surface θ z.1,z.2) :=
  by
    have ht : Tendsto (fun z : Grid × ℝ => ((seat F a θ z.1.1,z.1.2),z.2)) (𝓝 0) (𝓝 0) :=
      ((grid_limit F a θ).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
    exact ht.eventually D.add

/-- The change of ordinate in passing between the two charts is
bounded by a constant times the absolute transverse coordinate. -/
lemma ordinate_change (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:Grid),
      |W.baseY θ (D.surface θ z) - z.1.1| ≤ C * |z.2| := by
  have h : AnalyticAt ℝ (W.baseY θ ∘ D.surface θ) 0 :=
    (((ordinate F θ).analyticAt _).comp W.foot_regular).comp_of_eq
      (D.surface_regular θ) (D.surface_zero θ)
  obtain ⟨C,hC,he⟩ := Division.affine_error h
  refine ⟨C,hC,?_⟩
  have ht := (continuousAt_fst (p := (0:Grid))).tendsto
  filter_upwards [he,ht.eventually (D.zero_strip θ),
    ((seat_limit F a θ).comp ht).eventually W.foot_fixed] with z he hh hw
  have h₁ : W.baseY θ (D.surface θ (z.1,0)) = z.1.1 := by
    simp only [Function.comp_apply] at hw
    rw [hh,baseY,hw (seat_T ..),seat_Y]
  simpa only [Function.comp_apply,h₁] using he.1

def traceCoord (θ : ℝ) (B : Axis) (z : Grid × ℝ) :=
  B (D.foot (W.flow (D.surface θ z.1,z.2)))

lemma trace_analytic (θ : ℝ) (B : Axis) : AnalyticAt ℝ (D.traceCoord W θ B) 0 := by
  have hv := (D.surface_regular θ).comp_of_eq (analytic_fst (0 : Grid × ℝ)) rfl
  have hw := W.analytic_flow.comp_of_eq (hv.prod (analytic_snd _)) (by simp)
  exact (B.analyticAt _).comp (D.foot_regular.comp_of_eq hw (by
    change W.flow (D.surface θ 0,0) = _
    rw [D.surface_zero]; exact W.origin))

lemma trace_bound (θ : ℝ) (B : Axis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0 : Grid × ℝ),
      let u := D.traceCoord W θ B z - B (seat F a θ z.1.1)
      |u| ≤ C * |z.2| ∧
      |u - B (D.projected W (seat F a θ z.1.1,z.1.2)) * z.2| ≤ C * z.2^2 := by
  obtain ⟨C,hC,he⟩ := Division.affine_error (D.trace_analytic W θ B)
  refine ⟨C,hC,?_⟩
  have ht := (continuousAt_fst (p := (0:Grid × ℝ))).tendsto
  filter_upwards [he,
    ((D.surface_limit θ).comp ht).eventually W.flow_zero,
    ((grid_limit F a θ).comp ht).eventually (D.projected_deriv W),
    ((grid_limit F a θ).comp ht).eventually D.foot_const,
    ((seat_limit F a θ).comp (continuousAt_fst.tendsto.comp ht)).eventually D.foot_fixed]
    with z he hw hd hc hf
  have h₁ : D.traceCoord W θ B (z.1,0) = B (seat F a θ z.1.1) :=
    congrArg B ((congrArg D.foot hw).trans (hc.trans (hf (seat_T ..))))
  have h₂ : deriv (fun s => D.traceCoord W θ B (z.1,s)) 0 =
      B (D.projected W (seat F a θ z.1.1,z.1.2)) :=
    (B.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  rwa [h₁,h₂] at he

end Transit

end Cut
end System
end STLC3
