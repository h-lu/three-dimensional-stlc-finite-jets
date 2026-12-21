/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M D : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B H h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ} {w : Space}

variable (G : Chart X i j)

variable {A Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {T U φ : ℝ → ℝ}

variable {P : ℝ → State} {B₂ : State → ℝ}

lemma Coordinates.tends (Y : Coordinates) : Tendsto Y.read (𝓝 0) (𝓝 0) :=
  by simpa using Y.analytic.continuousAt.tendsto

lemma Inverse.match_gain (h : Inverse Y I L) (hup : L (F.point 0 1) = (0,0,1))
    (hp : AnalyticAt ℝ B₂ 0) (hz : fderiv ℝ B₂ 0 = -fderiv ℝ Y.A 0)
    (a : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ w in 𝓝 (0:State × State), Y.T w.1 = Y.T w.2 →
      |Y.A w.1 - Y.A w.2| ≤ |(Y.A w.1 + B₂ w.1) - (Y.A w.2 + B₂ w.2)| →
      Y.Z w.2 < Y.Z w.1 + C*|Y.A w.1 - Y.A w.2| → 0 < F.gain a w.2 w.1 := by
  let H := fun p => Y.A p + B₂ p
  have hh : AnalyticAt ℝ H 0 := Y.axis.fun_add hp
  have hd : HasFDerivAt H (0:Axis) 0 := by
    have he := Y.axis.differentiableAt.hasFDerivAt.add hp.differentiableAt.hasFDerivAt
    rw [hz,add_neg_cancel] at he
    exact he
  have ha : AnalyticAt ℝ (H ∘ I) 0 := hh.comp_of_eq h.regular h.zero
  have he : fderiv ℝ (H ∘ I) 0 = 0 := by
    have h₀ : HasFDerivAt H (0:Axis) (I 0) := by rw [h.zero]; exact hd
    rw [(h₀.comp 0 h.differential).fderiv]
    rfl
  have ht : Tendsto (fun p : State × State => (Y.read p.1,Y.read p.2)) (𝓝 0) (𝓝 0) :=
    (Y.tends.comp continuousAt_fst.tendsto).prodMk_nhds (Y.tends.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually (h.align hup ha he a hC),
    (continuousAt_fst (p := (0:State × State))).eventually h.reverse,
    (continuousAt_snd (p := (0:State × State))).eventually h.reverse] with w hh h₁ h₂
  simp only [Function.comp_apply,h₁,h₂] at hh
  exact hh

/-- Compare at the longitudinal coordinate of the chosen source.
Both displacements in the transverse sum have the same sign along Q. -/
theorem Inverse.match_arc (h : Inverse Y I L) (hup : L (F.point 0 1) = (0,0,1))
    (hb : AnalyticAt ℝ B₂ 0) (hz : fderiv ℝ B₂ 0 = -fderiv ℝ Y.A 0)
    (a : ℝ) (hC : 0 ≤ C)
    (hq : AnalyticAt ℝ Q 0) (hq₀ : Q 0 = 0)
    (hx : Dial (Y.T ∘ Q)) (ht : Dial (Y.A ∘ Q)) (hu : Dial (B₂ ∘ Q))
    (hv : ∀ᶠ s in 𝓝[>] (0:ℝ), |Y.Z (Q s)| < C * Y.A (Q s))
    (hp : Tendsto P (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < Y.T (P s) ∧ Y.A (P s) = Y.A (Q s) ∧
      B₂ (P s) = B₂ (Q s) ∧ Y.Z (P s) < Y.Z (Q s)) :
    ∃ g, Tendsto g (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < F.gain a (P s) (Q (g s)) := by
  obtain ⟨φ,hφ⟩ := hx.reindex
  have hx' : Tendsto (Y.T ∘ P) (𝓝[>] 0) (𝓝[>] 0) := by
    have hh := Y.time.continuousAt.tendsto.comp hp
    rw [Y.base.1] at hh
    exact tendsto_nhdsWithin_iff.mpr ⟨hh,he.mono fun _ h => h.1⟩
  let g := φ ∘ (Y.T ∘ P)
  have hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0) := hφ.near.comp hx'
  have hh := hq.continuousAt.tendsto.comp (hg.mono_right nhdsWithin_le_nhds)
  rw [hq₀] at hh
  have hr := ht.ratio (Y.height.comp_of_eq hq hq₀) (by simp [hq₀,Y.base.2.2]) hv
  obtain ⟨d,hd,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and (hr.and (ht.sum_diff hu))).exists
  have hs := eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < d from hd))
  refine ⟨g,hg,?_⟩
  filter_upwards [hs,hg.eventually hs,he,hx'.eventually hφ.hit,
    (hh.prodMk_nhds hp).eventually (h.match_gain hup hb hz a hC)]
    with s hs hg he hx hm
  have hl := h₂ _ (Ioo_subset_Icc_self hg) _ (Ioo_subset_Icc_self hs)
  have hl' := h₁ _ (Ioo_subset_Icc_self hg) _ (Ioo_subset_Icc_self hs)
  simp only [Function.comp_apply] at hl hl' hm
  apply hm hx
  · rwa [he.2.1,he.2.2.1]
  rw [he.2.1]
  linarith only [he.2.2.2,(abs_le.mp hl').1]

end MonotoneChart
end STLC3
