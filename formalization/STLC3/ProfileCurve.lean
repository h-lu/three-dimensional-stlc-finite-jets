/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FreeDevice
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

namespace Profile
open STLC3.System.Cut

variable {f g : ι → E × ℝ → ℝ} {s u : UnitTime} {b' t : ℝ}

namespace Formula

variable {D : Formula E ι} {hv : ∀ i, InCube (v i)} {w : E × ℝ × ℝ}
    {L : Axis} {μ : ℝ} {K : Kit X Z}

open Tame.Radius
variable [FiniteDimensional ℝ E] {τ : ℝ → ℝ} {x' y' : ℝ → State}
    {Q : ℝ → ℝ → State} {w' : ℝ → E × ℝ × ℝ}

def curve (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m)
    (w : E × ℝ × ℝ) (l : ℝ) (x : State) :=
  Average.extPath (path hv X (D.capped.weight w l x,x))

lemma curve_model (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m) :
    ∃ G : (ℝ × State) × (E × ℝ × ℝ) × ℝ → State, Func G ∧
      ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ w ∈ D.capped.box, ∀ s ∈ UnitTime,
        D.curve hv X w z.1 z.2 s = G (z,w,s) := by
  let H := fun z : ((ℝ × State) × ℝ) × (E × ℝ × ℝ) × ℝ =>
    atPoint hv X D.left D.right z.2.1.1 (z.2.1.2.2^2*z.1.2)
      (z.1.1.1*z.2.1.2.1) z.1.1.2 z.2.2
  have hc : IsCompact (D.capped.box ×ˢ UnitTime) := D.capped.compact.prod isCompact_Icc
  have ha : ∀ p ∈ D.capped.box ×ˢ UnitTime, AnalyticAt ℝ H (0,p) := by
    intro p hp
    let z : ((ℝ × State) × ℝ) × (E × ℝ × ℝ) × ℝ := (0,p)
    obtain ⟨h₁,h₂⟩ := D.regular _ hp.1.1
    have hy := (analytic_fst _).comp (analytic_fst z)
    have hw := (analytic_fst _).comp (analytic_snd z)
    have hu := (analytic_snd _).comp hw
    exact atPoint_analytic hv X h₁ h₂ ((analytic_fst _).comp hw)
      ((((analytic_snd _).comp hu).fun_pow 2).fun_mul ((analytic_snd _).comp (analytic_fst z)))
      (((analytic_fst _).comp hy).fun_mul ((analytic_fst _).comp hu))
      ((analytic_snd _).comp hy) ((analytic_snd _).comp (analytic_snd z)) hp.2
      (zero_mul _) rfl
  obtain ⟨G,hg,he⟩ := cap_model hc ha
  refine ⟨G,hg,?_⟩
  filter_upwards [he,D.capped.small (atPoint_eq (E := E) hv X)] with z he hh w hw s hs
  obtain ⟨h₁,h₂⟩ := D.regular _ hw.1
  rw [curve,Average.extPath,projIcc_of_mem _ hs]
  exact (hh w hw _ _ _ _ _ h₁ h₂ (D.cap_eq w z.1 z.2) ⟨_,hs⟩).symm.trans
    (he (w,s) ⟨hw,hs⟩)

lemma known_curve (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m)
    (ht : one.known τ) (hx : one.Tuple x') (hw : one.Tuple w')
    (hs : Tendsto τ (𝓝[>] 0) (𝓝 0)) (hz : Tendsto x' (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ r in 𝓝[>] (0:ℝ), w' r ∈ D.capped.box) :
    ∃ Q : ℝ → ℝ → State, KnownCurve Q ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ s ∈ UnitTime, Q r s = D.curve hv X (w' r) (τ r) (x' r) s := by
  obtain ⟨G,hg,hh⟩ := D.curve_model hv X
  refine ⟨fun r s => G ((τ r,x' r),w' r,s),?_,?_⟩
  · intro β g B e _ hB s hs
    have h₁ : B.Tuple (fun i => x' (e i)) := fun J => hB (hx J)
    have h₂ : B.Tuple (fun i => w' (e i)) := fun J => hB (hw J)
    exact hg B (((B.tuple_scalar (hB ht)).prod h₁).prod (h₂.prod (B.tuple_scalar hs)))
  filter_upwards [(hs.prodMk_nhds hz).eventually hh,he] with r hh he s hs
  exact (hh _ he _ hs).symm

omit [FiniteDimensional ℝ E] in
lemma small_curve (D : Formula E ι) (hv : ∀ i, InCube (v i)) (X : System m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 (0:ℝ × State), ∀ w ∈ D.capped.box, ∀ s : ℝ,
      ‖D.curve hv X w z.1 z.2 s‖ ≤ δ := by
  filter_upwards [D.capped.small
    (small_norm (path_analytic hv X).continuousAt (path_zero hv X) hδ)] with z h w hw s
  exact ((path hv X (D.capped.weight w z.1 z.2,z.2)).norm_coe_le_norm _).trans (h w hw).le

end Formula
end Profile
end Motion
end STLC3
