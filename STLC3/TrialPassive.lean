/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialHorizontal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

open Hierarchy.Family
variable {Φ Ψ : Knobs → Space} {C₁ : Lens V} {w' : PlaneWeight} {k₀ : Knobs}

open Lens.Model
variable {α : ℝ → ℝ} {β : ℝ} {U : S.Shifted L Φ} {A : C.Model w 0 L i}
    {B : BoxTime → Space}

namespace Zoom
variable (Z : S.Zoom w L) {t : ℝ → ℝ} {e : Trial → ℝ}

lemma fixed (U : S.Shifted L Φ)
    (hB : A.Solution (Z.q 0) B) (ht : AnalyticAt ℝ t 0) (hz : t 0 = 0)
    (hc : S.Close D T) :
    ∃ U' : D.Shifted L Φ, ∀ p : Trial,
      D.shift L p.1 (U'.δ p) = S.shift L p.1 (Z.response U B t (p,0)) := by
  let G := fun p => Z.response U B t (p,0)
  have hA := Z.response_an U (B := B) (t := t) (by rw [hz]; exact hB.analytic) ht
  have hG : AnalyticAt ℝ G 0 := hA.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have he : ∀ᶠ v in 𝓝 (0:Knobs), G (0,v) = Φ v := by
    have hu : Tendsto (fun v : Knobs => ((0:ℝ),v)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hv := (U.analytic.continuousAt.tendsto.comp hu).const_add (Z.q 0)
    rw [U.zero,add_zero] at hv
    filter_upwards [(tendsto_const_nhds.prodMk_nhds hv).eventually hB.initial,U.face]
      with v h₁ h₂
    simp only [Function.comp_apply] at h₁
    unfold G
    rw [response,hz,add_zero,h₁,hB.start,add_sub_cancel_left,h₂]
  refine ⟨⟨G,hG,Z.response_zero U B t,Z.response_base U B t,he⟩,?_⟩
  intro p
  simp only [shift,orderAt_of_size hc.radial.size,orderAt_of_size hc.lateral.size]
  rfl

end Zoom
end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {Φ : Knobs → Space} {w : PlaneWeight} {J : Individual C (i j)}
    {P : FastSector.Pattern C}
open Lens.Model

lemma Retime.passive (H₀ : (f.leg C j).Passive C (i j) f.baseCharge (f.slotCharge j))
    (hr : (f.spot C j 0).Report P)
    (Z : (f.spot C j 0).Zoom w L) (hs : (f.spot C j 0).Holding (grain^L))
    (hc : f.slotCharge j ≲ₐ grain^L) (U : (f.spot C j 0).Shifted L Φ) :
    ∃ U' : (f.spot C j 1).Shifted L Φ, Nonempty (f.Retime j L (U.state C) (U'.state C)) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ha := H₀.point _ h₀
  have hh := H₀.kind_at h₀
  have he := hh.zero Z.fits
  have ht := ha.passive_height hh (H₀.level _ h₀) hs.bound hc
  have hg : V.factor w (i j)*(f.spot C j 0).atPlane (C.G (i j)) ≲ₐ grain^L := by
    rw [View.factor,he,pow_zero,one_mul]
    have hy := ht.sub ((ha.toBasic.trace_error (C.g_an (i j))).trans hs.level)
    change (f.spot C j 0).vz (C.vector (i j)) -
      ((f.spot C j 0).vz (C.vector (i j))-(f.spot C j 0).atPlane (C.G (i j))) ≲ₐ _ at hy
    rwa [sub_sub_cancel] at hy
  obtain ⟨A⟩ := Z.realize hr ha.ready hg
  obtain ⟨B₁,hB⟩ := A.solution (Z.q 0)
  have h₀' : f.dur 0 j = 0 := by rw [f.dur_zero]; rfl
  obtain ⟨U',hu'⟩ := Z.fixed U hB (component f.dur_analytic j) h₀'
    (D := f.spot C j 1) (H₀.step h₀ h₁)
  refine ⟨U',fixed_duration ?_⟩
  have hres := Z.response_eq U (Record.flight f C j) (H₀.basic _ h₁)
    (t := fun s => f.dur s j) (B := B₁) (by rw [h₀']; exact hB.analytic)
    (by rw [h₀']; exact hB.exact) (component f.dur_analytic j)
    (Eventually.of_forall fun _ => by rw [he,pow_zero,one_mul])
    (e := fun _ => 0) tendsto_const_nhds
  filter_upwards [hres] with p hp
  rw [mul_zero,add_zero] at hp
  rw [hp,← hu']
  rfl

end Hierarchy.Family

end STLC3
