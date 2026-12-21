/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialSolve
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

lemma response_face (U : S.Shifted L Φ) (t : ℝ → ℝ)
    (hB : A.Carries (line β) (Z.q 0) (t 0) B) :
    ∀ᶠ p in 𝓝 (0:Knobs × ℝ), Z.response U B t ((0,p.1),p.2) =
      ((Φ p.1).1+p.2*β,(Φ p.1).2) := by
  have hu : Tendsto (fun p : Knobs × ℝ => ((0:ℝ),p.1)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (continuousAt_fst.tendsto)
  have ht := (U.analytic.continuousAt.tendsto.comp hu).const_add (Z.q 0)
  have hs := (continuousAt_snd (p := (0:Knobs × ℝ))).tendsto.const_add (t 0)
  rw [U.zero,add_zero] at ht
  simp only [Prod.snd_zero,add_zero] at hs
  filter_upwards [(ht.prodMk_nhds hs).eventually hB.face,
    continuousAt_fst.tendsto.eventually U.face] with p hp he
  simp only [Function.comp_apply] at hp
  rw [response,hp,hB.value,he]
  ext <;> simp [line]
  ring

lemma on_axis (U : S.Shifted L Φ) (t : ℝ → ℝ)
    (hB : A.Carries (line β) (Z.q 0) (t 0) B) :
    ∀ᶠ u in 𝓝 (0:ℝ), (Z.response U B t (0,u)).1 = u*β := by
  have ht : Tendsto (fun u : ℝ => ((0:Knobs),u)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hz : Φ 0 = 0 := U.face.self_of_nhds.symm.trans U.zero
  filter_upwards [ht.eventually (Z.response_face U t hB)] with u he
  simpa only [hz,Prod.fst_zero,zero_add] using! congrArg Prod.fst he

lemma set_radius (U : S.Shifted L Φ) (ht : AnalyticAt ℝ t 0)
    (hB : A.Carries (line β) (Z.q 0) (t 0) B) (hc : β ≠ 0)
    {g : Knobs → ℝ} (hg : AnalyticAt ℝ g 0) (hz : g 0 = 0)
    (hx : D.x ≲ₐ S.x) (hy : S.y ≍ₐ D.y) (hd : D.Basic) :
    ∃ (e : Trial → ℝ) (R : D.Shifted L (fun v => (g v,(Φ v).2))),
      AnalyticAt ℝ e 0 ∧ e 0 = 0 ∧ (∀ᶠ s in tiny, e (s,0) = 0) ∧
      ∀ᶠ p in trials, D.shift L p.1 (R.δ p) = S.shift L p.1 (Z.response U B t (p,e p)) := by
  have ha := Z.response_an U hB.smooth ht
  have hn := grain_index (hd.xr.2.2.2.trans (hx.trans Z.fits.1.1))
  obtain ⟨e,he,h₀,hv,hu⟩ := choose_radius hc ha (Z.response_base _ _ _)
    (Z.on_axis U t hB) hg hz (orderAt D.x - w.x)
  let G := fun p => Z.response U B t (p,e p)
  have hG : AnalyticAt ℝ G 0 := ha.comp_of_eq (analyticAt_id.prod he) (by simp [h₀])
  let R := fun p : Trial => (g p.2,(G p).2)
  have hR : AnalyticAt ℝ R 0 :=
    (hg.comp_of_eq (analytic_snd _) rfl).prod ((analytic_snd _).comp hG)
  have h₁ : R 0 = 0 := by
    have hv' : G 0 = 0 := by
      unfold G
      rw [h₀]
      exact Z.response_zero U B t
    have h₂' := congrArg Prod.snd hv'
    exact Prod.ext hz h₂'
  have h₂ : ∀ᶠ s in tiny, R (s,0) = 0 := by
    filter_upwards [hv,Z.response_base U B t] with s hs hb
    have hv' : G (s,0) = 0 := by unfold G; rw [hs,hb]
    have h₂' := congrArg Prod.snd hv'
    exact Prod.ext hz h₂'
  have h₃ : ∀ᶠ v in 𝓝 (0:Knobs), R (0,v) = (g v,(Φ v).2) := by
    have hl : Tendsto (fun v : Knobs => ((0:ℝ),v)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hw := he.continuousAt.tendsto.comp hl
    rw [h₀] at hw
    filter_upwards [(tendsto_id.prodMk_nhds hw).eventually (Z.response_face U t hB)] with v hh
    have h₂' := congrArg Prod.snd hh
    exact Prod.ext rfl h₂'
  refine ⟨e,⟨R,hR,h₁,h₂,h₃⟩,he,h₀,hv,?_⟩
  filter_upwards [hu.filter_mono trials_le] with p hp
  rw [Z.fits.shift_eq,shift,PlaneWeight.D_full,← orderAt_of_size hy,orderAt_eq Z.fits.2]
  exact Prod.ext (by dsimp only [R]; rw [hp,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]) rfl

end Zoom
end Spot
end FastSector

end STLC3
