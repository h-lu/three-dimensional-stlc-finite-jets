/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TurnTransport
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


lemma Close.trace (hc : S.Close D T) (hs : S.Report P) (hd : D.Basic) (i : Label m) :
    S.atPlane (C.G i) ≲ₐ D.atPlane (C.G i) := by
  by_cases h : (support (C.G i)).Nonempty
  · obtain ⟨a,ha⟩ := hs.entry (i,true) h
    have he := ha.congr hc.radial.size hc.lateral.size
    exact ((hs.toBasic.shows (C.G_an i) ha).bound hs.toBasic).trans
      (((hc.radial.upper.pow a.1).mul (hc.lateral.upper.pow a.2)).trans
        ((hd.shows (C.G_an i) he).size hd he.1).2)
  rw [hs.toBasic.at_zero (Monom.flat (C.G_an _) h)]
  exact no_size _
end Spot
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {τ' : Bool} {M : Value tiny}

lemma relative_transport (hj : h.Play P g l r τ j) (hj' : h.Play P g l r τ' j')
    (he : j < j') (hh : Gap f P j j') (hm : (f.spot C j 1).mass ≲ₐ M)
    (hy : M ≲ₐ (f.spot C j 1).y)
    (hu₁ : C.unit (i j,τ) (f.spot C j 1)*(f.spot C j 1).atPlane (C.G (i j)) ≲ₐ M)
    (hu₂ : C.unit (i j',τ') (f.spot C j 1)*(f.spot C j 1).atPlane (C.G (i j')) ≲ₐ M) :
    f.Transported C j j' (C.unit (i j,τ) (f.spot C j 1))
      (C.unit (i j',τ') (f.spot C j 1)) M := by
  rcases (W.cross A hj.cell hj'.cell ⟨he,hj.active,hj'.active,hh⟩).2 with ha|ha
  · exact ha.transported _ _ _ _
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hs := W.point hj.cell h₁
  have hv := W.zone.valid
  obtain ⟨w,hw⟩ := hs.toBasic.fits
  have hu := ha.weak.trans hm
  have hp := (W.charge hj.cell).1.trans hu
  have hz := hs.toBasic.altitude hm ((Record.budget_small A C hj.cell.2 h₁).weak.trans hp)
  have ht := (real_solid (component f.toll_analytic j) (f.slotCharge_pos j).ne').trans hp
  have hd₁ := hs.factor hv hj.mem hw
  have hd₂ := hs.factor hv hj'.mem hw
  have mid : ∀ y ∈ Ioo j j', f.Live y → V.δ w (i y) = 0 ∧
      (f.spot C j 1).atPlane (C.G (i y)) ≲ₐ M := by
    intro y hy hl
    have hc := hj.cell.between hj'.cell (Ioo_subset_Icc_self hy) hl
    have hd := W.zone.group_gap A (le_refl _) (Nat.lt_succ_self _)
      (hj.cell.present W.bound) (hc.present W.bound) hy.1
      (fun z hz ha => hh z ⟨hz.1,hz.2.trans hy.2⟩ ha)
    have ht := W.zone.passive A (hc.present W.bound) (hh _ hy hl)
    have hw' : (f.spot C y 0).Fits w :=
      ⟨hd.radial.symm.size.trans hw.1,hd.lateral.symm.size.trans hw.2⟩
    have hb := (W.charge hc).1.trans hu
    refine ⟨(ht.kind_at h₀).zero hw',(hd.trace hs (W.point hc h₀).toBasic _).trans ?_⟩
    exact (ht.point _ h₀).passive_trace (ht.kind_at h₀) (ht.level _ h₀)
      (hd.symm.mass hu hm) hb ((ht.budget _ h₀).weak.trans hb)
  apply transport_of_gap hs hv he hj.cell.2 hj'.cell.2 hw hd₁.1 hd₂.1 hm hy hz ht _
    (fun y hy hl => (mid y hy hl).1)
  intro y hy hl
  rcases hy.1.eq_or_lt with rfl|hl₁
  · exact (hd₁.2.mul_right _).trans hu₁
  rcases hy.2.eq_or_lt with rfl|hl₂
  · exact (hd₂.2.mul_right _).trans hu₂
  obtain ⟨h₁,h₂⟩ := mid y ⟨hl₁,hl₂⟩ hl
  rwa [View.factor,h₁,pow_zero,one_mul]

lemma transport (hj : h.Play P g l r τ j) (hj' : h.Play P g l r τ' j')
    (he : j < j') (hh : Gap f P j j') (hm : (f.spot C j 1).mass ≲ₐ M)
    (hy : M ≲ₐ (f.spot C j 1).y) (hg : P.G (f.spot C j 1) ≲ₐ M) :
    f.Transported C j j' (C.unit (i j,τ) (f.spot C j 1))
      (C.unit (i j',τ') (f.spot C j 1)) M := by
  have hs := W.point hj.cell (right_mem_Icc.mpr zero_le_one)
  exact W.relative_transport A hj hj' he hh hm hy
    ((hs.scaled hj.mem).bound.trans hg) ((hs.scaled hj'.mem).bound.trans hg)

end Clear
end Node
end Hierarchy.Family

end STLC3
