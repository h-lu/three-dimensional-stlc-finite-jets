/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialPass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

variable {Φ Ψ : Knobs → Space}
namespace Clear
variable (W : h.Clear P g l r) (A : f.Scene b α μ R k)
include W A

lemma pass_gap (hn : C.ε < 0)
    (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : Jump f P j j')
    (hs : (f.spot C j 1).Holding (grain^L)) (hy : grain^L ≲ₐ (f.spot C j 1).y) :
    f.Passes C L j j' Φ Φ := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  rcases (W.cross A hj hj' he).2 with ha|ha
  · exact Passes.empty ha (W.point hj h₁).toBasic
  have ht := ha.weak.trans hs.bound
  refine live_chain (fun u v => (f.spot C u 1).Holding (grain^L) → f.Passes C L u v Φ Φ)
    hj.2 hj'.2 he.lt ?_ ?_ hs
  · intro u v hu _ h₁' h₂ huv hg _
    exact Passes.empty ⟨huv,h₁',h₂,hg⟩ (W.point (hj.between hj' hu h₁') h₁).toBasic
  intro u w v hu hv hu' hw _ hw' h₁' h₂ hs'
  have he' : w ∈ Ioo j j' := ⟨hu.1.trans_lt hw'.1,hw'.2.trans_le hv.2⟩
  have hc := hj.between hj' (Ioo_subset_Icc_self he') hw
  have hp := W.zone.passive A (hc.present W.bound) (he.gap _ he' hw)
  have hu₀ := hj.between hj' hu hu'
  have hb := (W.carry_gap A hu₀ hc hw'.1
    (fun d hd => he.gap d ⟨hu.1.trans_lt hd.1,hd.2.trans he'.2⟩) ht hs').finish
  have hm := (W.charge hc).1.trans ht
  have hf := (hp.carry h₀ h₁ hb hm).finish
  have hy' := hy.trans ((W.follows hj hc he'.1 h₁ h₀).dy hn).weak
  obtain ⟨w₁,hf₁⟩ := (W.point hc h₀).toBasic.fits
  obtain ⟨Z⟩ := (W.point hc h₀).toBasic.zoom hf₁ hy' hb.level
  exact (h₁' hs').join (Retime.passive hp (W.point hc h₀) Z hb hm)
    (h₂ hf) hw hw' (W.point hu₀ h₁).toBasic

end Clear
end Node
end Hierarchy.Family

end STLC3
