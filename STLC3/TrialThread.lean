/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialGap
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

namespace Passage
variable (W : h.Passage P g l r x j j' z) (A : f.Scene b α μ R k)
    {J : Individual C (i x)} {L₀ : Individual C (i z)}
include W

variable {Φ Ψ : Knobs → Space}
    (ht : f.slotCharge x*(f.spot C x 1).x ≪ₐ grain^L)
    (hy : grain^L ≲ₐ (f.spot C x 1).y)
include A ht hy

lemma reset_step (hu : h.Play P g l r true y) (he : j ≤ y)
    (hs : (f.spot C y 0).Holding (grain^L))
    {r₀ : Knobs → ℝ} (hr : AnalyticAt ℝ r₀ 0) (hz : r₀ 0 = 0) :
    f.Executes C L y Φ (fun v => (r₀ v,(Φ v).2)) ∧ (f.spot C y 1).Holding (grain^L) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hh := W.phase A hu.cell hu.mem
  have hf := W.fee ht hu.cell (W.complete.before.trans_le he) h₀
  have hw := hy.trans ((W.follows W.left.cell hu.cell
    (W.complete.before.trans_le he) h₁ h₀).dy W.neg).weak
  obtain ⟨w,hfit⟩ := (hh.basic _ h₀).fits
  obtain ⟨Z⟩ := (hh.basic _ h₀).zoom hfit hw hs.level
  obtain ⟨J,hJ⟩ := W.term (i y)
  exact ⟨fun U => Retime.horizontal W.neg hh Z (hJ.point W.bound hu.cell h₀) hs hf U hr hz,
    (hh.narrow W.neg (hJ _ (hu.cell.present W.bound)) hs hf h₁).finish⟩

lemma reset_path (he : j < j') (hf : AnalyticAt ℝ (fun v => (Φ v).1) 0)
    (hz : (Φ 0).1 = 0) (hs : (f.spot C j 1).Holding (grain^L)) :
    f.Passes C L j j' Φ Φ ∧ (f.spot C j' 0).Holding (grain^L) := by
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine W.complete.path.chain (fun u v => (f.spot C u 1).Holding (grain^L) →
    f.Passes C L u v Φ Φ ∧ (f.spot C v 0).Holding (grain^L)) he ?_ ?_ hs
  · intro u v hu _ hp hq he hh hs
    have hm : Jump f P u v := ⟨he,hp.active,hq.active,hh⟩
    have hw := hy.trans ((W.follows W.left.cell hp.cell
      (W.complete.before.trans_le hu.1) h₁ h₁).dy W.neg).weak
    exact ⟨W.pass_gap A W.neg hp.cell hq.cell hm hs hw,
      (W.toClear.carry A hp.cell hq.cell hm hs).finish⟩
  intro u w v hu _ hw hp hq _ ha hb hs'
  obtain ⟨hl,hh⟩ := ha hs'
  obtain ⟨hj,hk⟩ := W.reset_step A ht hy (Φ := Φ) hq (hu.1.trans hw.1.le) hh hf hz
  obtain ⟨hr,hs''⟩ := hb hk
  exact ⟨hl.join hj hr hq.cell.2 hw (W.point hp.cell h₁).toBasic,hs''⟩

end Passage
end Node
end Hierarchy.Family

end STLC3
