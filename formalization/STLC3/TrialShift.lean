/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialJoin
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

structure Shifted (S : Spot) (L : ℕ) (Φ : Knobs → Space) where
  δ : Trial → Space
  analytic : AnalyticAt ℝ δ 0
  zero : δ 0 = 0
  base : ∀ᶠ s in tiny, δ (s,0) = 0
  face : ∀ᶠ k in 𝓝 (0:Knobs), δ (0,k) = Φ k

def shift (S : Spot) (L : ℕ) (s : ℝ) (v : Space) : Space :=
  (s^(orderAt S.x)*v.1,s^(orderAt S.y)*v.2.1,s^L*v.2.2)

lemma Fits.shift_eq (hw : S.Fits w) (s : ℝ) (v : Space) :
    S.shift L s v = w.D 0 L s v := by
  rw [shift,orderAt_eq hw.1,orderAt_eq hw.2]
  rfl

namespace Shifted
variable (U : S.Shifted L Φ)

def state (C : Lens V) (p : Trial) :=
  C.write (S.q p.1 + S.shift L p.1 (U.δ p))

lemma normalized (C : Lens V) (Z : S.Zoom w L) :
    ∀ᶠ p in trials, U.state C p = Lens.Model.world (w := w) (L := L) (C := C)
      (p.1,Z.q p.1 + U.δ p) := by
  filter_upwards [tendsto_fst.eventually Z.state] with p hp
  rw [state,Lens.Model.world,map_add,hp,Z.fits.shift_eq]

lemma small (C : Lens V) (h : S.Basic) :
    Tendsto (U.state C) trials (𝓝 0) := by
  have ht := trial_zero U.analytic U.zero
  have hs : Tendsto (@Prod.fst ℝ Knobs) trials (𝓝 0) := tiny_limit.comp tendsto_fst
  have hd : Tendsto (fun p : Trial => S.shift L p.1 (U.δ p)) trials (𝓝 0) := by
    have hc : Continuous (fun z : ℝ × Space => S.shift L z.1 z.2) := by unfold shift; fun_prop
    simpa [shift] using! (hc.tendsto (0,0)).comp (hs.prodMk_nhds ht)
  apply C.write_limit.comp
  simpa only [add_zero] using! (h.tends.comp tendsto_fst).add hd

lemma carry_link (C : Lens V) (he : S.q =ᶠ[tiny] D.q) :
    ∃ U' : D.Shifted L Φ, U.state C =ᶠ[trials] U'.state C := by
  have hx : S.x = D.x := along_eq.mpr (he.mono fun _ h => congrArg Prod.fst h)
  have hy : S.y = D.y := along_eq.mpr (he.mono fun _ h => congrArg (fun v : Space => v.2.1) h)
  refine ⟨⟨U.δ,U.analytic,U.zero,U.base,U.face⟩,?_⟩
  filter_upwards [tendsto_fst.eventually he] with p hp
  simp only [state,hp,shift,hx,hy]

end Shifted
end Spot
end FastSector

end STLC3
