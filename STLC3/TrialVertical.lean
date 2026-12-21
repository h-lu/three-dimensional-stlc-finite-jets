/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TrialExtension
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

open PolynomialFlow
variable {J : Individual C i}

namespace Zoom
variable (Z : S.Zoom w L)

include Z
lemma extension (hn : C.ε < 0) (h : S.Charged P i false T)
    (hj : J.Leads S) (hg : J.amount S ≲ₐ grain^L) (hz : S.z ≲ₐ grain^L) :
    Nonempty (S.Extension L J) := by
  obtain ⟨A,c,hA,he⟩ := Z.vertical hn h hj hg hz
  have hd := (h.lateral h.member).duration h.toBasic Z.fits
  obtain ⟨B,hB⟩ := hA.global hd (Z.q 0) 0
  have ha := Z.advance_an hB.smooth C i
  have ht : Tendsto (fun p : Space × ℝ => (Z.q 0 + p.1,Z.step C i*p.2))
      (𝓝 0) (𝓝 (Z.q 0,0)) := by
    simpa using (continuousAt_fst (p := (0:Space × ℝ))).tendsto.const_add (Z.q 0)
      |>.prodMk_nhds (continuousAt_snd.tendsto.const_mul (Z.step C i))
  have hu : ∀ᶠ p in 𝓝 (0:Space × ℝ), Z.advance B C i ((0,p.1),p.2) =
      rise (V.height i) J.key.1 J.key.2 (C.side i (V.height i)) c (Z.step C i*p.2)
        (Z.q 0+p.1) - Z.q 0 := by
    filter_upwards [ht.eventually hB.face] with p hp
    exact congrArg (· - Z.q 0) hp
  have hf : AtScale S.y (grain^(orderAt S.y)) (Z.q 0).2.1 := by
    rw [orderAt_eq Z.fits.2]
    exact Z.scaled_y
  have hw := h.factor h.valid h.member Z.fits
  refine ⟨⟨_,hd,_,Z.duration hn h,hw.2,_,Z.yp h.toBasic,hf,_,he,_,ha,
    ?_,?_,?_,?_,Z.advance_flow hB.exact⟩⟩
  · simp [advance,hB.value,rise_start]
  · have hh := Z.depart (D := S) (C := C) (i := i) (α := fun _ => 0) (by
      filter_upwards [(C.write_limit.comp h.toBasic.tends).eventually X.evolve_zero_time]
        with s hs
      exact hs _) h.toBasic hB.smooth hB.exact (t := fun _ => 0) analyticAt_const rfl
        (Eventually.of_forall fun _ => mul_zero _)
    filter_upwards [Z.state,hh,tiny_pos] with s hs hu hp
    simp only [advance,add_zero,mul_zero]
    exact sub_eq_zero.mpr (w.D_injective 0 L hp.ne' (hu.trans hs.symm))
  · filter_upwards [hu] with p hp
    rw [hp]
    simp [rise]
  filter_upwards [hu] with p hp v u hv
  have hc := mul_ne_zero (side_pos hn h.valid h.member).ne'
    (pow_ne_zero (V.height i) (Z.xp h.toBasic).ne')
  rw [hp,hv]
  exact profile _ _ _ _ _ _ _ _ _ hc (div_mul_cancel₀ _ hc)

end Zoom
end Spot
end FastSector

end STLC3
