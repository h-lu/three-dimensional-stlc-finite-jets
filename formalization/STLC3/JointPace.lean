/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GuideGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {w : (α × β) × ℝ → ℝ}


lemma divided (h : CommonForm U V w) (a : α × β → ℝ) :
    CommonForm U V (fun z => w z / a z.1) := by
  simp only [div_eq_mul_inv]
  exact h.mul (CommonForm.scalar _ _ ℝ (fun i => (a i)⁻¹))

structure Tracing (V : Ultrafilter β) (T : β → Track) (v u : β × ℝ → ℝ) : Prop
    extends VPath V T v where
  time : Pack V u
  initial : ∀ᶠ i in V, u (i,0) = 0
  motion : ∀ᶠ z in box V ℝ, HasDerivAt (fun s => u (z.1,s)) (pace T v (z.1,u z)) z.2

def follow {E : Type} (f : β × ℝ → E) (u : β × ℝ → ℝ) (z : β × ℝ) := f (z.1,u z)

def profile (T : β → Track) (v u : β × ℝ → ℝ) (z : β × ℝ) :=
  follow (coeff T v) u z / L₀ T z.1

lemma Tracing.limit {v u : β × ℝ → ℝ} (P : Tracing V T v u) :
    Tendsto (fun z => (z.1,u z)) (box V ℝ) (box V ℝ) :=
  tendsto_fst.prodMk (pack_input P.time P.initial)

namespace Joint
variable (J : Joint U V Y) (h : ∀ᶠ i in U, Thin V (sectionAt Y i))
include J h

lemma representations (hw : CommonForm U V w) (hs : SmallArg U V w) :
    CommonForm U V (pace Y w) ∧ CommonForm U V (coeff Y w) := by
  have ht : CommonForm U V (paramTime Y) :=
    (CommonForm.scalar U V ℝ (fun j => (Y j).F)).mul (CommonForm.coord _ _)
  have hz : SmallArg U V (paramTime Y) :=
    ⟨h.mono fun _ hi => hi.F_pack.2,Eventually.of_forall fun _ => mul_zero _⟩
  have hc := J.position.comp_pair ht hw hz hs
  have hf := J.clock.comp_pair ht hw hz hs
  have ha := J.speed.comp_pair ht hw hz hs
  have hp : CommonForm U V (pace Y w) := divided hf (fun j => (Y j).F)
  exact ⟨hp,(hc.dot.mul hp).sub ha⟩

lemma trace : ∃ w u : (α × β) × ℝ → ℝ, CommonForm U V (profile Y w u) ∧
    ∀ᶠ i in U, Tracing V (sectionAt Y i) (fibre w i) (fibre u i) := by
  obtain ⟨w,hw,hs,hp⟩ := J.solve (h.mono fun _ hi => hi.toStrip)
  obtain ⟨hf,hc⟩ := J.representations h hw hs
  have hv : CommonForm U V (fun z : (α × β) × Pair => z.2.2) :=
    CommonForm.of_bulk (bulk (pack_snd _ ℝ ℝ))
  have hg : SmallArg U V (fun z : (α × β) × Pair => z.2.2) :=
    SmallArg.of_pack (Eventually.of_forall fun _ => pack_snd V ℝ ℝ)
      (Eventually.of_forall fun _ => rfl)
  let G := fun z : (α × β) × Pair => pace Y w (z.1,z.2.2)
  have hb : CurveBound U V G := by
    apply CurveBound.from_pack
    filter_upwards [h,hp] with i hi hpi
    exact pack_comp (hpi.clock_ratio hi).1 (pack_snd V ℝ ℝ)
      (pack_input (pack_snd V ℝ ℝ) (Eventually.of_forall fun _ => rfl))
  obtain ⟨u,hu,hs',ht,hm⟩ := (hf.comp hv hg).solution hb
  refine ⟨w,u,divided (hc.comp hu hs') (L₀ Y),?_⟩
  unfold OnCurves at hm
  filter_upwards [hp,ht,tower_iff.mp hs'.2,hm] with i hpi hti h₀ hmi
  exact ⟨hpi,hti,h₀,hmi⟩

end Joint
end Comparison
end STLC3
