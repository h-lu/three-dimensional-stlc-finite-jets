/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxWord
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

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}

lemma raw_limit (x : Fin N) (hu : Inside u) :
    Tendsto (G.raw.q x u) (tiny : Filter ℝ) (𝓝 0) := (G.on x hu).state

lemma box_limit (x : Fin N) (hu : Inside u) :
    Tendsto ((G.inBox V).q x u) (tiny : Filter ℝ) (𝓝 0) := by
  have h := V.box.coordinates.toChart.continuousAt.tendsto
  rw [V.box.χ_zero] at h
  exact h.comp (G.raw_limit x hu)

lemma box_pay (x : Fin N) (hu : Inside u) (d : κ) :
    (G.inBox V).pay x u ((G.inBox V).Y d) = G.raw.pay x u (G.raw.Y d) := by
  apply along_eq.mpr
  have ht := G.raw_limit x hu
  filter_upwards [ht.eventually V.box.coordinates.near,
    ht.eventually (V.box.relates (G.letter d)).eq.eventually_nhds] with s hc hr
  have he : Relates V.box.χ (G.raw.q x u s) (X.vertex (G.letter d)) (V.box.field (G.letter d)) :=
    ⟨hc.toChart,hr⟩
  change ((1:ℝ) • ((G.raw.p x u s).comp (fderiv ℝ V.box.ψ (V.box.χ (G.raw.q x u s)))))
    (V.box.field (G.letter d) (V.box.χ (G.raw.q x u s))) = _
  rw [one_smul,hc.pair he]
  rfl

lemma box_toll (x : Fin N) (hu : Inside u) :
    (G.inBox V).pay x u ((G.inBox V).Y (G.l x)) = -f.slotCharge (G.idx x) :=
  (G.box_pay V x hu _).trans (G.pay x hu)

lemma box_tangent (x : Fin N) (hu : Inside u) :
    ∀ᶠ s in tiny, (G.inBox V).J x u s =
      fderiv ℝ V.box.χ (G.raw.q x u s) (G.raw.J x u s) := by
  filter_upwards [(G.raw_limit x hu).eventually V.box.coordinates.near,hu,
    (f.segment_solves _ (G.live x)).filter_mono tiny_le] with s hc hs he
  exact Sheet.state_deriv (d := 1) (c := 1) hc (he _ hs).state _

lemma box_charge (x : Fin N) (hu : Inside u) :
    (G.inBox V).pJ x u = G.raw.pJ x u := by
  apply along_eq.mpr
  filter_upwards [G.box_tangent V x hu,
    (G.raw_limit x hu).eventually V.box.coordinates.near] with s he hc
  rw [he]
  change ((1:ℝ) • (G.raw.p x u s).comp (fderiv ℝ V.box.ψ (V.box.χ (G.raw.q x u s))))
    (fderiv ℝ V.box.χ (G.raw.q x u s) _) = _
  rw [one_smul,ContinuousLinearMap.comp_apply,hc.cancel]

def area (x : Fin N) (u : ℝ → ℝ) :=
  (G.inBox V).det x u ((G.inBox V).Y (G.l x))

/-- The time shear from holding a fraction fixed drops out of the area.
The projected sweep here uses the increasing flow time, before reflections. -/
lemma box_area (x : Fin N) (hu : Inside u) :
    G.area V x u = along tiny (fun s =>
      s * f.sweep (G.idx x) (fderiv ℝ V.box.π) (s,G.time x u s)) := by
  apply along_eq.mpr
  have ht := G.raw_limit x hu
  filter_upwards [G.area_eq x hu (fderiv ℝ V.box.π),G.box_tangent V x hu,
    ht.eventually V.box.projected_deriv,ht.eventually (V.box.relates (G.letter (G.l x))).eq]
    with s he hj hp hv
  change Transport.area F ((G.inBox V).J x u s)
    (V.box.field (G.letter (G.l x)) (V.box.χ (G.raw.q x u s))) = _
  rw [hj,← hv]
  change Turn.det (F.P (fderiv ℝ V.box.χ (G.raw.q x u s) _))
      (F.P (fderiv ℝ V.box.χ (G.raw.q x u s) _)) = _
  rw [hp,hp]
  exact he

lemma box_sign (A : f.Scene b α μ R k) (hc : f.Common) :
    ∃ σ : ℝ, ∀ x u, Inside u → 0 < scalar tiny σ * G.area V x u := by
  obtain ⟨σ,_,hs⟩ := hc
  refine ⟨σ*Turn.area F (fderiv ℝ V.box.π 0),fun x u hu => ?_⟩
  rw [G.box_area V x hu,← along_const,← along_mul,along_pos,← hs _ (G.live x)]
  filter_upwards [G.on x hu,tiny_pos,
    (A.sign_projection (G.live x) V.box.analytic V.box.vertical V.box.area).filter_mono tiny_le]
    with s he hp ht
  rw [mul_left_comm]
  exact mul_pos hp (ht _ he)

end GroupWord
end Hierarchy.Family

end STLC3
