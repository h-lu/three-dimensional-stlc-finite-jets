/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GroupWord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hierarchy.Family
open Times Param Hinge Visit Tame.Preparation
variable {B D n m : ℕ} {F : Frame} {i : Fin n → Label m} {X Y : System m}
    {K : ℝ} {b : ℝ≥0} {P : Depot X} {Q : Depot Y} {c : ℝ}
    {α μ : ℝ} {R : System.Move} {d k₀ : ℕ}
    {f : Family B D F i X univ K} {j k l : Fin n}

open Transport Scale

variable {κ : Type} {N : ℕ} {r : Fin n}
  {x y : Fin N} {D₀ : ℝ → ℝ}


namespace GroupWord
variable (G : GroupWord f κ N) {u : ℝ → ℝ} {e : κ}
open FlowWord Tame Tame.Radius Tame.OnStrip
open Turn
variable {J : State → Projector}


lemma fraction_inside (x : Fin N) (hu : Inside u) :
    ∀ᶠ s in tiny, u s*f.dur s (G.idx x) ∈ Icc 0 (f.dur s (G.idx x)) := by
  filter_upwards [hu,(f.live_pos (G.live x)).filter_mono tiny_le] with s hs hp
  exact ⟨mul_nonneg hs.1 hp.le,mul_le_of_le_one_left hp.le hs.2⟩

/-- The derivative is taken with the current fraction fixed. Its shear
in the direction of the letter vanishes from every projected area. -/
lemma tangent (j : Fin n) (hu : Inside u) :
    ∀ᶠ s in tiny, ∃ a : ℝ, (f.segment j).tangentAt (s,u s) =
      s • fderiv ℝ (f.strip j) (f.elapsed j (s,u s)) (1,0) +
      a • X.vertex (i j) ((f.segment j).q (s,u s)) := by
  obtain ⟨v,_,ht⟩ := fraction_limit hu
  have hl := tiny_limit.prodMk_nhds ht
  have he := (f.elapsed_analytic j v).continuousAt.tendsto
  rw [f.elapsed_zero] at he
  filter_upwards [hl.eventually (f.elapsed_analytic j v).eventually_analyticAt,
    (he.comp hl).eventually (f.strip_analytic j).eventually_analyticAt,
    (he.comp hl).eventually (f.strip_second j)] with s hs ha hb
  let z := (s,u s)
  let y := fderiv ℝ (f.elapsed j) z (s,0)
  have hy : y.1 = s := by
    have hd := (hasFDerivAt_fst (𝕜 := ℝ)).comp z hs.differentiableAt.hasFDerivAt
    have heq := hd.unique (hasFDerivAt_fst (𝕜 := ℝ))
    exact DFunLike.congr_fun heq (s,0)
  have hd : (f.segment j).tangentAt z = fderiv ℝ (f.strip j) (f.elapsed j z) y :=
    DFunLike.congr_fun (ha.differentiableAt.hasFDerivAt.comp z
      hs.differentiableAt.hasFDerivAt).fderiv (s,0)
  change fderiv ℝ (f.strip j) (f.elapsed j z) (0,1) = _ at hb
  refine ⟨y.2,?_⟩
  rw [hd]
  conv =>
    lhs
    arg 2
    rw [show y = s • ((1:ℝ),(0:ℝ)) + y.2 • ((0:ℝ),(1:ℝ)) by ext <;> simp [hy]]
  rw [map_add,map_smul,map_smul,hb]
  rfl

lemma area_eq (x : Fin N) (hu : Inside u) (J : State → Projector) :
    ∀ᶠ s in tiny, let A := G.raw.q x u s
      Turn.det (J A (G.raw.J x u s)) (J A (G.raw.Y (G.l x) A)) =
        s*f.sweep (G.idx x) J (f.elapsed (G.idx x) (s,u s)) := by
  filter_upwards [tangent (f := f) (G.idx x) hu] with s hs
  obtain ⟨a,ha⟩ := hs
  simp only [raw,FlowWord.J,FlowWord.q,← G.tag,ha,map_add,map_smul,Turn.shear]
  rfl

lemma det_eq (x : Fin N) (hu : Inside u) :
    G.raw.det x u (G.raw.Y (G.l x)) =
      along tiny (fun s => s*f.sweep (G.idx x) (fun _ => F.P) (f.elapsed (G.idx x) (s,u s))) :=
  along_eq.mpr (G.area_eq x hu (fun _ => F.P))

end GroupWord
end Hierarchy.Family
end STLC3
