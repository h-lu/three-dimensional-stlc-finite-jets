/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalFocus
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


open PlaneWeight
namespace Focus
variable {w : PlaneWeight} {L t : ℕ} {A : Focus C w 0 L}
    {U Z : ℝ × Space → Space} {d e : ℝ → ℝ}


structure Tracks (A : Focus C w 0 L) (i : Label m) (d : ℝ → ℝ) (U : ℝ × Space → Space) : Prop where
  smooth : AnalyticAt ℝ U 0
  time : AnalyticAt ℝ d 0
  pos : ∀ᶠ s in tiny, 0 < d s
  push : ∀ᶠ z in 𝓝 (0:ℝ × Space), w.D 0 L z.1 (U z) = d z.1 • C.vector i (A.site z)

lemma active (A : Focus C w 0 L) (D : C.Model w 0 L i) :
    A.Tracks i (fun s => s^(V.δ w i)) (A.field D) := by
  refine ⟨A.field_an D,analyticAt_id.fun_pow _,tiny_pos.mono fun _ hs => pow_pos hs _,?_⟩
  have ht := A.lift_an.continuousAt.tendsto
  rw [A.lift_zero] at ht
  exact ht.eventually (D.equation A.height)

lemma inactive (A : Focus C w 0 L) (hl : w.y ≤ L) (i : Label m) :
    ∃ U, A.Tracks i (fun s => s^L) U := by
  let E := C.vector i ∘ A.site
  have ha : AnalyticAt ℝ E 0 := (C.vector_an i).comp_of_eq A.site_an A.site_zero
  let U (z : ℝ × Space) : Space :=
    (z.1^(L-w.x)*(E z).1,z.1^(L-w.y)*(E z).2.1,(E z).2.2)
  refine ⟨U,?_,analyticAt_id.fun_pow _,tiny_pos.mono fun _ hs => pow_pos hs _,?_⟩
  · exact (((analytic_fst _).fun_pow _).fun_mul ((analytic_fst _).comp ha)).prod
      ((((analytic_fst _).fun_pow _).fun_mul ((analytic_fst _).comp ((analytic_snd _).comp ha))).prod
        ((analytic_snd _).comp ((analytic_snd _).comp ha)))
  filter_upwards with z
  simp only [D_full,U,← mul_assoc,← pow_add,Nat.add_sub_of_le hl,
    Nat.add_sub_of_le (w.sorted.trans hl)]
  rfl

lemma Tracks.local_map (h : A.Tracks i d U) :
    ∀ᶠ z in 𝓝 (0:ℝ × Space), Relates (fun x => A.site (z.1,x)) z.2
      (fun x => U (z.1,x)) (d z.1 • C.vector i) := by
  filter_upwards [A.site_an.eventually_analyticAt,h.push.eventually_nhds] with z ha hp
  have he : AnalyticAt ℝ (fun x => (z.1,x)) z.2 := analyticAt_const.prod analyticAt_id
  refine ⟨ha.comp_of_eq he rfl,?_⟩
  filter_upwards [he.continuousAt.eventually hp] with x hx
  rw [(A.derivative _ _).fderiv]
  exact hx

lemma Tracks.scale (h : A.Tracks i d U) : Rescaled tiny X (corner i) A.φ d U := by
  have ht := A.φ_an.continuousAt.tendsto
  rw [A.φ_zero] at ht
  refine ⟨Coupled.Tube.box_pack h.smooth,ht.comp Coupled.Tube.box_zero,
    ⟨_,h.time.continuousAt.tendsto.comp tiny_limit⟩,?_⟩
  apply Eventually.filter_mono (show box tiny Space ≤ 𝓝 0 from Coupled.Tube.box_zero)
  filter_upwards [h.local_map,A.site_limit.eventually C.write_an.eventually_analyticAt,
    A.site_limit.eventually (C.relates_write i).eq.eventually_nhds] with z hh ha he
  have hu : Relates C.write (A.site z) (C.vector i) (X.vertex i) := ⟨ha,he⟩
  exact hh.comp (hu.smul _)

end Focus
end FastSector

end STLC3
