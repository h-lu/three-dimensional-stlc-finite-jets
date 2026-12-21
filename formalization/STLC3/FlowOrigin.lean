/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassageEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace LocalODE
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedSpace ℝ P] in
lemma zero_speed {b : P} {R : P × ℝ → E}
    (h : ∀ᶠ z in 𝓝 (b,(0:ℝ)), HasDerivAt (fun t => R (z.1,t)) 0 z.2) :
    ∀ᶠ z in 𝓝 (b,(0:ℝ)), R z = R (z.1,0) := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp h
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r,hr,?_⟩
  rintro ⟨p,t⟩ ht
  rw [Prod.dist_eq,max_lt_iff] at ht
  have hd (s : ℝ) (hs : s ∈ ball (0:ℝ) r) :
      HasDerivAt (fun u => R (p,u)) 0 s :=
    he (y := (p,s)) (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨ht.1,hs⟩)
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht.2 (mem_ball_self hr)

lemma with_state [CompleteSpace E] [CompleteSpace P] {b : P} {q : E}
    {G : P × E → E} (hG : AnalyticAt ℝ G (b,q)) :
    ∃ R : (P × E) × ℝ → E, AnalyticAt ℝ R ((b,q),0) ∧
      (∀ᶠ y in 𝓝 (b,q), R (y,0) = y.2) ∧
      ∀ᶠ z in 𝓝 ((b,q),(0:ℝ)), HasDerivAt (fun t => R (z.1,t))
        (G (z.1.1,R z)) z.2 := by
  let H := fun z : (P × E) × ℝ × E => G (z.1.1,z.1.2+z.2.2)
  have ha : AnalyticAt ℝ H ((b,q),0) := by
    apply hG.comp_of_eq (((analytic_fst _).comp (analytic_fst _)).prod
      (((analytic_snd _).comp (analytic_fst _)).fun_add ((analytic_snd _).comp (analytic_snd _))))
    simp
  obtain ⟨R,hR,h₀,hd⟩ := parameters ha
  refine ⟨fun z => z.1.2 + R z,((analytic_snd _).comp (analytic_fst _)).fun_add hR,?_,?_⟩
  · filter_upwards [h₀] with p hp
    rw [hp,add_zero]
  filter_upwards [hd] with z hz
  exact hz.const_add _

end LocalODE

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}

abbrev BoxTime := (ℝ × Space) × ℝ

def world (z : ℝ × Space) := C.write (w.D 0 L z.1 z.2)

lemma world_zero (hL : 0 < L) (p : Space) : world (w := w) (L := L) (C := C) (0,p) = 0 := by
  rw [world,PlaneWeight.D_eq,w.zoom_zero hL (.inl rfl),C.write_zero]

lemma world_small (hL : 0 < L) (p : Space) :
    Tendsto (world (w := w) (L := L) (C := C)) (𝓝 (0,p)) (𝓝 0) := by
  apply C.write_limit.comp
  simp_rw [D_eq]
  simpa only [w.zoom_zero hL (show Ground 0 p from .inl rfl)] using
    (w.zoom_an 0 L (0,p)).continuousAt.tendsto

end Lens.Model
end FastSector

end STLC3
