/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubeRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

namespace Tube
variable {G : Tube B} {C : Graph G}

open Tame.Preparation
variable (P : Model F X B.cube v) (U : Sample C)

open Comparison.Duo
variable {z₀ : Box} {r₀ ζ M : ℝ}

lemma Columns.move (h : G.Columns z₀) :
    fderiv ℝ (G.map z₀.1) z₀.2 moveCol = G.E z₀ := by
  simp [h.formula,combine,moveCol]

lemma Columns.time (h : G.Columns z₀) :
    fderiv ℝ (G.map z₀.1) z₀.2 clockCol = G.T z₀ := by
  simp [h.formula,combine,clockCol]

lemma Columns.up (h : G.Columns z₀) :
    fderiv ℝ (G.map z₀.1) z₀.2 heightCol = G.Z z₀ := by
  simp [h.formula,combine,heightCol]

structure Matches (z : Box) : Prop where
  columns : G.Columns z
  second : fderiv ℝ (G.map z.1) z.2
    ((P.value (U.trial.p z.1,z.2)).2.1,(P.value (U.trial.p z.1,z.2)).2.2,
      (P.value (U.trial.p z.1,z.2)).1) = X.velocity v (G.map z.1 z.2)

lemma matches_at (ho : Ordered B D) :
    ∀ᶠ z in 𝓝 (0:Box), 0 < z.1 → Matches P U z := by
  obtain ⟨_,_,he⟩ := G.representation ho
  filter_upwards [he,G.columns,field_eq P U] with z h hc hf hz
  refine ⟨hc,?_⟩
  rw [hc.formula,hf]
  exact solve (h hz).1 _

def duo (X : System m) (hu : InCube u) (hv : InCube v)
    (h₁ : X.velocity u 0 = 0) (h₂ : X.velocity v 0 = 0) : Comparison.Duo X :=
  ⟨u,v,hu,hv,false,fun _ => h₁,h₂⟩

structure Near (r ζ M : ℝ) (z : Box) : Prop where
  matchesAt : Matches P U z
  small : ‖G.map z.1 z.2‖ < r
  time : ‖G.K G.j z‖ ≤ M
  up : ‖G.K (F.point 0 1) z-F.point 0 1‖ ≤ ζ

lemma near (ho : Ordered B D) (hr : 0 < r₀) (hζ : 0 < ζ) :
    ∀ᶠ z in 𝓝 (0:Box), 0 < z.1 → Near P U r₀ ζ (‖G.j‖+1) z := by
  have ht := G.map_an.continuousAt.tendsto.norm
  have hu := (G.K_an G.j).continuousAt.tendsto.norm
  have hv := ((G.K_an (F.point 0 1)).continuousAt.tendsto.sub_const (F.point 0 1)).norm
  simp only [Function.uncurry,Prod.fst_zero,Prod.snd_zero,G.map_zero,G.K_zero,sub_self,norm_zero] at ht hu hv
  filter_upwards [matches_at P U ho,ht.eventually_lt_const hr,
    hu.eventually_le_const (lt_add_one _),hv.eventually_le_const hζ]
    with z h hi hj hk hz
  exact ⟨h hz,hi,hj,hk⟩

lemma chart_at {p₀ : Pair} (D : Leg S X v) (hs : 0 < s) (hm : 1 ≤ M)
    (h : Near P U r₀ ζ M (s,point (row P U s) p₀)) :
    ChartAt (duo X B.cube D.cube B.rest D.rest) (G.map s) (row P U s)
      (F.point 0 1) M 1 (s^B.l) ζ p₀ := by
  have hc := h.matchesAt.columns
  have hn := pow_nonneg hs.le B.l
  refine ⟨hc.existsAt,?_,h.matchesAt.second,?_,?_,?_⟩
  · rw [one_smul]
    exact hc.move
  · refine (congrArg norm hc.time).le.trans ?_
    unfold T
    rw [norm_smul,Real.norm_of_nonneg hn,mul_comm]
    exact mul_le_mul_of_nonneg_right h.time hn
  · have h₀ : fderiv ℝ (G.map s) (point (row P U s) p₀) heightCol =
        s^B.l • G.K (F.point 0 1) (s,point (row P U s) p₀) := hc.up
    rw [h₀,← smul_sub,norm_smul,Real.norm_of_nonneg hn,mul_comm]
    exact mul_le_mul_of_nonneg_right h.up hn
  change 1 ≤ M*1
  rwa [mul_one]

theorem embedding (ho : Ordered B D) :
    Embeds tiny (duo X B.cube D.cube B.rest D.rest) G.map (row P U)
      (F.point 0 1) (fun _ => 1) (fun s => s^B.l) := by
  intro r ζ hr hζ
  have he : ∀ᶠ z in box tiny Space, Near P U r ζ (‖G.j‖+1) (place P U z) := by
    filter_upwards [(place_tends P U).eventually (near P U ho hr hζ),
      tendsto_fst.eventually tiny_pos] with z h hz
    exact h hz
  obtain ⟨δ,hδ,hd⟩ := Comparison.zone_of_box (W := row P U)
    (P := fun s w => Near P U r ζ (‖G.j‖+1) (s,w)) he
  have hm : 1 ≤ ‖G.j‖+1 := le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨δ,‖G.j‖+1,hδ,by positivity,?_⟩
  filter_upwards [hd,tiny_pos] with s h hs
  exact ⟨by positivity,zero_le_one,pow_pos hs _,fun p hp => (h p hp).small,
    fun p hp => chart_at P U D hs hm (h p hp)⟩

end Tube
end Coupled
end STLC3
