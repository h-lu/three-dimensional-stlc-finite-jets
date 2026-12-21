/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ConstantHeight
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

namespace Clear
variable (W : h.Clear P g l r)
variable (A : f.Scene b α μ R k)
include W A

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hp : P.key ≠ 0) {x z : Fin n} {σ : ℝ}
variable (U : h.Free P g l r)
include U

include hp in
lemma same_lateral (hz : P.a = 0) (hj : h.Centered P g l r false j)
    (hj' : h.Centered P g l r false j') (he : j ≤ j') (hs : h.Selected j') :
    P.B (i j) = P.B (i j') := by
  rcases he.eq_or_lt with rfl|he
  · rfl
  have hr := W.selected_start A D₀ ha hk hn hp U hj' hs
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  refine role_chain (τ := true) hj.toPlay hj'.toPlay (fun u v => P.B (i u) = P.B (i v))
    he ?_ (fun _ _ _ _ _ _ _ _ _ hu hv => hu.trans hv)
  intro u v hu hv hu' hv' hl hh
  apply W.through_horizontal A D₀ ha hk hn hp U hz
    (hj.within hj' hu' hu) (hj.within hj' hv' hv) hl hh
  rcases hv.2.eq_or_lt with rfl|hv
  · exact hr
  have h := W.follows hv'.cell hj'.cell hv h₀ h₀
  exact ((h.sx hn).weak.mul_left _).trans (hr.trans
    (P.falling (W.point hj'.cell h₀).toBasic (W.point hv'.cell h₀).toBasic hz.le
      (h.sx hn).weak (h.sy hn).weak))

variable (hw : C.Room K P.spread)
include hp hw

theorem free_impossible (hs : l+3 ≤ r) : False := by
  obtain ⟨d,hd,hne⟩ := ha.exists_lateral W.zone.valid hp
  obtain ⟨j,hj,rfl,hsj⟩ := W.selected hd hs
  obtain ⟨x,u,v,z,J,hju⟩ := hj.complete
  have he := J.path.piece (left_mem_Icc.mpr J.path.order) hju hju.1 J.path.start hj.toPlay
  have hb := W.same_starts A D₀ ha hk hn hp U J.start hj he
    (W.selected_start A D₀ ha hk hn hp U hj hsj)
  have ht := W.free_torque A D₀ ha hk hn hp U hw J
  rw [hb] at ht
  have hz : P.a = 0 := by exact_mod_cast ((mul_eq_zero.mp ht).resolve_right hne)
  obtain ⟨y,hy,hy',hsy⟩ := W.selected W.zone.valid.carrier hs
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hc := P.B_carrier W.zone.valid.ready
    ((W.point hj.cell h₀).lateral W.zone.valid.carrier).1 hz
  apply hne
  rw [← hy'] at hc
  apply Eq.trans _ hc
  rcases le_total j y with h|h
  · exact W.same_lateral A D₀ ha hk hn hp U hz hj hy h hsy
  exact (W.same_lateral A D₀ ha hk hn hp U hz hy hj h hsj).symm

omit U in
theorem outward_impossible (hs : l+eventSpace m 3 ≤ r) : False := by
  obtain ⟨c,hc,hf⟩ := W.event_free A D₀ ha hk hn hp hs
  exact hc.free_impossible A D₀ ha hk hn hp hf hw le_rfl

end Clear
end Node
end Hierarchy.Family

end STLC3
