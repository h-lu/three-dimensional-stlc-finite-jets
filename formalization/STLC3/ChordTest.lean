/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.StepSecant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

variable {L : Axis}


open Tame.Radius
variable {f : ℝ → ℝ} {g : Displacement} {S : Shape f}

variable {s r b' : ℝ}


open Study
variable {A : Study} {H : Study.ContactSequence A} {n k : ℕ}

open Study.ContactSequence

variable {C R ε η δ b₀ : ℝ} {M : Move}

variable {γ c σ τ D : ℝ} {d : ℕ} {B : X.Region} {P : Axis}

variable {κ Δ α β μ l₀ ρ : ℝ}

lemma row_ray (hd : A.dir = direction a) (b c x z : ℝ) :
    row A.frame a b c (A.atRay x z) = z - b*x := by
  rw [atRay,hd]
  exact row_graph A.frame a b c (fun _ => z) x

lemma graph_atRay (hd : A.dir = direction a) :
    graph A.frame a f r = A.atRay r (f r) := by rw [atRay,hd]; rfl

lemma ShortChord.drop (hh : ShortChord A r Δ α β γ d x z y t)
    (hd : A.dir = direction a) (c : ℝ) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧
      row A.frame a (β+σ*γ*r^d) c (A.atRay y t - A.atRay x z) ≤
      -(γ/2)*(r^d*r)*Δ := by
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, |σ| ≤ 1 ∧ σ*(y-x) = Δ*r := by
    rw [← hh.distance]
    rcases le_total 0 (y-x) with h|h
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩
  refine ⟨σ,hσ,?_⟩
  rw [map_sub,row_ray hd,row_ray hd]
  linarith only [(abs_le.mp hh.slope).2,congrArg (fun z => γ*r^d*z) he]

lemma ShortChord.no_route (hh : ShortChord A r Δ (f r) (deriv f r) γ d x z y t)
    (hd : A.dir = direction a) (hr : 0 < r) (hΔ : 0 < Δ) (hl : Δ ≤ r^(d+2))
    (hs : Supported X A.frame a R γ C d f r) (hR : 0 ≤ R) (hC : 0 < C)
    (hb : ‖graph A.frame a f r‖+r^d*r < B.r)
    (hk : (C+(‖A.frame.Z‖+1)*B.K)*κ < γ/2)
    (he : (narrowCost A + R + B.M)*r ≤ 1)
    (hx : X.Route A.frame.Z R (A.atRay x z) (A.atRay y t) τ D 0)
    (hu : τ+D ≤ κ*Δ) (hv : κ ≤ 1) : False := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨σ,hσ,hw⟩ := hh.drop hd c
  have ht := hx.time_nonneg
  have hm := hx.mass_nonneg
  have hj := hu.trans ((mul_le_of_le_one_left hΔ.le hv).trans hl)
  have hh' := hh.near
  rw [← graph_atRay hd] at hh'
  have hg : ‖A.atRay x z - graph A.frame a f r‖+R*D+B.M*τ ≤ r^d*r := by
    have ha := mul_le_mul_of_nonneg_left (show D ≤ r^(d+2) by linarith only [hj,ht]) hR
    have hb' := mul_le_mul_of_nonneg_left (show τ ≤ r^(d+2) by linarith only [hj,hm]) B.Mpos.le
    have hp := mul_le_mul_of_nonneg_right he (pow_pos hr (d+1)).le
    rw [pow_succ] at hh' ha hb'
    rw [pow_succ] at hp
    rw [pow_succ] at hh' ha hb'
    linarith only [hh',ha,hb',hp]
  have hf := (hc σ hσ).on_route hx hb hg
  have hj' : τ ≤ κ*Δ := by linarith only [hu,hm]
  have hm' := B.Kpos
  have hv' := mul_le_mul_of_nonneg_left hj'
    (by positivity : 0 ≤ (C+(‖A.frame.Z‖+1)*B.K)*(r^d*r))
  linarith only [hw,hf,hv',mul_lt_mul_of_pos_right hk (by positivity : 0 < r^d*r*Δ)]

lemma ShortChord.no_gain (hh : ShortChord A r Δ (f r) (deriv f r) γ d x z y t)
    (hd : A.dir = direction a) (hr : 0 < r) (hΔ : 0 < Δ) (hl : Δ ≤ r^(d+2))
    (ha : A.Range X R μ b ρ) (hs : Supported X A.frame a (A.cone R) γ C d f r)
    (hC : 0 < C) (hb : ‖graph A.frame a f r‖+r^d*r < B.r)
    (hk : (C+(‖A.frame.Z‖+1)*B.K)*κ < γ/2)
    (he : (narrowCost A + A.cone R + B.M)*r ≤ 1) (hv : κ ≤ 1)
    (hs' : 4*r ≤ ρ) (hε : ε ∈ Icc 0 ρ) (hj : Δ ≤ 1)
    (hu : A.timeCost μ*ε+2*r ≤ κ) :
    A.value (ε*Δ) x y z t ≤ 0 := by
  by_contra! hg
  have hx := hh.source
  have hy := hh.target
  have hl' : r ≤ ρ := by linarith only [hr,hs']
  obtain ⟨τ,D,hp,_,hp'⟩ := ha.route
    ⟨mul_nonneg hε.1 hΔ.le,(mul_le_of_le_one_right hε.1 hj).trans hε.2⟩
    ⟨hx.1.le,hx.2.trans hl'⟩ ⟨hy.1.le,hy.2.trans hl'⟩
    (hh.left.trans hs') (hh.right.trans hs') (fun e => (hx.1.ne' e).elim)
    (fun e => (hy.1.ne' e).elim) le_rfl hg
  apply hh.no_route hd hr hΔ hl hs ha.cone_nonneg hC hb hk he hp _ hv
  linarith only [hp',(abs_le.mp hh.rise).2,mul_le_mul_of_nonneg_right hu hΔ.le]

end Cut
end System
end STLC3
