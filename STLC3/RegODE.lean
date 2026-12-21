/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TruncationMatch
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

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}

open Tame.Radius
variable {j k β : ℚ} {ε η : ℝ}

namespace ContactSequence
variable {H : ContactSequence A} {i l n : ℕ} {c : ℝ}

open Singular

variable {V : ℝ × ℝ → ℝ}

def Approximates (H : ContactSequence A) (V : ℝ × ℝ → ℝ) :=
  ∀ k : ℕ, ∃ f, one.known f ∧ H.Agrees f k ∧ Singular.Residual V k f

lemma approximates_of_frequent (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (h : ∀ k : ℕ, ∃ᶠ i in atTop, ∃ f, one.known f ∧ Near f (H.P i) k ∧
      Singular.Residual V k f) : H.Approximates V := by
  intro k
  obtain ⟨i,⟨f,hf,hi,he⟩,hki⟩ := ((h (k+1)).and_eventually
    ((H.grows ha hc).eventually (eventually_gt_atTop ((k+1:ℕ):ℝ)))).exists
  refine ⟨f,hf,(H.agrees_of_order hki).trans hi.symm,?_⟩
  filter_upwards [he,Ioo_mem_nhdsGT one_pos] with r hr hp
  exact hr.trans (pow_le_pow_of_le_one hp.1.le hp.2.le (Nat.le_succ _))

def SlopeBound (H : ContactSequence A) (V : ℝ × ℝ → ℝ) (l : ℕ) (C : ℝ) :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u ∈ H.strip l r, ∀ v ∈ H.strip l r,
    r*|V (r,u)-V (r,v)| ≤ C*|u-v|

lemma SlopeBound.scale {N : ℕ} (h : H.SlopeBound V l C) (hi : H.Inside l f N) :
    PositiveLip (slope V f N) C := by
  apply scaled_lip
  filter_upwards [h,hi] with r hr hi x hx y hy
  exact hr _ (hi x hx) _ (hi y hy)

/-- Singular ODE obstruction of §7. Its proof uses the convergent
integral equation and the weighted error estimate, with the slope
fixed before any of the approximate germs are chosen. -/
theorem regODE (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (hv : Func V) (hC : 0 ≤ C) (hl : H.SlopeBound V l C) :
    ¬ H.Approximates V := by
  intro h
  obtain ⟨n,B,hb,he⟩ := H.band_fixed ha hc hv
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (B:ℝ) (H.mid l:ℝ)) (C+1))
  have hn := (le_max_left _ _).trans_lt hN
  have hnb : B ≤ N := by exact_mod_cast ((le_max_left _ _).trans_lt hn).le
  have hnl := (le_max_right _ _).trans_lt hn
  have hnc := ((le_max_right _ _).trans_lt hN).le
  obtain ⟨f,hf,hi,hr⟩ := h (N+1+1)
  have h₁ := hi.drop (by omega : N ≤ N+1+1)
  have h₂ : Singular.Residual V N f := by
    filter_upwards [hr,Ioo_mem_nhdsGT one_pos] with r hr hp
    exact hr.trans (pow_le_pow_of_le_one hp.1.le hp.2.le (by omega))
  have hp : ∃ d k : ℕ, 0 < d ∧ Pole (window V f N) d k := by
    rcases he N hnb f hf (h₁.inside (hb.trans_le (Nat.cast_le.mpr hnb))) with hz|⟨j,hs⟩
    · exact ⟨_,_,one_pos,pole_zero hz⟩
    exact pole_series hs
  obtain ⟨d,k,hd,hp⟩ := hp
  obtain ⟨z,hz,hh⟩ := Singular.recover hd hC hnc hf (hi.drop (by omega : 1 ≤ N+1+1)).limit
    h₂ (hl.scale (h₁.inside hnl)) hp
  apply H.no_known ha hc hz
  intro m
  obtain ⟨j,hj⟩ := hh (m+1)
  let K := max (max (N+1+1) (m+1)) j
  obtain ⟨g,hg,hg',hg''⟩ := h K
  have h₃ := hi.near (hg'.drop ((le_max_left ..).trans (le_max_left ..)))
  have h₄ : Singular.Residual V j g := by
    filter_upwards [hg'',Ioo_mem_nhdsGT one_pos] with r hr hp
    exact hr.trans (pow_le_pow_of_le_one hp.1.le hp.2.le (le_max_right ..))
  have h₅ : Near z g (m+1) := hj g hg h₃ h₄
  have h₆ := (hg'.drop ((le_max_right ..).trans (le_max_left ..))).trans h₅.symm
  exact h₆.frequently


end ContactSequence

end Study
end System
end STLC3
