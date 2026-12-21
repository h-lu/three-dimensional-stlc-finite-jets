/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UnpricedGroup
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


variable {σ : ℝ} {Δ : Finset ℝ}


namespace Clear
variable (W : h.Clear P g l r) {M : Value tiny}
include W

lemma radius_step (hj : h.Cell g l r j) (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1)
    (he : j ≤ y) (hb : f.bill y ≲ₐ M) (hr : h.groupCharge g*(f.spot C j σ).x ≲ₐ M) :
    h.groupCharge g*(f.spot C j ρ).x ≲ₐ M := by
  have L := W.zone.move.active _ (hj.present W.bound)
  have hf : (f.spot C j ρ).x - (f.spot C j σ).x ≲ₐ (f.leg C j).time := by
    refine L.radial.bound (fun _ hv => ?_) hρ hσ
    simpa only [mul_one] using ((L.basic _ hv).vx_bound C (i j)).mul_left (f.leg C j).time
  rw [Record.time_eq] at hf
  have hu := ((W.charge hj).2.mul hf).trans ((f.earlier_cost he).trans hb)
  rw [mul_sub] at hu
  exact add_diff hu hr

lemma paid_radius (hj : h.Cell g l r j) (hj' : h.Cell g l r j')
    (he : j ≤ j') (hρ : ρ ∈ Icc (0:ℝ) 1) (hσ : σ ∈ Icc (0:ℝ) 1)
    (hb : f.bill j' ≲ₐ M) (hr : h.groupCharge g*(f.spot C j' σ).x ≲ₐ M) :
    h.groupCharge g*(f.spot C j ρ).x ≲ₐ M := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  rcases he.eq_or_lt with rfl|he
  · exact W.radius_step hj hρ hσ le_rfl hb hr
  have hh : h.groupCharge g*(f.spot C j' 0).x ≲ₐ M → h.groupCharge g*(f.spot C j 1).x ≲ₐ M := by
    refine live_chain (fun u v => h.groupCharge g*(f.spot C v 0).x ≲ₐ M →
      h.groupCharge g*(f.spot C u 1).x ≲ₐ M) hj.2 hj'.2 he ?_ ?_
    · intro u v _ _ _ _ hx hy hv
      exact (((Record.links C hx hy).close 0).radial.upper.mul_left _).trans hv
    intro u w v hu hv _ hw _ hx hy hz ht
    have hw' : w ∈ Icc j j' := ⟨hu.1.trans hx.1.le,hx.2.le.trans hv.2⟩
    exact hy (W.radius_step (hj.between hj' hw' hw) h₀ h₁ hw'.2 hb (hz ht))
  exact W.radius_step hj hρ h₁ he.le hb (hh (W.radius_step hj' h₀ hσ le_rfl hb hr))

end Clear
end Node
end Hierarchy.Family

end STLC3
