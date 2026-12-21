/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RadialMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Taylor
open Scale Tame.Preparation Tame.OnStrip Transport
variable {f g : Domain → ℝ} {p q : ℝ → Value tiny} {M N : Value tiny} {u v : ℝ}

namespace ArcRate
variable (h : ArcRate f p)
include h


lemma inner_keep (hd : ∀ w ∈ Ioo (0:ℝ) 1, p w ≪ₐ |arc f w|+|M|)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (he : arc f v ≲ₐ M) :
    arc f u - arc f v ≪ₐ M := by
  obtain ⟨z,hz,hmax⟩ := h.highest
  have hg w hw := (hd w hw).trans (abs_sum
    ((hmax _ (Ioo_subset_Icc_self hw)).trans (left_abs _ M)) (right_abs (arc f z) M))
  have hs := (h.inner_small hg hz hv).shift he (same _)
  exact (h.inner_small hg hu hv).trans (abs_sum hs (same _))

end ArcRate
end Taylor

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 


structure Phase (D : Leg) (P : Pattern C) (i : Label m) (τ : Bool) (M T : Value tiny) : Prop
    extends D.Active C i M T, D.Adjoint (C.vector i) where
  charged : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).Charged P i τ T
  low : ∀ u ∈ Icc (0:ℝ) 1, (D.spot u).Low M

end Leg
end FastSector
namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i τ M T)
include L


lemma first_rate : ArcRate D.Xp (fun ρ => D.time * (D.spot ρ).Xrate (C.vector i)) :=
  L.toAdjoint.horizontal L.toMotion

lemma second_rate : ArcRate D.Yp (fun ρ => D.time * (D.spot ρ).Yrate (C.vector i)) :=
  L.toAdjoint.transverse L.toMotion

lemma valid : P.Valid := (L.charged _ (left_mem_Icc.mpr zero_le_one)).valid
lemma member : (i,τ) ∈ P.roles := (L.charged _ (left_mem_Icc.mpr zero_le_one)).member
lemma pos : 0 < T := (L.charged _ (left_mem_Icc.mpr zero_le_one)).pos

end Phase
end Leg
end FastSector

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


lemma phase (hj : h.Cell g l r j) (hd : (i j,τ) ∈ P.roles) :
    (f.leg C j).Phase P (i j) τ f.baseCharge (f.slotCharge j) :=
  ⟨W.zone.move.active _ (hj.present W.bound),Record.dual_rates C hj.2,
    fun _ hρ => W.charged A hj hd hρ,W.zone.move.level _ (hj.present W.bound)⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
