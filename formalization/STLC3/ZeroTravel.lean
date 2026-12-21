/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.OutwardBound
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


variable {P : Pattern C} {S D E : Spot}

lemma Pattern.vanish (hz : P.key = 0) (S : Spot) : P.G S = 0 := by
  simp [G,hz]

lemma Pattern.zero_cost (hz : P.key = 0) (S : Spot) (R : Value tiny) : P.G S ≪ₐ R := by
  rw [Pattern.vanish hz]
  exact no_cost _

lemma Pattern.primitive_small (hg : P.G S ≪ₐ R) (ht : T*C.l₀ i S ≪ₐ R) :
    P.primitive i T S ≪ₐ R :=
  (Faint.unit_mul (scalar_size _ _) hg).add (Faint.unit_mul (scalar_size _ _) ht)

namespace Spot
structure FlatMove (S D : Spot) (C : Lens V) (T : Value tiny) : Prop where
  radial : S.x ∼ₐ D.x
  price : S.P C - D.P C ≪ₐ T*D.x

lemma FlatMove.trans (h : S.FlatMove D C T) (k : D.FlatMove E C T) : S.FlatMove E C T :=
  ⟨h.radial.trans k.radial,(h.price.trans (k.radial.upper.mul_left T)).step k.price⟩

lemma FlatMove.pay (h : S.FlatMove D C T) (hd : D.P C ∼ₐ M*C.d₀ i D)
    (hu : T*S.x ≲ₐ M*C.d₀ i S) : S.P C ∼ₐ M*C.d₀ i S := by
  have he : M*C.d₀ i D ∼ₐ M*C.d₀ i S :=
    (h.radial.symm.div (equivalent_self _)).mul_left _
  exact (h.price.trans ((h.radial.lower.mul_left _).trans hu)).step (hd.trans he).error

end Spot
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

variable {M : Value tiny} 
variable (D₀ : h.Split P g) (ha : P.Quiet) (hk : C.Room K 2) (hn : 0 < C.ε)
include D₀ ha hk hn
variable (hz : P.key = 0)
include hz

lemma zero_amount (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    f.slotCharge j*C.l₀ (i j) (f.spot C j ρ) ≪ₐ h.groupCharge g*(f.spot C j ρ).x := by
  have hu := W.outward A D₀ ha hk hn hj hρ (FastSector.Pattern.zero_cost hz _ _).weak (same _)
  exact (W.charge hj.cell).1.mul_faint (W.small_all D₀ hj.toPlay hρ hu _
    (hj.cell.present W.bound) _ hρ)

lemma zero_mass (hj : h.Centered P g l r false j) (hρ : ρ ∈ Icc (0:ℝ) 1) :
    (f.spot C j ρ).mass ≲ₐ h.groupCharge g*(f.spot C j ρ).x :=
  (W.outbound A D₀ ha hk hn hj hρ (FastSector.Pattern.zero_cost hz _ _).weak (same _)).1

lemma zero_leg (hj : h.Centered P g l r false j) :
    (f.spot C j 0).FlatMove (f.spot C j 1) C (h.groupCharge g) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have L := W.phase A hj.cell hj.mem
  let M := h.groupCharge g*(f.spot C j 1).x
  have hl : ∀ u ∈ Icc (0:ℝ) 1, f.slotCharge j*C.l₀ (i j) (f.spot C j u) ≪ₐ M :=
    fun _ hu => (W.zero_amount A D₀ ha hk hn hz hj hu).trans ((L.fix_x hu h₁).upper.mul_left _)
  have hp := ((f.spot C j 1).p_small C).trans (W.zero_mass A D₀ ha hk hn hz hj h₁)
  have he := L.integral (fun _ _ => (FastSector.Pattern.zero_cost hz _ _).weak)
    (fun _ hu => (hl _ hu).weak) h₀ h₁ hp
  rw [FastSector.Pattern.offset,FastSector.Pattern.offset,sub_sub_sub_comm] at he
  exact ⟨L.fix_x h₀ h₁,he.resume
    ((FastSector.Pattern.primitive_small (FastSector.Pattern.zero_cost hz _ _) (hl _ h₀)).sub
      (FastSector.Pattern.primitive_small (FastSector.Pattern.zero_cost hz _ _) (hl _ h₁)))⟩

end Clear
end Node
end Hierarchy.Family

end STLC3
