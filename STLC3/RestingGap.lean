/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PassiveConnection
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


lemma Present.group_price (hj : h.Present g.val (g.val+1) j) :
    f.slotCharge j ≍ₐ h.groupCharge g := by
  obtain ⟨p,hl,hp,x,rfl⟩ := hj.group g.isLt
  obtain rfl : g = p := Fin.ext (by omega)
  exact h.slot_price _ _

def Gap (f : Family B D F i X univ K) (P : FastSector.Pattern C) (j j' : Fin n) :=
  ∀ y ∈ Ioo j j', f.Live y → Resting P (i y)

end Node
end Hierarchy.Family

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

namespace Zone
variable (Z : h.Zone P l r) (A : f.Scene b α μ R k)
include Z A


lemma gap (hj : h.Present l r j) (hj' : h.Present l r j') (he : j < j') (hh : Gap f P j j')
    {T : Value tiny} (ht : ∀ y ∈ Ioo j j', f.Live y → f.slotCharge y ≲ₐ T) :
    (f.spot C j 1).Close (f.spot C j' 0) T := by
  refine live_chain (fun u v => (f.spot C u 1).Close (f.spot C v 0) T) hj.2 hj'.2 he ?_ ?_
  · exact fun _ _ _ _ _ _ huv hg => (Record.links C huv hg).close T
  intro u w v hu hv _ hw _ hw' h₁ h₂
  have he' : w ∈ Ioo j j' := ⟨hu.1.trans_lt hw'.1,hw'.2.trans_le hv.2⟩
  have hp := Z.passive A ⟨hj.1.between hj'.1 (Ioo_subset_Icc_self he'),hw⟩ (hh _ he' hw)
  have hs := hp.step (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  exact (h₁.trans (hs.scale (ht w he' hw))).trans h₂

lemma group_gap (hl : l ≤ g.val) (hg : g.val < r)
    (hj : h.Present g.val (g.val+1) j) (hj' : h.Present g.val (g.val+1) j')
    (he : j < j') (hh : Gap f P j j') :
    (f.spot C j 1).Close (f.spot C j' 0) (h.groupCharge g) :=
  Z.gap A (hj.extend hl hg) (hj'.extend hl hg) he hh
    (fun _ hw ha => (Present.group_price (h := h) (g := g)
      ⟨hj.1.between hj'.1 (Ioo_subset_Icc_self hw),ha⟩).1)

end Zone
end Node
end Hierarchy.Family

end STLC3
