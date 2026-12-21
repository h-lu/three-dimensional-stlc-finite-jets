/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.NarrowPhase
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

namespace Spot
variable {S D : Spot}

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

lemma Close.carry (he : D.Close S T) (hs : S.Holding R) (ht : T ≲ₐ R)
    (hz : D.z-S.z ≪ₐ R) : S.Carry D R := by
  obtain ⟨hx,hy⟩ := he.row _ ht hs.bound
  exact ⟨⟨hx.resume hs.row,add_diff hy.weak hs.col,add_diff hz.weak hs.level⟩,hy,hz⟩

end Spot
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

lemma Links.carry (h : D.Links E) (hs : (D.spot 1).Holding R) :
    (D.spot 1).Carry (E.spot 0) R := by
  refine (h.close 0).symm.carry hs (no_size _) ?_
  rw [h.z,sub_self]
  exact no_cost _

lemma Passive.carry (L : D.Passive C i M T) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hs : (D.spot u).Holding R) (ht : T ≲ₐ R) :
    (D.spot u).Carry (D.spot v) R := by
  refine (L.step hv hu).carry hs ht (L.climb.small ?_ hv hu)
  intro w hw
  have hm := (L.step hw hu).mass ht hs.bound
  exact (L.short.bounded _).trans
    ((L.point _ hw).passive_height (L.kind_at hw) (L.level _ hw) hm ht)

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


variable {x z j₀ j₁ : Fin n} {M T N₀ : Value tiny} {σ : ℝ}

lemma Clear.carry_gap (W : h.Clear P g l r) (A : f.Scene b α μ R k)
    (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : j < j') (hh : Gap f P j j')
    (ht : h.groupCharge g ≲ₐ M) (hs : (f.spot C j 1).Holding M) :
    (f.spot C j 1).Carry (f.spot C j' 0) M := by
  refine live_chain (fun u v => (f.spot C u 1).Holding M →
    (f.spot C u 1).Carry (f.spot C v 0) M) hj.2 hj'.2 he ?_ ?_ hs
  · exact fun _ _ _ _ _ _ huv hg => (Record.links C huv hg).carry
  intro u w v hu hv _ hw _ hw' h₁ h₂ hu'
  have he' : w ∈ Ioo j j' := ⟨hu.1.trans_lt hw'.1,hw'.2.trans_le hv.2⟩
  have hc := hj.between hj' (Ioo_subset_Icc_self he') hw
  have hp := W.zone.passive A (hc.present W.bound) (hh _ he' hw)
  have hv' := hp.carry (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (h₁ hu').finish ((W.charge hc).1.trans ht)
  exact ((h₁ hu').trans hv').trans (h₂ hv'.finish)

lemma Clear.carry (W : h.Clear P g l r) (A : f.Scene b α μ R k)
    (hj : h.Cell g l r j) (hj' : h.Cell g l r j') (he : Jump f P j j')
    (hs : (f.spot C j 1).Holding M) : (f.spot C j 1).Carry (f.spot C j' 0) M := by
  rcases (W.cross A hj hj' he).2 with ha|ha
  · exact (Record.links C ha.lt ha.gap).carry hs
  exact W.carry_gap A hj hj' he.lt he.gap (ha.weak.trans hs.bound) hs

end Node
end Hierarchy.Family

end STLC3
