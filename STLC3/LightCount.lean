/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LightSwitch
public import STLC3.StrictCost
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


lemma Present.group_scale (hj : h.Present g.val (g.val+1) j) :
    ∀ z, f.scale z j = f.scale z (h.group g).r := by
  obtain ⟨p,hl,hp,x,rfl⟩ := hj.group g.isLt
  obtain rfl : g = p := Fin.ext (by omega)
  exact (h.group g).group x

def LightAt (h : f.Node a I) (P : FastSector.Pattern C) (g : Fin B) (j : Fin n) :=
  h.Present g.val (g.val+1) j ∧
  ∃ j', h.Present g.val (g.val+1) j' ∧ Light f P j j'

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
variable (hl : l ≤ g.val) (hr : g.val < r)
include Z A hl hr

lemma witness (hj : h.LightAt P g j) :
    ∃ q : Switch ℝ n, q.j = j ∧ f.Adjoins j q.k ∧
    q.Valid f tiny id (fun _ => 1) C.normal ∧ q.cost f ≲ₐ h.groupCharge g ∧
    q.AtPrice f (h.group g).r ∧ q.Heavy ∧ q.gain f ≲ₐ h.groupCharge g := by
  obtain ⟨hx,y,hy,he⟩ := hj
  have hu := Z.light_switch A (hx.extend hl hr) (hy.extend hl hr) he
    (hx.group_price.trans hy.group_price.symm)
  obtain ⟨σ,c,e,hz,hs,ha,hb,hw,hd⟩ := hu
  refine ⟨he.1.vary σ c e,rfl,he.1,he.1.valid hz hs ha hb,
    he.1.expense hx.group_price.1 hy.group_price.1 σ ha hb,
    ⟨hx.group_scale,hy.group_scale⟩,?_,?_⟩
  · simpa only [Switch.Heavy,Adjoins.vary,along_repr] using hw
  rw [he.1.diagonal C]
  exact hd.trans hx.group_price.1

theorem light_bound (S : Finset (Fin n)) (hs : ∀ j ∈ S, h.LightAt P g j) :
    S.card ≤ 20 := by
  choose q hq hne hv hc hp hw hd using fun j : S => Z.witness A hl hr (hs j j.2)
  have ho : Switch.Ordered q := by
    intro x y hxy
    rw [hq]
    exact le_of_not_gt fun hy => (hne x).gap y hxy hy (hs y y.2).1.2
  rw [← Fintype.card_coe]
  exact Switch.strict_cost A.actual A.law C.normal_an (Adjoins.normal_ne f C)
    ho hv hc hp hw (fun x he => he.2.not_ge he.1.ne' (hd x))

end Zone
end Node
end Hierarchy.Family

end STLC3
