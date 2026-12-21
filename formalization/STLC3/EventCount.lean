/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EventNext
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

variable (hk : C.Room K 2) (hj : h.Event P g l r j)
include hj
include hk
variable {U : Value tiny}

lemma event_witness (hp : 0 < U) (hd : U ≲ₐ eventSize f C j) :
    ∃ q : Switch ℝ n, q.j = j ∧ f.Adjoins j q.k ∧
    q.Valid f tiny id (Scale.repr U⁻¹) C.normal ∧ q.cost f ≲ₐ h.groupCharge g ∧
    q.AtPrice f (h.group g).r ∧ 1 ≲ₐ along tiny q.l ∧ q.gain f ≲ₐ h.groupCharge g*U⁻¹ := by
  obtain ⟨y,hy,he,σ,u,hc,hs,hu,hb⟩ := W.event_cancel A hk hj
  have hm : σ ≲ₐ U⁻¹ := by
    rw [← one_div]
    exact ((hd.mul_left _).trans hs).into_ratio hp.ne'
  refine ⟨he.vary σ 1 u,rfl,he,he.valid_scale (inv_pos.mpr hp).le hc hm (same _) hu,
    he.expense (W.charge hj.cell).1 (W.charge hy).1 σ (same _) hu,
    ⟨(hj.cell.present W.bound).group_scale,(hy.present W.bound).group_scale⟩,?_,?_⟩
  · simp only [Adjoins.vary,along_repr,same]
  rw [he.diagonal C,one_mul,← div_eq_mul_inv]
  exact ((hd.mul_left _).trans (hb.trans (W.charge hj.cell).1)).into_ratio hp.ne'

omit hj in
theorem event_count (S : Finset (Fin n)) (hp : 0 < U) (hl : U ≤ 1)
    (hs : ∀ j ∈ S, h.Event P g l r j)
    (hd : ∀ j ∈ S, U ≲ₐ eventSize f C j) (ht : ∀ j ∈ S, f.span j ≪ₐ U) :
    S.card ≤ 20 := by
  choose q hq hne hv hc hw hd' he using fun j : S => W.event_witness A hk (hs j j.2) hp (hd j j.2)
  have ho : Switch.Ordered q := by
    intro x y hxy
    rw [hq]
    exact le_of_not_gt fun hy => (hne x).gap y hxy hy (hs y y.2).cell.2
  have hu : 1 ≤ along tiny (Scale.repr U⁻¹) := by
    rw [along_repr]
    exact (one_le_inv₀ hp).mpr hl
  rw [← Fintype.card_coe]
  refine Switch.scaled_cost A.actual A.law C.normal_an (Adjoins.normal_ne f C)
    hu ho hv hc hw hd' (fun j => ?_) (fun j => ?_)
  · rw [along_repr]
    exact he j
  rw [along_repr,hq,mul_comm,← div_eq_mul_inv]
  exact (ht _ j.2).ratio_small hp.ne'

end Clear
end Node
end Hierarchy.Family

end STLC3
