/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.AxisChoice
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace AxisChoice
open MonotoneChart
variable {m : ℕ} {X : System m} {i j : Label m} {v : Input m} {e w : State}
    {J : Axis} {k : ℕ} {F : Frame}


def shear (F : Frame) (p : Plane) : Frame :=
  ((F.trans (ContinuousLinearEquiv.prodComm ℝ Plane ℝ)).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).skewProd (ContinuousLinearEquiv.refl ℝ Plane)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-p)))).trans
      (ContinuousLinearEquiv.prodComm ℝ ℝ Plane)

lemma shear_z (F : Frame) (p : Plane) (x : State) : (shear F p).Z x = F.Z x := rfl

lemma shear_point (he : F.Z e = 1) : (shear F (F.P e)).point 0 1 = e := by
  apply (shear F (F.P e)).injective
  rw [Frame.point,ContinuousLinearEquiv.apply_symm_apply]
  change ((0:Plane),(1:ℝ)) = (F.P e + F.Z e • (-F.P e),F.Z e)
  rw [he,one_smul,add_neg_cancel]

lemma oriented (h : F.Oriented X) (p : Plane) : (shear F p).Oriented X := by
  refine ⟨h.plane,h.nonnegative ?_⟩
  rw [← shear_z F p,Frame.Z_point]
  exact zero_le_one

def Ready (F : Frame) (X : System m) :=
  ∀ i, ∀ v ∈ inputs X, Good X i v (F.point 0 1)

abbrev Index (X : System m) := Label m × ↥(inputs X)

lemma choose_dir (F : Frame) (X Y : System m) :
    ∃ e : State, F.Z e = 1 ∧
      (∀ i, ∀ v ∈ inputs X, Good X i v e) ∧
      (∀ i, ∀ v ∈ inputs Y, Good Y i v (-e)) := by
  choose H hn hh using fun p : Index X => avoid X p.1 p.2
  choose G gn gh using fun p : Index Y => avoid Y p.1 p.2
  let P : Option (Index X ⊕ Index Y) → Submodule ℝ State :=
    fun a => a.elim (LinearMap.ker F.Z.toLinearMap) (Sum.elim H G)
  have hp : ∀ a, P a ≠ ⊤ := by
    rintro (_|p)
    · intro ht
      have hz : F.point 0 1 ∈ P none := by rw [ht]; trivial
      exact one_ne_zero ((F.Z_point 0 1).symm.trans (show F.Z _ = 0 from hz))
    cases p with
    | inl p => exact hn p
    | inr p => exact gn p
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  have hz : F.Z x ≠ 0 := hx none
  refine ⟨(F.Z x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hz],?_,?_⟩
  · intro i v hv
    apply hh (i,⟨v,hv⟩)
    rw [Submodule.smul_mem_iff _ (inv_ne_zero hz)]
    exact hx (some (.inl (i,⟨v,hv⟩)))
  intro i v hv
  apply gh (i,⟨v,hv⟩)
  rw [Submodule.neg_mem_iff,Submodule.smul_mem_iff _ (inv_ne_zero hz)]
  exact hx (some (.inr (i,⟨v,hv⟩)))

theorem both (h : F.Oriented X) :
    ∃ G : Frame, G.Oriented X ∧ Ready G X ∧ Ready G.flip X.opposite := by
  obtain ⟨e,he,hx,hy⟩ := choose_dir F X X.opposite
  let G := shear F (F.P e)
  have hu : G.point 0 1 = e := shear_point he
  have hd : G.flip.point 0 1 = -e := by
    rw [Frame.flip_point,← Frame.vertical_apply,map_neg,Frame.vertical_apply,hu]
  refine ⟨G,oriented h _,?_,?_⟩
  · rwa [Ready,hu]
  rwa [Ready,hd]

end AxisChoice
end STLC3
