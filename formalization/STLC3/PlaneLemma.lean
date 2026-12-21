/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FiniteContact
public import STLC3.FullCone
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
variable {m : ℕ} {X : System m} {P : Axis}

lemma velocity_mem_initialSpace (hX : X.drift 0 = 0) (u : Input m) :
    X.velocity u 0 ∈ X.initialSpace := by
  rw [velocity,hX,zero_add]
  exact Submodule.sum_mem _ fun j _ =>
    X.initialSpace.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)

lemma vertex_mem_initialSpace (hX : X.drift 0 = 0) (i : Label m) :
    X.vertex i 0 ∈ X.initialSpace := velocity_mem_initialSpace hX _

lemma exists_speed (hX : X.drift 0 = 0) (j : Fin m) (hj : 0 < P (X.input j 0)) :
    ∃ i, 0 < X.speed P i := by
  let u : Input m := Pi.single j 1
  have hu : InCube u := by
    intro i
    simp [u, Pi.single_apply]
    split <;> norm_num
  have he : X.velocity u 0 = X.input j 0 := by
    simp [u,velocity,Pi.single_apply,ite_smul,hX]
  rw [← he,X.velocity_eq_vertices hu,map_sum] at hj
  by_contra! hn
  apply hj.not_ge
  exact Finset.sum_nonpos fun i _ => by
    rw [map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ((weight_simplex hu).nonneg i) (hn i)

lemma opposite_of_input (hX : X.drift 0 = 0) (j : Fin m) (hj : 0 < P (X.input j 0)) :
    Nonempty (X.Opposite P) := by
  obtain ⟨i,hi⟩ := exists_speed hX j hj
  let l : Label m := fun r => !(i r)
  have he (r) : corner l r = -corner i r := by
    unfold corner sign l
    cases i r <;> simp
  have hh : X.vertex l 0 = -X.vertex i 0 := by
    simp [vertex,velocity,hX,he,Finset.sum_neg_distrib]
  exact ⟨i,l,hi,by rw [speed,hh,map_neg]; exact neg_neg_of_pos hi⟩

lemma STLC.not_pointed (hst : X.STLC) (hX : X.drift 0 = 0) (j : Fin m)
    (hj : 0 < P (X.input j 0)) : ¬X.Pointed P := by
  intro h
  obtain ⟨p⟩ := opposite_of_input hX j hj
  obtain ⟨R⟩ := orbits_exist p (fun i he => h _ (initialSpace_le hX (vertex_mem_initialSpace hX i)) he)
  exact R.not_pointed p hst h

lemma STLC.nonzero_input (hst : X.STLC) (hX : X.drift 0 = 0) : ∃ j, X.input j 0 ≠ 0 := by
  by_contra! h
  apply hst.initialSpace_ne_bot hX
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  simp [h j]

/-- At least two independent directions belong to the lineality space,
including when the control fields initially span just a line. -/
theorem STLC.lineality_ge_two (hst : X.STLC) (hX : X.drift 0 = 0) :
    2 ≤ Module.finrank ℝ X.lineality := by
  obtain ⟨j,hj⟩ := hst.nonzero_input hX
  obtain ⟨P,_,hP⟩ := exists_dual_vector'' ℝ (X.input j 0)
  have hp : 0 < P (X.input j 0) := by simpa [hP] using norm_pos_iff.mpr hj
  let F := P.toLinearMap.domRestrict X.lineality
  have hr : LinearMap.range F ≠ ⊥ := by
    intro he
    let v : X.lineality := ⟨X.input j 0,initialSpace_le hX (Submodule.subset_span ⟨j,rfl⟩)⟩
    have hh := DFunLike.congr_fun (LinearMap.range_eq_bot.mp he) v
    exact hp.ne' hh
  have hk : LinearMap.ker F ≠ ⊥ := by
    intro he
    apply hst.not_pointed hX j hp
    intro v hv hv'
    have hh : (⟨v,hv⟩ : X.lineality) ∈ LinearMap.ker F := hv'
    rw [he,Submodule.mem_bot] at hh
    exact congrArg Subtype.val hh
  rw [← LinearMap.finrank_range_add_finrank_ker F]
  exact Nat.add_le_add (Submodule.one_le_finrank_iff.mpr hr) (Submodule.one_le_finrank_iff.mpr hk)

/-- Lemma 2.2. The plane contains the original initial line. -/
theorem STLC.plane (hst : X.STLC) (hX : X.drift 0 = 0)
    (hr : Module.finrank ℝ X.initialSpace = 1) :
    ∃ H : Submodule ℝ State, Module.finrank ℝ H = 2 ∧ X.initialSpace ≤ H ∧
      ∀ v ∈ H, X.WordCone v := by
  have hh := hst.lineality_ge_two hX
  have hi := initialSpace_le hX
  have hn : ∃ v ∈ X.lineality, v ∉ X.initialSpace := by
    by_contra! h
    have hle : X.lineality ≤ X.initialSpace := h
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨v,hv,hv'⟩ := hn
  let H := X.initialSpace ⊔ Submodule.span ℝ {v}
  have hs : H ≤ X.lineality := sup_le hi ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  exact ⟨H, (Submodule.finrank_sup_span_singleton hv').trans (by rw [hr]),
    le_sup_left,fun _ h => (show _ ∈ X.lineality from hs h).1⟩

end System
end STLC3
