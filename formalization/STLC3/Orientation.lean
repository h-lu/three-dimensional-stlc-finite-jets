/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PlaneLemma
public import STLC3.Transverse
public import STLC3.Prohibit
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m : ℕ} {X : System m}

namespace Frame
variable {F : Frame}

theorem adapted (H : Submodule ℝ State) (hd : Module.finrank ℝ H = 2) :
    ∃ F : Frame, ∀ v, v ∈ H ↔ F.Z v = 0 := by
  obtain ⟨W,hW⟩ := H.exists_isCompl
  have hw := Submodule.finrank_add_eq_of_isCompl hW
  have hdim : Module.finrank ℝ State = 3 := by simp [State]
  let A := LinearEquiv.ofFinrankEq (R := ℝ) H Plane (by simp [hd,Plane])
  let B := LinearEquiv.ofFinrankEq (R := ℝ) W ℝ (by rw [Module.finrank_self]; omega)
  let D := H.prodEquivOfIsCompl W hW
  let F : Frame := (D.symm.trans (A.prodCongr B)).toContinuousLinearEquiv
  refine ⟨F,?_⟩
  intro v
  change v ∈ H ↔ B (D.symm v).2 = 0
  constructor
  · intro hv
    have hh : D.symm v = (⟨v,hv⟩,0) := H.prodEquivOfIsCompl_symm_apply_left W hW ⟨v,hv⟩
    rw [hh]
    exact map_zero _
  · intro he
    have hz : (D.symm v).2 = 0 := B.injective (he.trans (map_zero _).symm)
    have hv : v = D ((D.symm v).1,0) := by rw [← hz,Prod.mk.eta,D.apply_symm_apply]
    rw [hv]
    change (D.symm v).1.val + (0:W).val ∈ H
    simp

def flip (F : Frame) : Frame :=
  F.trans ((ContinuousLinearEquiv.refl ℝ Plane).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ)))

@[simp] lemma flip_Z (F : Frame) (v : State) : F.flip.Z v = -F.Z v := rfl
@[simp] lemma flip_P (F : Frame) (v : State) : F.flip.P v = F.P v := rfl
@[simp] lemma flip_point (F : Frame) (y : Plane) (z : ℝ) : F.flip.point y z = F.point y (-z) := rfl

/-- Coordinates for the non-full case. The horizontal plane is exactly
the lineality space of the word cone. -/
structure Oriented (F : Frame) (X : System m) : Prop where
  plane : ∀ v, v ∈ X.lineality ↔ F.Z v = 0
  up : X.WordCone (F.point 0 1)

lemma horizontal_of_plane (h : ∀ v, v ∈ X.lineality ↔ F.Z v = 0) : F.Horizontal X := by
  intro x
  exact (show F.point x 0 ∈ X.lineality from (h _).mpr (F.Z_point _ _)).1

lemma Oriented.horizontal (h : F.Oriented X) : F.Horizontal X := horizontal_of_plane h.plane

lemma Oriented.coord (h : F.Oriented X) (v : State) (hz : F.Z v = 0) : X.WordCone v :=
  (show v ∈ X.lineality from (h.plane _).mpr hz).1

lemma Oriented.fields (h : F.Oriented X) (hX : X.drift 0 = 0) (i : Label m) :
    F.Z (X.vertex i 0) = 0 :=
  (h.plane _).mp (System.initialSpace_le hX (System.vertex_mem_initialSpace hX i))

lemma Oriented.nonnegative (h : F.Oriented X) {v : State} (hz : 0 ≤ F.Z v) :
    X.WordCone v := by
  have hh : X.WordCone (F.vertical (F.Z v)) := by
    have he : X.WordCone (F.vertical 1) := h.up
    simpa only [← map_smul,smul_eq_mul,mul_one] using he.smul hz
  have hp : X.WordCone (F.horizontal (F.P v)) := h.horizontal _
  exact (F.coord_add v) ▸ hp.add hh

theorem Oriented.cone_iff (h : F.Oriented X) (v : State) :
    X.WordCone v ↔ 0 ≤ F.Z v := by
  refine ⟨fun hv => ?_, h.nonnegative⟩
  by_contra! hn
  have hh := h.nonnegative (v := -v) (by rw [map_neg]; exact neg_nonneg.mpr hn.le)
  exact hn.ne ((h.plane v).mp ⟨hv,hh⟩)

lemma Oriented.cover (h : F.Oriented X) (hX : X.drift 0 = 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, 0 ≤ R →
      ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ v : State, ‖v‖ ≤ R → F.Z v = 1 →
        ∀ d : ℝ, 0 < d → d ≤ T^k → closedBall (d • v) (ρ*d) ⊆ X.reachable T :=
  System.halfspace_cover hX F.Z _ (F.Z_point 0 1) (fun v hv => (h.coord v hv).direction)
    h.up.direction


theorem Oriented.full_of_negative (h : F.Oriented X) (hX : X.drift 0 = 0)
    {v : State} (hv : X.Direction v) (hn : F.Z v < 0) : X.PowerBall := by
  apply System.powerBall_of_full hX
  intro u
  rcases le_total 0 (F.Z u) with hu|hu
  · exact (h.nonnegative hu).direction
  let c := F.Z u / F.Z v
  have hc : 0 ≤ c := div_nonneg_of_nonpos hu hn.le
  have hh : F.Z (u - c • v) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn.ne,sub_self]
  have he := (h.coord _ hh).direction.add (hv.smul hc)
  rwa [sub_add_cancel] at he

theorem Oriented.direction_iff (h : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (v : State) : X.Direction v ↔ 0 ≤ F.Z v := by
  refine ⟨fun hv => le_of_not_gt fun hn => hf (h.full_of_negative hX hv hn),
    fun hn => (h.nonnegative hn).direction⟩

end Frame

namespace System

theorem powerBall_of_lineality_top (hX : X.drift 0 = 0) (ht : X.lineality = ⊤) : X.PowerBall :=
  powerBall_of_full hX (fun v => (show v ∈ X.lineality by simp [ht]).1.direction)

/-- Every possible failure of (1.3) under STLC has a two-dimensional
lineality space and an oriented half-space of analytic-word directions. -/
theorem STLC.oriented (hst : X.STLC) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall) :
    ∃ F : Frame, F.Oriented X := by
  have hn : X.lineality ≠ ⊤ := fun he => hf (powerBall_of_lineality_top hX he)
  have hlo := hst.lineality_ge_two hX
  have hhi := Submodule.finrank_lt hn
  have hd : Module.finrank ℝ State = 3 := by simp [State]
  obtain ⟨F,hF⟩ := Frame.adapted X.lineality (by omega)
  rcases (Frame.horizontal_of_plane hF).transverse hst hX with h|h
  · exact ⟨F,hF,h⟩
  · exact ⟨F.flip,fun v => by simpa using hF v,h⟩

end System
end STLC3
