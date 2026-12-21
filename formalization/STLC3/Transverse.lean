/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Correction
public import STLC3.Detection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame
variable {m : ℕ} {X : System m} {F : Frame}

def vertical (F : Frame) : ℝ →L[ℝ] State :=
  F.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Plane ℝ)

@[simp] lemma vertical_apply (F : Frame) (t : ℝ) : F.vertical t = F.point 0 t := rfl

lemma coord_add (F : Frame) (q : State) : F.horizontal (F.P q) + F.vertical (F.Z q) = q := by
  change F.symm (F.P q, 0) + F.symm (0,F.Z q) = q
  rw [← map_add]
  simpa only [point, Prod.mk_add_mk, add_zero, zero_add] using F.point_coord q

theorem Correction.axis (D : F.Correction X) (hst : X.STLC) (hX : X.drift 0 = 0) :
    ∃ v, X.WordCone v ∧ F.P v = 0 ∧ F.Z v ≠ 0 := by
  let g := fun p : ℝ × State => D.V (p,0)
  have hg : AnalyticAt ℝ g 0 :=
    D.analytic.comp (f := fun p => (p,0)) (analyticAt_id.prod analyticAt_const)
  have hn : ¬∀ᶠ x in 𝓝 (0 : State), g (0,x) = 0 := by
    intro he
    have ht := F.vertical.continuous.continuousAt (x := 0) |>.tendsto
    rw [map_zero] at ht
    have ht' : Tendsto (fun t => (F.vertical t,(0:Plane))) (𝓝 0) (𝓝 0) :=
      ht.prodMk_nhds tendsto_const_nhds
    obtain ⟨t,ht₀,ht₁,ht₂⟩ :=
      (Eventually.and (self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))
        (((ht.eventually he).and (ht'.eventually D.center)).filter_mono nhdsWithin_le_nhds)).exists
    change F.Z (g (0,F.vertical t)) = F.Z (F.vertical t) at ht₂
    rw [ht₁,map_zero,vertical_apply,Z_point] at ht₂
    exact (show 0 < t from ht₀).ne ht₂
  obtain ⟨w,hw,a,ha₀,ha,her,hnz⟩ := hst.detect hX hg hn D.k
  let A := fun s : ℝ => ((s,a s),(0:Plane))
  have ha' : AnalyticAt ℝ A 0 := (analyticAt_id.prod ha).prod analyticAt_const
  have he₀ : A 0 = 0 := by simp [A,ha₀]
  have ht := ha'.continuousAt.tendsto
  rw [he₀] at ht
  have hy := (show AnalyticAt ℝ D.y (A 0) by rw [he₀]; exact D.ana).comp ha'
  have hw' := D.family.arc hy (by rw [Function.comp_apply, he₀, D.zero])
  have hv := (show AnalyticAt ℝ D.V (A 0) by rw [he₀]; exact D.analytic).comp ha'
  obtain ⟨n,v,hv₀,hv'⟩ := Leading.exists_of_nonzero hv hnz
  have hp : F.P v = 0 := by
    have hproj := hv'.clm (A := fun _ => F.P) analyticAt_const
    exact hproj.unique ((Leading.zero n).congr (by
      filter_upwards [ht.eventually D.hit] with s hs
      exact hs.symm))
  have hz : F.Z v ≠ 0 := by
    intro he
    apply hv₀
    simpa [he,hp] using (F.coord_add v).symm
  refine ⟨v,⟨D.k+n,Nat.add_pos_left D.pos n,_,hw.append hw',?_⟩,hp,hz⟩
  have hs : Leading D.k (fun s => s^D.k) (1:ℝ) :=
    ⟨fun _ => 1, analyticAt_const,rfl,by simp⟩
  have hlead := hs.smul hv'
  rw [one_smul] at hlead
  apply hlead.congr
  filter_upwards [her,ht.eventually D.realize] with s he hr
  rw [System.run_append,he,System.run_pull]
  exact hr.symm

/-- Lemma 2.4. The detection argument uses the identity theorem and the
density of actual vertex schedules. It does not require a prior rank theorem. -/
theorem Horizontal.transverse (h : F.Horizontal X) (hst : X.STLC) (hX : X.drift 0 = 0) :
    X.WordCone (F.point 0 1) ∨ X.WordCone (F.point 0 (-1)) := by
  obtain ⟨D⟩ := h.correction
  obtain ⟨v,hv,hp,hz⟩ := D.axis hst hX
  have he : F.vertical (F.Z v) = v := by
    simpa only [hp, map_zero, zero_add] using F.coord_add v
  have hh : X.WordCone (F.vertical (F.Z v)) := he.symm ▸ hv
  rcases lt_or_gt_of_ne hz with hn|hp'
  · right
    have h' := hh.smul (neg_pos.mpr (inv_lt_zero.mpr hn)).le
    rwa [← map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hz, vertical_apply] at h'
  · left
    have h' := hh.smul (inv_pos.mpr hp').le
    rwa [← map_smul, smul_eq_mul, inv_mul_cancel₀ hz, vertical_apply] at h'

end Frame
end STLC3
