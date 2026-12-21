/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WordCover
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


variable {m k : ℕ} {X : System m} {F : Frame}

lemma tendsto_root (hk : 0 < k) :
    Tendsto (fun d : ℝ => d ^ (k:ℝ)⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
  have hp : 0 < (k:ℝ)⁻¹ := by positivity
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [Real.zero_rpow hp.ne'] using
      (Real.continuousAt_rpow_const 0 _ (.inr hp.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with d hd
    exact Real.rpow_pos_of_pos (show 0 < d from hd) _

namespace Frame

/-- Choose the order from finitely many directions of X. For all germs
with these jets every compact subset of the open upper half-space is
covered after scaling, with word length bounded independently of scale. -/
theorem Horizontal.cover_order (h : F.Horizontal X) (hu : X.WordCone (F.point 0 1)) :
    ∃ k : ℕ, 0 < k ∧ ∀ Y : System m, X.SameJet Y k →
      ∀ K : Set State, IsCompact K → (∀ v ∈ K, 0 < F.Z v) → Y.Covers k K := by
  obtain ⟨n,hn,he⟩ := System.familyOrder_linear_jet (E := State) F.horizontal h
  obtain ⟨l,hl,hv⟩ := hu
  refine ⟨l*n,Nat.mul_pos hl hn,?_⟩
  intro Y hy K hK hpos
  apply System.compact_cover hK
  intro v hv'
  let A := fun y : State => v+y
  have ha : AnalyticAt ℝ A 0 := analyticAt_const.fun_add analyticAt_id
  have hp := he Y (hy.mono (Nat.le_mul_of_pos_left _ hl)) l hl (F.P ∘ A)
    ((F.P.analyticAt _).comp ha)
  have hz : Y.AtOrder (l*n) (F.vertical 1) := by
    rw [Nat.mul_comm]
    exact (hy.atOrder (Nat.le_mul_of_pos_right _ hn) hv).mul hn
  have h₁ : 0 < (F.Z ∘ A) 0 := by simpa [A] using hpos v hv'
  have h₂ := hz.vary (Nat.mul_pos hl hn) ((F.Z.analyticAt _).comp ha) h₁
  have hh := hp.add h₂
  have heq (q : State) : F.horizontal (F.P q) + F.Z q • F.vertical 1 = q := by
    rw [← map_smul,smul_eq_mul,mul_one,coord_add]
  simpa only [Function.comp_apply,heq,A] using hh

def Slab (F : Frame) (A d : ℝ) : Set State :=
  {v | ‖F.P v‖ ≤ A*d ∧ d/2 ≤ F.Z v ∧ F.Z v ≤ 3*d/2}

lemma slab_compact (F : Frame) (A : ℝ) : IsCompact (F.Slab A 1) := by
  have he : F.Slab A 1 = F.symm '' (closedBall (0:Plane) A ×ˢ Icc ((1:ℝ)/2) (3/2)) := by
    ext v
    constructor
    · rintro ⟨hp,hz⟩
      exact ⟨(F.P v,F.Z v),⟨by simpa using hp,by simpa [mem_Icc] using hz⟩,F.point_coord _⟩
    · rintro ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
      change ‖F.P (F.point x z)‖ ≤ _ ∧ _ ≤ F.Z (F.point x z) ∧ F.Z (F.point x z) ≤ _
      simpa [mem_Icc] using And.intro hx hz
  rw [he]
  exact ((isCompact_closedBall _ _).prod isCompact_Icc).image F.symm.continuous

lemma slab_scale {A d : ℝ} (hd : 0 < d) {v : State} (hv : v ∈ F.Slab A d) :
    d⁻¹ • v ∈ F.Slab A 1 := by
  obtain ⟨hx,hz,hz'⟩ := hv
  simp only [Slab,mem_ofPred_eq,map_smul,smul_eq_mul,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hd).le,mul_one,inv_mul_le_iff₀ hd,le_inv_mul_iff₀ hd]
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Proposition 2.3(2), including matching jets, for the entire closed slab. -/
theorem Horizontal.slab (h : F.Horizontal X) (hu : X.WordCone (F.point 0 1)) :
    ∃ k : ℕ, 0 < k ∧ ∀ Y : System m, X.SameJet Y k → ∀ A : ℝ, 0 < A →
      ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ v ∈ F.Slab A d,
        Y.ByWord N (C*d^(k:ℝ)⁻¹) 0 v := by
  obtain ⟨k,hk,he⟩ := h.cover_order hu
  refine ⟨k,hk,?_⟩
  intro Y hy A _
  have hpos (v) (hv : v ∈ F.Slab A 1) : 0 < F.Z v := (by norm_num : (0:ℝ) < 1/2).trans_le hv.2.1
  obtain ⟨N,C,hC,hc⟩ := he Y hy _ (F.slab_compact A) hpos
  refine ⟨N,C,hC,?_⟩
  filter_upwards [(tendsto_root hk).eventually hc,self_mem_nhdsWithin] with d hd h₀ v hv
  change 0 < d at h₀
  have hh := hd _ (slab_scale h₀ hv)
  rwa [Real.rpow_inv_natCast_pow h₀.le hk.ne',smul_inv_smul₀ h₀.ne'] at hh

end Frame
end STLC3
