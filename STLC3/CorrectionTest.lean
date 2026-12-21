/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReverseCone
public import STLC3.HeightPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {e : Plane} {a : ℝ}

namespace Study

variable {A : Study} {r p q z w u v t h d R C : ℝ} {x y : State}

variable {b : ℝ} {f g : ℝ → ℝ}


def Contains (A : Study) (X : System m) (N : ℕ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ X.paths N t, A.left (t,0,0,x)

lemma Contains.mono {n N : ℕ} (h : A.Contains X N) (hn : n ≤ N) : A.Contains X n := by
  filter_upwards [h] with t ht x hx
  obtain ⟨w,hw,hp,he,hx⟩ := hx
  exact ht x ⟨w,hw.trans hn,hp,he,hx⟩

theorem source_upper (ha : A.Valid X) {N : ℕ} (h : A.Contains X N)
    (hf : Puiseux f) (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝[>] (0:ℝ),
      ∃ x ∈ X.paths N ε, A.frame.P x = q • A.dir ∧ A.frame.Z x < f q) :
    A.Upper f := by
  obtain ⟨R,C,b,r,hs⟩ := ha.range
  apply Eventually.frequently
  filter_upwards [h,Ioo_mem_nhdsGT hs.radius,small_height hf hs.radius]
    with ε hε ht hlim
  obtain ⟨q,⟨x,hx,hp,hz⟩,hq⟩ := ((hh ε ht.1).and (Ioo_mem_nhdsGT ht.1)).exists
  let he := A.atRay q (f q)
  have h₁ : A.frame.gain A.price x he ∈ A.gains ε 0 q 0 (f q) :=
    ⟨ε,right_mem_Icc.mpr ht.1.le,x,he,by rw [at_zero]; exact hε _ hx,
      ha.right.hold _ ht.1.le _ _,rfl⟩
  have h₂ := le_csSup ⟨_,hs.upper ⟨ht.1.le,ht.2.le⟩ (left_mem_Icc.mpr hs.radius.le)
    ⟨hq.1.le,hq.2.le.trans ht.2.le⟩ (by simpa using hs.radius.le)
    (hlim _ ⟨hq.1.le,hq.2.le⟩)⟩ h₁
  refine ⟨q,hq,1,right_mem_Ioc.mpr one_pos,?_⟩
  rw [outward,mul_one,sub_self,zero_mul,hf.zero]
  apply lt_of_lt_of_le _ h₂
  simpa [he,Frame.gain,hp] using (sub_pos.mpr hz)

theorem correction_upper (X : System m) (F : Frame) (e : Plane) (h : F.Horizontal X) :
    ∃ N : ℕ, ∃ a : ℝ, 1 < a ∧ ∀ (A : Study), A.frame = F → A.dir = e → A.Valid X →
      A.Contains X N → ∀ β : ℚ, 1 < β → (β:ℝ) < a → A.Upper (fun r => r^(β:ℝ)) := by
  obtain ⟨k,N,hk,hm⟩ := h.move
  obtain ⟨C,D,hc,_,he⟩ := hm (‖e‖+1) (by positivity)
  have hk' : 0 < (k:ℝ)⁻¹ := by positivity
  refine ⟨N,1+(k:ℝ)⁻¹,by linarith,?_⟩
  intro A hF hdir ha hA β hβ hβ'
  apply source_upper ha hA (Puiseux.power (zero_lt_one.trans hβ))
  intro ε hε
  have ht := (power_zero hk').const_mul C
  rw [mul_zero] at ht
  filter_upwards [he,ht.eventually_le_const hε,power_lt hβ' D,self_mem_nhdsWithin]
    with q hq ht hh hp
  change 0 < q at hp
  obtain ⟨x,hx,hx',hz⟩ := hq 0 (by rw [norm_zero]; positivity) (q • e)
    (by rw [norm_smul,Real.norm_of_nonneg hp.le]; linarith)
  obtain ⟨w,hw,hp',ht',hy,_⟩ := hx
  refine ⟨x,⟨w,hw,hp',ht'.trans ht,hy⟩,by rwa [hF,hdir],?_⟩
  rw [map_zero,sub_zero] at hz
  rw [Real.rpow_add hp,Real.rpow_one,← mul_assoc] at hh
  rw [hF]
  exact ((le_abs_self _).trans hz).trans_lt hh

/-- Fix the required word length before the test family. -/
theorem bracket (X : System m) (F : Frame) (e : Plane) (h : F.Oriented X) :
    ∃ N : ℕ, ∃ β : ℚ, 1 < β ∧ ∀ (A : Study), A.frame = F → A.dir = e → A.Valid X →
      A.Contains X N → A.flip.Contains X.opposite N →
      A.Upper (fun r => r^(β:ℝ)) ∧ A.Lower (fun r => -r^(β:ℝ)) := by
  obtain ⟨n,a,ha,hu⟩ := correction_upper X F e h.horizontal
  obtain ⟨k,b,hb,hl⟩ := correction_upper X.opposite F.flip e h.flip.horizontal
  obtain ⟨β,hβ,hβ'⟩ := exists_rat_btwn (lt_min ha hb)
  have hβ₀ : 1 < β := by exact_mod_cast hβ
  refine ⟨max n k,β,hβ₀,?_⟩
  intro A hF hdir hA h₁ h₂
  refine ⟨hu A hF hdir hA (h₁.mono (le_max_left ..)) β hβ₀ (lt_min_iff.mp hβ').1,?_⟩
  have hv := hl A.flip (by simp [flip,hF]) hdir hA.flip (h₂.mono (le_max_right ..)) β hβ₀
    (lt_min_iff.mp hβ').2
  simpa only [Lower,neg_neg] using hv

end Study
end System
end STLC3
