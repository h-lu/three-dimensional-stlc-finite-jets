/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LoopTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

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

variable {M : Move} {k : ℕ} {V W : State} {Q : ℝ → State}

lemma changes_norm (u v h : ℝ) : ‖((u,v),h)‖ ≤ |u|+|v|+|h| := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  constructor
  · constructor <;> linarith [abs_nonneg u,abs_nonneg v,abs_nonneg h]
  exact le_add_of_nonneg_left (by positivity)

lemma height_scale {K l : ℝ} {g : Changes → ℝ}
    (hr : r ∈ Ioc 0 l) (hK : 0 < K) (ha : |a| ≤ K)
    (he : ∀ᶠ p in 𝓝 0, |g p - a*p.2| ≤ K*‖p‖^2)
    (hm : ∀ᶠ p in 𝓝 (0:Changes), A.Link M t (r+l*p.1.1) (z+l*p.1.2)
      (r+l*p.1.1+l*p.2) (z+l*p.1.2+l*g p)) :
    ∃ δ, A.Support M t r z a K δ := by
  have hl := hr.1.trans_le hr.2
  obtain ⟨δ,hδ,hh⟩ := nhds_basis_closedBall.mem_iff.mp (he.and hm)
  refine ⟨l*δ,hK,mul_pos hl hδ,ha,?_⟩
  intro u v h hd
  let p : Changes := l⁻¹ • ((u,v),h)
  have hp : l*‖p‖ ≤ |u|+|v|+|h| := by
    rw [show ‖p‖ = _ from norm_smul _ _,Real.norm_of_nonneg (inv_pos.mpr hl).le,
      mul_inv_cancel_left₀ hl.ne']
    exact changes_norm _ _ _
  obtain ⟨he,hm⟩ := hh (show p ∈ closedBall 0 δ by
    rw [mem_closedBall,dist_zero_right]
    exact le_of_mul_le_mul_left (hp.trans hd) hl)
  have h₁ : l*p.1.1 = u := mul_inv_cancel_left₀ hl.ne' _
  have h₂ : l*p.1.2 = v := mul_inv_cancel_left₀ hl.ne' _
  have h₃ : l*p.2 = h := mul_inv_cancel_left₀ hl.ne' _
  change A.Link M t (r+l*p.1.1) (z+l*p.1.2) (r+l*p.1.1+l*p.2) (z+l*p.1.2+l*g p) at hm
  rw [h₁,h₂,h₃] at hm
  refine ⟨_,hm,?_⟩
  rw [show z+v+l*g p-(z+v+a*h) = l*(g p-a*p.2) by rw [← h₃]; ring,
    abs_mul,abs_of_pos hl]
  calc
    _ ≤ l*(l*(K*‖p‖^2)) :=
      mul_le_mul hr.2 (mul_le_mul_of_nonneg_left he hl.le) (by positivity) hl.le
    _ = K*(l*‖p‖)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp _) hK.le

/-- The leading displacement scale l is at least r. Scaling back
the analytic estimate loses at most the factor 1/r. -/
theorem SplitLoop.support (D : A.SplitLoop M f) (ht : 0 < t)
    (hp : A.ProtectedRay M t f) (hd : A.dir ≠ 0) :
    ∃ K, ∀ b : ℝ, 0 < b → ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ a δ, A.Support M b r (f r) a K δ := by
  obtain ⟨k,hk,g,hg⟩ := D.heightGraph ht hp hd
  obtain ⟨K,hK,he⟩ := hg.estimate hp ht D.pos
  refine ⟨K,?_⟩
  intro b hb
  apply small_powers D.pos
  filter_upwards [hg.move b hb,he,Ioo_mem_nhdsGT one_pos] with s hm he hs
  obtain ⟨a,ha,he⟩ := he
  exact ⟨a,height_scale (g := fun p => g (s,p))
    ⟨pow_pos hs.1 _,pow_le_pow_of_le_one hs.1.le hs.2.le hk⟩ hK ha he hm⟩

theorem ContactSequence.no_split (H : ContactSequence A) (ha : A.Valid X) (hc : A.Divided)
    (ho : A.frame.Oriented X) (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall)
    (hm : M.Valid X A.frame.Z) (hd : A.dir ≠ 0) :
    ∀ᶠ i in atTop, IsEmpty (A.SplitLoop M (H.U i)) := by
  obtain ⟨t,ht,hp⟩ := H.protect ha hc ho hX hfail hm
  by_contra hn
  apply H.no_variations ha hc ho hX hfail hm
  have hi : ∃ᶠ i in atTop, Nonempty (A.SplitLoop M (H.U i)) := by
    intro hh
    exact hn (hh.mono fun _ h => ⟨fun x => h ⟨x⟩⟩)
  apply (hi.and_eventually hp).mono
  rintro i ⟨⟨D⟩,hp⟩ b hb
  obtain ⟨K,hK⟩ := D.support ht hp hd
  exact ⟨K,hK b hb⟩


end Study
end System
end STLC3
