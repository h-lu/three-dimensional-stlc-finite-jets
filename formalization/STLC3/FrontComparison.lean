/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrontChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Frame
open Tame
variable {F : Frame} {a : ℝ} {p q : State}

lemma gain_func (F : Frame) (a : ℝ) : Func (fun z : State × State => F.gain a z.1 z.2) := by
  have hz := Func.linear F.Z
  have hp := Func.linear F.P
  exact ((hz.comp Func.snd).sub (hz.comp Func.fst)).sub
    ((Func.const a).mul ((hp.comp Func.fst).sub (hp.comp Func.snd)).norm)

lemma gain_jump (ha : 0 < a) (h : 0 < F.gain a p q) :
    0 < F.Z (q-p) ∧ ‖q-p‖ ≤ F.invNorm * (a⁻¹ + 1) * F.Z (q-p) := by
  unfold gain at h
  have hp : a*‖F.P (q-p)‖ < F.Z (q-p) := by
    rw [map_sub,map_sub,norm_sub_rev]
    linarith
  have hq := (mul_nonneg ha.le (norm_nonneg _)).trans_lt hp
  refine ⟨hq,?_⟩
  have hh := F.norm_point (F.P (q-p)) (F.Z (q-p))
  rw [F.point_coord,abs_of_pos hq] at hh
  rw [mul_assoc,add_mul,one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add ((le_inv_mul_iff₀ ha).mpr hp.le) le_rfl) F.invNorm_nonneg)

end Frame

namespace System
open Tame

variable {m : ℕ} {X : System m} {F : Frame} {R : ℝ} {S U : ℝ → Set State}

namespace Front

/-- Two possibly different finite families of endpoints can be compared
even if realizing the sources involves arbitrary measurable controls.
The time scale is external to both families. -/
theorem compare (h : X.Front F.Z R S) {H : ℝ} (h' : X.opposite.Front (-F.Z) H U)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, ∀ y ∈ U t, F.gain a x y ≤ 0 := by
  by_contra hn
  have hb : ∃ᶠ t in 𝓝[>] (0:ℝ), ∃ x ∈ S t, ∃ y ∈ U t, 0 < F.gain a x y := by
    intro hneg
    apply hn
    filter_upwards [hneg] with t ht x hx y hy
    exact le_of_not_gt fun hg => ht ⟨x,hx,y,hy,hg⟩
  obtain ⟨q,hq,he⟩ := choose_pair h.tame h'.tame ((Func.const 0).lt (F.gain_func a)) hb
  obtain ⟨C,hc,h₁⟩ := h.budget
  obtain ⟨D,hd,h₂⟩ := h'.budget
  let c := F.invNorm * (a⁻¹ + 1)
  let M := max (max R H) c
  have hm : 0 ≤ M := le_trans (mul_nonneg F.invNorm_nonneg (by positivity)) (le_max_right _ _)
  have hR : R ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hH : H ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hfun := (Func.linear F.Z).comp
    ((Func.snd (E := State) (F := State)).sub Func.fst)
  let A := (C+D)*(1+‖F.Z‖)
  refine Ray.no_positive_cost ho hX hf hm (hfun Radius.one hq).scalar
    (by unfold A; positivity : 0 < A) ?_
  filter_upwards [he,h₁,h₂] with t ht hx hy
  let p := (q t).1
  let r := (q t).2
  obtain ⟨hp,hp'⟩ := hx p ht.1
  obtain ⟨hr,hr'⟩ := hy r ht.2.1
  obtain ⟨hz,hj⟩ := Frame.gain_jump ha ht.2.2
  refine ⟨hz,?_⟩
  intro ε hε
  obtain ⟨s,d,hs,hs'⟩ := hp' _ (half_pos hε)
  obtain ⟨u,e,hu,hu'⟩ := hr' _ (half_pos hε)
  have hi : X.Route F.Z M p r 0 (F.Z (r-p)) 0 :=
    Route.jump (hj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le)) hz.le
  have hv : X.Route F.Z M r 0 u e (ε/2) := by
    simpa only [opposite_opposite,neg_neg] using (hu.widen hH).reflect
  have hh := (((hs.widen hR).join hi).join hv).compensated
  rw [add_zero,add_zero,add_halves] at hh
  refine ⟨_,_,hh,?_,?_⟩
  · change F.Z (r-p) ≤ _
    linarith only [hs.mass_nonneg,hu.mass_nonneg]
  have hle := (le_abs_self (F.Z (r-p))).trans ((F.Z.le_opNorm (r-p)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le r p).trans (add_le_add hr hp)) (norm_nonneg _)))
  unfold A
  linarith only [hs',hu',hle]

end Front
end System
end STLC3
