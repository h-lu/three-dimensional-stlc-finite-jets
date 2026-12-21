/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.DefectTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Singular
open Average
variable {d N k : ℕ} {C t r u v δ : ℝ} {B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ}
    {W : ℝ → Track} {p q : Track}

open Tame Tame.Radius RayHeight
variable {A : ℝ × ℝ → ℝ} {h a : ℝ → ℝ} {x y z : ℝ}

namespace Missing
variable (H : Missing A)

lemma ratio (hf : FiniteGerm f) :
    ∃ y : ℝ, y ∈ Ico (-2) 0 ∧
      Tendsto (fun z => (z.2 - f z.1) / defect A f z.1) H.band (𝓝 y) := by
  obtain ⟨y,hy,hh⟩ := H.toLaw.improve hf (H.missing hf)
  refine ⟨y,hy,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht := (hh.comp H.fst).abs.const_mul 8
  rw [abs_zero,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [H.mem (H.toLaw.finite_shift hf y),H.fst.eventually (H.missing hf)]
    with z hs he
  change |z.2 - shift A f y z.1| ≤ 8 * |defect A (shift A f y) z.1| at hs
  rw [Real.norm_eq_abs,show (z.2-f z.1)/defect A f z.1-y =
      (z.2-shift A f y z.1)/defect A f z.1 by unfold shift; field_simp; ring,
    abs_div,Function.comp_apply,abs_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (abs_nonneg _)

lemma limit : ∃ b : ℝ, Tendsto Prod.snd H.band (𝓝 b) := by
  have hf := FiniteGerm.const 0
  obtain ⟨y,_,hy⟩ := H.ratio hf
  obtain ⟨a,ha⟩ := (H.toLaw.residual hf).finite
  refine ⟨y*a,(hy.mul (ha.comp H.fst)).congr' ?_⟩
  filter_upwards [H.fst.eventually (H.missing hf)] with z hz
  rw [sub_zero,Function.comp_apply,div_mul_cancel₀ _ hz]

lemma scale (hf : one.known f) :
    ∃ g y, one.known g ∧ (∀ᶠ s in 𝓝[>] (0:ℝ), g s ≠ 0) ∧ y ≠ 0 ∧
      Tendsto (fun z => (z.2 - f z.1)/g z.1) H.band (𝓝 y) := by
  by_cases he : FiniteGerm f
  · obtain ⟨y,hy,ht⟩ := H.ratio he
    exact ⟨_,y,(H.toLaw.residual he).known,H.missing he,hy.2.ne,ht⟩
  have hn := (finite_cases hf).resolve_left fun hz =>
    he ⟨hf,0,tendsto_const_nhds.congr' (EventuallyEq.symm hz)⟩
  have hu := (one.either (one.abs hf) (hn.mono fun _ h => abs_pos.mpr h)).resolve_left
    (fun ⟨c,hc⟩ => he (FiniteGerm.of_bound hf (hc.eventually_le_const (lt_add_one c))))
  have ht : Tendsto (fun s => (f s)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun s => by rw [Real.norm_eq_abs,abs_inv];exact le_rfl)
      hu.inv_tendsto_atTop
  obtain ⟨b,hb⟩ := H.limit
  refine ⟨_,(-1:ℝ),hf,hn,by norm_num,?_⟩
  have hl := (hb.mul (ht.comp H.fst)).sub_const 1
  rw [mul_zero,zero_sub] at hl
  refine hl.congr' ?_
  filter_upwards [H.fst.eventually hn] with z hz
  rw [Function.comp_apply,sub_div,div_self hz,div_eq_mul_inv]

theorem immediate : Immediate H.over Prod.snd := by
  rintro c ⟨f,hf,he⟩
  obtain ⟨g,y,hg,hp,hy,ht⟩ := H.scale hf
  rcases one.dichotomy (one.const 0) hg with h|h
  · refine ⟨_,y,one.pull_known H.fst hg,H.fst.eventually (p := fun s => 0 < g s) ?_,hy,ht.congr' ?_⟩
    · exact (h.and hp).mono fun _ hs => lt_of_le_of_ne hs.1 hs.2.symm
    filter_upwards [he] with z hz
    rw [← hz]; rfl
  refine ⟨_,-y,one.pull_known H.fst (one.neg hg),H.fst.eventually
    (h.mono fun _ hs => neg_pos.mpr hs),neg_ne_zero.mpr hy,ht.neg.congr' ?_⟩
  filter_upwards [he] with z hz
  rw [← hz,div_neg]; rfl

end Missing
end Singular
end STLC3
