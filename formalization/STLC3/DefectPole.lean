/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RemoveSlope
public import STLC3.DefectChange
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


def delta (A : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (y : ℝ) (p : ℝ × ℝ) :=
  variation A f (defect A f) p.1 (y+p.2)

lemma delta_bound (H : Law A) (f : ℝ → ℝ) (hy : y ∈ Ico (-2) 0) :
    ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → |delta A f y p| ≤ 1 := by
  have he := H.variation_lip f (defect A f)
  rw [eventually_nhdsWithin_iff] at he
  have hh : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), |p.2| ≤ 2 :=
    continuousAt_snd.abs.eventually_le_const (by norm_num)
  filter_upwards [hh,continuousAt_fst.eventually he] with p hp he h
  have hl := he h (y+p.2) 0
  rw [show variation A f (defect A f) p.1 0 = 0 by simp [variation],sub_zero,sub_zero] at hl
  exact hl.trans (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),abs_le]
                     constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,hy.1,hy.2])

lemma delta_pole {V : ℝ × ℝ → ℝ} (hy : y ∈ Ico (-2) 0)
    (hV : ∀ z, AnalyticAt ℝ V (0,z)) (hg : AnalyticAt ℝ g 0)
    (hn : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f (s^d) ≠ 0)
    (he : ∀ᶠ s in 𝓝[>] (0:ℝ), defect A f (s^d) = g s ∧
      ∀ z : ℝ, |z| ≤ 8 → A (s^d,f (s^d)+defect A f (s^d)*z) = V (s,z)) :
    ∃ k, Pole (delta A f y) d k := by
  obtain ⟨k,a,ha,u,hu,h₀,hu'⟩ := Leading.exists_of_nonzero hg (by
    intro h
    obtain ⟨s,hs,ht,hz⟩ := (hn.and (he.and (h.filter_mono nhdsWithin_le_nhds))).exists
    exact hs (ht.1.trans hz))
  have ht := analytic_fst (0:ℝ × ℝ)
  have h₁ := (hV y).comp_of_eq (ht.prod
    ((analyticAt_const (v := y)).fun_add (analytic_snd _))) (by simp)
  have h₂ := (hV 0).comp_of_eq (ht.prod (analyticAt_const (v := (0:ℝ)))) rfl
  refine ⟨k,_,(h₁.fun_sub h₂).fun_div (hu.comp_of_eq ht rfl) (h₀.trans_ne ha),?_⟩
  have hh : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), |p.2| ≤ 2 :=
    continuousAt_snd.abs.eventually_le_const (by norm_num)
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [hh,continuousAt_fst.eventually he,continuousAt_fst.eventually hu']
    with p hp he hu ht
  have hv := (he ht).2 0 (by norm_num)
  rw [mul_zero,add_zero] at hv
  have h : |y+p.2| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,hy.1,hy.2]
  simp only [delta,variation,Function.comp_apply]
  rw [(he ht).2 _ h,hv,(he ht).1,hu,smul_eq_mul,← div_div,← mul_div_assoc, mul_div_cancel₀ _ (pow_pos ht k).ne']


theorem Missing.chart (H : Missing A) :
    ∃ (f : ℝ → ℝ) (y : ℝ) (d : ℕ) (B : ℝ × ℝ → ℝ),
      FiniteGerm f ∧ 0 < d ∧ AnalyticAt ℝ B 0 ∧ B 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 →
        correction A f (p.1^d) (y+p.2) = B p := by
  obtain ⟨f,d,V,r,g,hf,hd,hV,hr,hg,he⟩ := H.change
  obtain ⟨y,hy,hy'⟩ := H.toLaw.root_coefficient hf (H.missing hf)
  obtain ⟨k,hk⟩ := delta_pole hy hV hg ((powers hd).eventually (H.missing hf))
    (he.mono fun _ h => h.2)
  obtain ⟨D,hD,hD'⟩ := hk.remove hd (delta_bound H.toLaw f hy)
  let B := fun p : ℝ × ℝ => D p - 1 - (1+r p.1)*(y+p.2)
  have ha : AnalyticAt ℝ B 0 := (hD.fun_sub analyticAt_const).fun_sub
    ((analyticAt_const.fun_add (hr.comp_of_eq (analytic_fst _) rfl)).fun_mul
    (analyticAt_const.fun_add (analytic_snd _)))
  have hb : ∀ᶠ p in 𝓝 (0:ℝ × ℝ), 0 < p.1 → correction A f (p.1^d) (y+p.2) = B p := by
    rw [eventually_nhdsWithin_iff] at he
    filter_upwards [hD',continuousAt_fst.eventually he] with p hp hs h
    unfold correction B
    rw [← hp h, (hs h).1]; rfl
  refine ⟨f,y,d,B,hf,hd,ha,?_,hb⟩
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝[>] 0) (𝓝 (0:ℝ × ℝ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique (ha.continuousAt.tendsto.comp ht)
  refine (hy'.comp (powers hd)).congr' ?_
  filter_upwards [ht.eventually hb,self_mem_nhdsWithin] with s hs hp
  simpa only [add_zero] using! hs hp

end Singular
end STLC3
