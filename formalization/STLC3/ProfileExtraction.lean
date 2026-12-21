/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CompactProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {α β : Type} {u : Ultrafilter α} {v : Ultrafilter β}
  {n : ℕ} {t w : ℝ} {r : (α × β) × ℝ → ℝ}

/-- The same compact family represents each sufficiently short
profile, with the threshold preceding the radius. -/
def Pattern.On (D : Pattern) (v : Ultrafilter β) (f : β × ℝ → ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ a in v, ∀ w ∈ Icc 0 δ, D.Writes (fun t => f (a,t)) w

theorem CommonForm.pattern (h : CommonForm u v r)
    (ht : ∀ᶠ i in u, Tendsto (Preparation.fibre r i) (box v ℝ) (𝓝 1)) :
    ∃ D : Pattern, ∀ᶠ i in u, D.On v (Preparation.fibre r i) := by
  have hb : OnCurves u v (fun z => r z ∈ Icc (1/2) 2) := by
    filter_upwards [ht] with i hi
    exact hi.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨d,hd,hg⟩ := h
  obtain ⟨e,he,hle,hf⟩ := narrow hb hd
  have hp : ∀ᶠ z in box (tower u v) ℝ, 1/2 ≤ zoom e r z ∧ |zoom e r z| ≤ 2 := by
    filter_upwards [hf] with z hz
    have hh : zoom e r z ∈ Icc (1/2) 2 := hz
    exact ⟨hh.1,(abs_of_pos ((by norm_num : (0:ℝ) < 1/2).trans_le hh.1)).trans_le hh.2⟩
  have hP := (hg.shrink he hle).normalize (hp.mono fun _ hz => hz.2)
  have h₀ := (box_zero (tower u v) ℝ).eventually hp
  obtain ⟨D,δ,hδ,hD⟩ := pack_pattern (pack_sqrt_nonzero hP (by norm_num : (0:ℝ) < 1/2)
    (h₀.mono fun _ hz => hz.1))
  obtain ⟨b,hb,hb'⟩ := box_bound hp
  let c := min δ (b/2)
  have hc : 0 < c := lt_min hδ (half_pos hb)
  refine ⟨D,?_⟩
  filter_upwards [tower_iff.mp hD,tower_iff.mp hb'] with i hi hi'
  refine ⟨e i*c,mul_pos (he _) hc,?_⟩
  filter_upwards [hi,hi'] with a ha ha' w hw
  have hs : w/e i ∈ Icc 0 c := ⟨div_nonneg hw.1 (he _).le,
    (div_le_iff₀ (he _)).mpr (by rw [mul_comm]; exact hw.2)⟩
  obtain ⟨x,hx,heq⟩ := ha _ ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  refine ⟨x,hx,?_⟩
  intro s hs'
  have hss : ‖w/e i*s‖ < b := by
    rw [Real.norm_of_nonneg (mul_nonneg hs.1 hs'.1)]
    exact (mul_le_of_le_one_right hs.1 hs'.2).trans_lt
      ((hs.2.trans (min_le_right _ _)).trans_lt (half_lt_self hb))
  have hz := (by norm_num : (0:ℝ) ≤ 1/2).trans (ha' _ hss).1
  have hh := heq s hs'
  dsimp only at hh
  rw [Real.sq_sqrt hz] at hh
  simpa only [Preparation.fibre,zoom,smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (he i).ne']
    using hh

end Tame.Preparation
end STLC3
