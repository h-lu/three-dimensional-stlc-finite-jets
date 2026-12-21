/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SecantLevels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Radius

lemma known_fibre {f : E × ℝ → ℝ} (h : Func f) (x : E) :
    one.known (fun r => f (x,r)) :=
  (h one ((one.tuple_const x).prod regular.point)).scalar

lemma Laurent.smaller {f : ℝ → ℝ} {d : ℕ} {k : ℤ} (h : Laurent f d k)
    {p : ℝ} (hp : p < (k:ℝ)/d) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), |f r| ≤ r^p := by
  obtain ⟨_,_,hl⟩ := h.scaled
  have ht := (lower_exponent hl hp).abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually_le_const one_pos,self_mem_nhdsWithin] with r hr h₀
  rw [abs_div,abs_of_pos (Real.rpow_pos_of_pos h₀ _),div_le_iff₀ (Real.rpow_pos_of_pos h₀ _),
    one_mul] at hr
  exact hr

/-- One positive power works for all finite fibre limits, with a
radius threshold depending on the parameter. -/
theorem convergence {f : E × ℝ → ℝ} (h : Func f) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ x a, Tendsto (fun r => f (x,r)) (𝓝[>] (0:ℝ)) (𝓝 a) →
      ∀ᶠ r in 𝓝[>] (0:ℝ), |f (x,r)-a| ≤ r^(δ:ℝ) := by
  have v := Func.fst (E := E × ℝ) (F := ℝ)
  have hh := (h.comp ((Func.fst.comp v).prod Func.snd)).sub (Func.snd.comp v)
  obtain ⟨d,hd,_,he⟩ := uniform hh
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (by positivity : (0:ℚ) < 1/d)
  refine ⟨δ,hδ,?_⟩
  intro x a ht
  rcases he (x,a) with hz|⟨k,_,hl⟩
  · filter_upwards [hz,self_mem_nhdsWithin] with r hr h₀
    change f (x,r)-a = 0 at hr
    rw [hr,abs_zero]
    exact (Real.rpow_pos_of_pos h₀ _).le
  have hk := hl.positive (by simpa using ht.sub_const a)
  have hi : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  exact hl.smaller ((show (δ:ℝ) < 1/d by simpa only [Rat.cast_div,Rat.cast_one,
      Rat.cast_natCast] using (Rat.cast_lt.mpr hδ' : (δ:ℝ) < ((1/d:ℚ):ℝ))).trans_le
    (div_le_div_of_nonneg_right hi (by positivity)))

end Radius
end Tame
end STLC3
