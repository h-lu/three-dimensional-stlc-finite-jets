/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.GuideBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Comparison
open Tame Tame.Preparation
variable {α β : Type} {U : Ultrafilter α} {V : Ultrafilter β}
    {x y z s t c d m : ℝ}
    {i : α} {r : β} {T : β → Track} {Y : α × β → Track}

variable {v u : β × ℝ → ℝ}


lemma product_zero {l : Filter α} {f a b : α → ℝ} {x : ℝ}
    (hf : Tendsto (fun z => f z / b z) l (𝓝 x))
    (hg : Tendsto (fun z => b z / a z) l (𝓝 0))
    (hb : ∀ᶠ z in l, b z ≠ 0) :
    Tendsto (fun z => f z / a z) l (𝓝 0) := by
  have he := hf.mul hg
  rw [mul_zero] at he
  exact he.congr' (hb.mono fun _ h => div_mul_div_cancel₀ h)

lemma width_derivative {f : β × ℝ → ℝ} {w a : β → ℝ}
    (hf : Bulk V f) (hw : ∀ᶠ i in V, w i ≠ 0)
    (ha : Tendsto (fun i => w i / a i) (V : Filter β) (𝓝 0))
    (hb : ∀ᶠ z in box V ℝ, |f z| ≤ 2*|w z.1|) :
    Tendsto (fun z => dot f z / a z.1) (box V ℝ) (𝓝 0) := by
  let g := fun z : β × ℝ => (w z.1)⁻¹ * f z
  have hp : Pack V g := by
    apply ((Bulk.scalar V ℝ (fun i => (w i)⁻¹)).mul hf).normalize (C := 2)
    filter_upwards [hb,tendsto_fst.eventually hw] with z h he
    rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr he),mul_comm]
    exact h
  obtain ⟨K,_,hk⟩ := pack_bounded (pack_dot hp)
  apply scaled_small (f := dot f) (C := K) (g := fun z => w z.1) (a := fun z => a z.1)
    (ha.comp tendsto_fst)
  filter_upwards [hk,tendsto_fst.eventually hw,hf.analytic] with z hk hn hd
  have h : dot g z = (w z.1)⁻¹ * dot f z :=
    (hd.differentiableAt.hasDerivAt.const_mul (w z.1)⁻¹).deriv
  rw [h,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hn),mul_comm] at hk
  exact hk

def drive (D : β → Row) (z : β × ℝ) := (D z.1).L z.2

/-- Scale comparison on the remaining narrow components. -/
structure Thin (V : Ultrafilter β) (T : β → Track) : Prop extends Strip V T where
  size : Stable V (width T)
  travel : Stable V (drive (rows T))
  positive : ∀ᶠ i in V, 0 < (T i).toRow.L 0
  ratio_width : Tendsto (fun i => width T (i,0) / (T i).toRow.L 0) (V : Filter β) (𝓝 0)
  ratio_fee : Tendsto (fun i => (T i).fee / (T i).toRow.L 0) (V : Filter β) (𝓝 0)

lemma Strip.width_pos (S : Strip V T) : ∀ᶠ i in V, 0 < width T (i,0) := by
  filter_upwards [(box_zero V ℝ).eventually S.band,(box_zero V ℝ).eventually S.choice,
    S.fee] with i hb ht hp
  change 0 < (T i).hi 0 - (T i).lo 0
  apply sub_pos.mpr
  obtain ⟨hl,hr⟩ := ht.1
  rcases hl.eq_or_lt with e|e
  · have hh := ht.2
    rw [← e] at hh
    exact False.elim ((hh.trans_le hb.left).not_ge (mul_le_of_le_one_left hp.le (by norm_num)))
  exact e.trans_le hr

end Comparison
end STLC3
