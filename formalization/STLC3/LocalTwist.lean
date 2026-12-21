/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

open PlaneWeight Visit Sheet 
variable {w : PlaneWeight} {L : ℕ} {M : Value tiny} {y : Fin n}

namespace LocalPair
variable (A : LocalPair f C j j' w L)


abbrev factor (y : Fin n) := along tiny (A.d y)

lemma positive (hy : y ∈ Icc j j') : 0 < A.factor y := along_pos.mpr (A.pos _ hy)

lemma bracket : ∀ᶠ s in tiny,
    A.toScaledPair.dual (fun s => s^L) s (VectorField.lieBracket ℝ
      (fun x => A.U j (s,x)) (fun x => A.U j' (s,x)) 0) =
      A.d j s * A.d j' s * dot3 ((f.spot C j 1).p s)
        (VectorField.lieBracket ℝ (C.vector (i j)) (C.vector (i j')) ((f.spot C j 1).q s)) / s^L := by
  have ha := A.tracks j (left_mem_Icc.mpr A.lt.le)
  have hb := A.tracks j' (right_mem_Icc.mpr A.lt.le)
  filter_upwards [ha.bracket hb,A.source,A.paired] with s hh he hp
  rw [ScaledPair.dual,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    id_eq,hp,hh,he,← rowForm_apply,← rowForm_apply,map_smul,smul_eq_mul,div_eq_inv_mul]

lemma twist (hb : (f.spot C j 1).Basic) (hw : (f.spot C j 1).Fits w)
    (hc : Cutoff M L) (hm : (f.spot C j 1).mass ≲ₐ M) :
    A.factor j*A.factor j'*(f.twist j j' -
      (f.spot C j 1).bracket (C.vector (i j)) (C.vector (i j'))) ≪ₐ M ∧
    A.factor j'*f.interim j j' ≪ₐ M := by
  obtain ⟨p,hp⟩ := A.dual hb hw hc hm
  have hj := left_mem_Icc.mpr A.lt.le
  have hv := (A.skew_limit hp hj).sub ((A.bracket_limit hp hj).congr' A.bracket)
  rw [sub_self] at hv
  have ha := (infinitesimal.mpr hv).mul_right (grain^L)
  have he := (infinitesimal.mpr (A.between_limit hp)).mul_right (grain^L)
  let S := f.spot C j 1
  let E := (fun s => dot3 (S.p s)
    (VectorField.lieBracket ℝ (C.vector (i j)) (C.vector (i j')) (S.q s)))
  have hu : along tiny E = S.bracket (C.vector (i j)) (C.vector (i j')) := by
    apply along_eq.mpr
    filter_upwards with s
    simp only [Function.comp_apply,E,VectorField.lieBracket,dot3,Prod.fst_sub,Prod.snd_sub]
    ring
  change (A.factor j*A.factor j'*f.twist j j' / grain^L -
    A.factor j*A.factor j'*along tiny E / grain^L) * grain^L ≪ₐ 1*grain^L at ha
  change A.factor j'*f.interim j j' / grain^L * grain^L ≪ₐ 1*grain^L at he
  rw [hu,← sub_div,div_mul_cancel₀ _ (pow_ne_zero _ grain_pos.ne'),← mul_sub,one_mul] at ha
  rw [div_mul_cancel₀ _ (pow_ne_zero _ grain_pos.ne'),one_mul] at he
  exact ⟨ha.trans hc.1,he.trans hc.1⟩

end LocalPair
end Hierarchy.Family

end STLC3
