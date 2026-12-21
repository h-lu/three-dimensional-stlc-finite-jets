/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UltraBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Scale
variable {Ω : Type} {U : Ultrafilter Ω} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : Ω → E} {D : Ω → E →L[ℝ] F} {s : Ω → ℝ}
    {a b c d : Value U}


/-- Norm recorded at all orders along U. -/
def mag (U : Ultrafilter Ω) (x : Ω → E) := along U (fun i => ‖x i‖)

omit [NormedSpace ℝ E] in
lemma mag_nn (U : Ultrafilter Ω) (x : Ω → E) : 0 ≤ mag U x :=
  along_nn.mpr (Eventually.of_forall fun _ => norm_nonneg _)

lemma mag_real (U : Ultrafilter Ω) (s : Ω → ℝ) : mag U s = |along U s| := by
  simp only [mag,Real.norm_eq_abs,along_abs]

omit [NormedSpace ℝ E] in
lemma mag_sub (U : Ultrafilter Ω) (x y : Ω → E) :
    mag U (fun i => x i - y i) ≤ mag U x + mag U y :=
  along_le.mpr (Eventually.of_forall fun _ => norm_sub_le _ _)

omit [NormedSpace ℝ E] in
lemma mag_add (U : Ultrafilter Ω) (x y : Ω → E) :
    mag U (fun i => x i + y i) ≤ mag U x + mag U y :=
  along_le.mpr (Eventually.of_forall fun _ => norm_add_le _ _)

lemma mag_smul (U : Ultrafilter Ω) (s : Ω → ℝ) (x : Ω → E) :
    mag U (fun i => s i • x i) = |along U s| * mag U x := by
  simp only [mag,norm_smul,Real.norm_eq_abs,along_mul,along_abs]

lemma mag_apply (U : Ultrafilter Ω) (D : Ω → E →L[ℝ] F) (x : Ω → E) :
    mag U (fun i => D i (x i)) ≤ mag U D * mag U x :=
  along_le.mpr (Eventually.of_forall fun i => (D i).le_opNorm (x i))

omit [NormedSpace ℝ E] in
lemma mag_bound (h : ∀ᶠ i in U, ‖x i‖ ≤ s i) : mag U x ≤ along U s := along_le.mpr h

omit [NormedSpace ℝ E] in
lemma mag_difference (h : mag U x ≲ₐ a) (g : mag U y ≲ₐ a) :
    mag U (fun i => x i - y i) ≲ₐ a :=
  (below (mag_nn _ _) (mag_sub _ _ _)).trans (h.add g)

omit [NormedSpace ℝ E] in
lemma mag_sum (h : mag U x ≲ₐ a) (g : mag U y ≲ₐ a) :
    mag U (fun i => x i + y i) ≲ₐ a :=
  (below (mag_nn _ _) (mag_add _ _ _)).trans (h.add g)

lemma mag_mul (h : mag U D ≲ₐ a) (g : mag U x ≲ₐ b) :
    mag U (fun i => D i (x i)) ≲ₐ a * b :=
  (below (mag_nn _ _) (mag_apply _ _ _)).trans (h.mul g)

lemma mag_eval (h : mag U D ≲ₐ a) (g : mag U x ≲ₐ 1) :
    mag U (fun i => D i (x i)) ≲ₐ a :=
  (below (mag_nn _ _) (mag_apply _ _ _)).trans (h.mul_bound g)

lemma mag_row {L : Ω → E →L[ℝ] ℝ} (h : mag U L ≲ₐ a) (g : mag U x ≲ₐ 1) :
    along U (fun i => L i (x i)) ≲ₐ a := by
  simpa only [mag_real,Dominated.abs_left] using mag_eval h g

lemma mag_clm {L : Ω → E →L[ℝ] ℝ} (h : mag U L ≲ₐ 1) (g : mag U x ≲ₐ a) :
    along U (fun i => L i (x i)) ≲ₐ a := by
  simpa only [mag_real,Dominated.abs_left,one_mul] using mag_mul h g

lemma Dominated.over (h : a ≲ₐ b) (hd : 1 ≲ₐ d) : a/d ≲ₐ b := by
  have hn : d ≠ 0 := by
    rintro rfl
    exact one_ne_zero hd.zero
  exact (h.trans (by simpa using hd.mul_left b)).div hn

lemma Dominated.unit_mul (h : a ≲ₐ 1) (g : b ≲ₐ c) : a*b ≲ₐ c :=
  (h.bounded b).trans g

lemma Dominated.swap (h : a*b ≲ₐ c) : b*a ≲ₐ c := by rwa [mul_comm]

lemma Dominated.right (h : a ≲ₐ b) (d : Value U) : a/d ≲ₐ b/d := by
  simp only [div_eq_mul_inv]
  exact h.mul_right _

lemma Dominated.abs_mul (h : a*b ≲ₐ c) : |a| * b ≲ₐ c := by
  simpa only [_root_.abs_mul,abs_abs,Dominated] using h

lemma Dominated.mul_abs (h : a*b ≲ₐ c) : a*|b| ≲ₐ c := by
  simpa only [_root_.abs_mul,abs_abs,Dominated] using h

end Scale
end STLC3
