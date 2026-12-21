/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BoxPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector.View
open Turn Crossing
variable {m : ℕ} {X : System m} {F : Frame} {H : Fan F X} (V : View H)

lemma reflected : ∀ᶠ q in 𝓝 (0:State), ∀ z w,
    |det (fderiv ℝ V.π q z) (fderiv ℝ V.π q w)| =
    |det (fderiv ℝ V.box.π q z) (fderiv ℝ V.box.π q w)| := by
  have step (g : State → ℝ) (t : ℝ) (q : State) (hg : AnalyticAt ℝ g q) :
      fderiv ℝ (fun q => t*g q) q = t • fderiv ℝ g q :=
    (hg.differentiableAt.hasFDerivAt.const_smul t).fderiv
  filter_upwards [V.box.first.analytic.eventually_analyticAt,
    V.box.second.analytic.eventually_analyticAt,V.first.analytic.eventually_analyticAt,
    V.second.analytic.eventually_analyticAt] with q hx hy hx' hy' z w
  have h₁ : fderiv ℝ V.x q = Fan.sign V.sx • fderiv ℝ V.box.D.Y.T q := step _ _ q hx
  have h₂ : fderiv ℝ V.y q = Fan.sign V.sy • fderiv ℝ V.box.D.Y.A q := step _ _ q hy
  simp only [π,Box.π,plane_deriv hx' hy',plane_deriv hx hy,det,plane_fst,plane_snd,h₁,h₂,
    smul_apply,smul_eq_mul]
  rw [show ∀ a b c d x y : ℝ, x*a*(y*b)-y*c*(x*d)=x*y*(a*b-c*d) by intros; ring,
    abs_mul,abs_mul,Fan.sign_abs,Fan.sign_abs,one_mul,one_mul]

end FastSector.View

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace GroupWord
variable (G : GroupWord f κ N) (V : View H) {x y : Fin N} {e : κ}

lemma box_area_abs (x : Fin N) (hu : Inside u) :
    |Node.areaAt f V (G.idx x) (G.time x u)| = |G.area V x u| := by
  rw [Node.areaAt,G.box_area V x hu,← along_abs,← along_abs,along_eq]
  filter_upwards [(G.raw_limit x hu).eventually V.reflected] with s hs
  rw [abs_mul,abs_mul]
  exact congrArg (|s| * ·) (hs _ _)

lemma box_crossing (A : f.Scene b α μ R k) (x : Fin N) (hu : Inside u) :
    mag tiny (fun s => F.P (G.raw.q x u s)) * G.raw.charge ≲ₐ G.area V x u := by
  obtain ⟨C,_,ht⟩ := A.strong_projection (G.live x) V.box.analytic V.box.vertical V.box.area
  apply ((same _).mul (G.charge_cost x)).trans
  rw [mag,← along_mul,G.box_area V x hu]
  apply Slot.limited (C := C)
  filter_upwards [G.on x hu,ht.filter_mono tiny_le] with s hs he
  rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact he _ hs

end GroupWord
end Hierarchy.Family

end STLC3
