/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open SecondOrder Module

namespace Times
variable {m n : ℕ} {X : System m} {F : Frame} {l r : ℝ}
    {i : Fin n → Label m} {ρ v : Times n} {ι : Type*} [Fintype ι]
    {j : ι ↪ Fin n}
variable {q : EuclideanSpace ℝ ι → State} {g : EuclideanSpace ℝ ι → (Plane →L[ℝ] ℝ)} {t : EuclideanSpace ℝ ι → Times n}
    {Q : EuclideanSpace ℝ ι →L[ℝ] State} {P : EuclideanSpace ℝ ι →L[ℝ] (Plane →L[ℝ] ℝ)} {A : EuclideanSpace ℝ ι →L[ℝ] Times n}

variable (h : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ ι), Critical F i X l (adjust j ρ r y) (q y) (g y) (t y))
    (hq : HasFDerivAt q Q 0) (hg : HasFDerivAt g P 0) (ht : HasFDerivAt t A 0)

include h hq hg ht

/-- Differentiated stationarity on the simultaneous kernel of the
initial-point and normal variations. -/
theorem price_hessian {w : EuclideanSpace ℝ ι} (hw : Q w = 0) (hp : P w = 0) (hv : Active (t 0) v) :
    F.H (g 0) (endpoint i X (q 0)) (t 0) (A w) v =
      -(l*r) * inner ℝ w (select j v) := by
  have hx : Q.prod P w = 0 := by
    rw [ContinuousLinearMap.prod_apply,hw,hp]
    rfl
  have he := frozen (hq.prodMk hg) ht h.self_of_nhds.scalar hx v
  have hd := ((hasDerivAt_id' (0:ℝ)).mul_const (-(l*r)*inner ℝ w (select j v))).const_add
    (-(l*charge ρ v))
  rw [one_mul] at hd
  apply he.unique
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [(along_tendsto (0 : EuclideanSpace ℝ ι) w).eventually h,
    (along_tendsto (0 : EuclideanSpace ℝ ι) w).eventually (hv.near ht.continuousAt)] with s hs hs'
  have hy := hs.first v hs'
  rw [adjust_charge,zero_add,real_inner_smul_left] at hy
  change gradient (scalarEnd F i X) v ((q (0 + s • w),g (0 + s • w)),t (0 + s • w)) = _
  rw [zero_add]
  linarith

/-- Pointwise form of the selected-coordinate bound of §13. The
only derivative bound needed is for the selected rows of A. -/
theorem subh_point (hl : 0 < l) (hr : 0 < r) {C : ℝ} (hC : 0 < C)
    (ha : ∀ w, ‖select j (A w)‖ ≤ C * ‖w‖) :
    ∃ G : Submodule ℝ (EuclideanSpace ℝ ι), Fintype.card ι ≤ finrank ℝ G + 7 ∧
      ∀ v, Active (t 0) v → F.horizontalDeriv (endpoint i X (q 0)) (t 0) v = 0 →
        l*r * ‖G.starProjection (select j v)‖^2 ≤
          C * F.H (g 0) (endpoint i X (q 0)) (t 0) v v := by
  let Y := F.horizontalDeriv (endpoint i X (q 0)) (t 0)
  let G := seven Q P (Y.comp A)
  let K := kernelSpace (t 0) Y
  have h₀ := h.self_of_nhds
  refine ⟨G,by simpa using rank_seven Q P (Y.comp A),?_⟩
  have hb := projected_lower (F.H (g 0) (endpoint i X (q 0)) (t 0))
    A (select j) K G (mul_pos hl hr) hC (F.H_symm (g 0) h₀.time)
    (fun u hu => h₀.second u hu.1 hu.2)
    (fun w hw => ⟨active_diff ht (h.mono (fun _ hy => hy.pos)) w,(mem_seven.mp hw).2.2⟩)
    (fun _ hw _ hu => price_hessian h hq hg ht (mem_seven.mp hw).1 (mem_seven.mp hw).2.1 hu.1)
    (fun w _ => ha w)
  exact fun v hv hy => hb v ⟨hv,hy⟩

end Times
end STLC3
