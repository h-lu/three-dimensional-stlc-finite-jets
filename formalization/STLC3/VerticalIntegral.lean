/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SideIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}

namespace Leg
variable {D E : Leg}

variable {P : Pattern C} {τ : Bool} 

namespace Phase
variable (L : D.Phase P i false M T)
include L


lemma integral (hg : ∀ w ∈ Icc (0:ℝ) 1, P.G (D.spot w) ≲ₐ R)
    (ht : ∀ w ∈ Icc (0:ℝ) 1, T*C.l₀ i (D.spot w) ≲ₐ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) (hp : (D.spot v).P C ≲ₐ R) :
    P.offset i T (D.spot u) - P.offset i T (D.spot v) ≪ₐ R := by
  have hb (z) (hz : z ∈ Icc (0:ℝ) 1) := L.p_bound (fun _ hw => hg _ (Ioo_subset_Icc_self hw))
    (fun _ hw => ht _ (Ioo_subset_Icc_self hw)) hz hv hp
  apply (L.offset_eq hu hu (hg _ hu) (ht _ hu)).1.reverse.step
  refine Faint.step ((L.anchored hu).small ?_ hu hv) (L.offset_eq hu hv (hg _ hv) (ht _ hv)).1
  intro w hw
  have hc := Ioo_subset_Icc_self hw
  apply (L.drive_rate hw (hb _ hc) (hg _ hc) (ht _ hc)).step
  rw [← sub_mul]
  exact (L.offset_eq hu hc (hg _ hc) (ht _ hc)).2.reverse.mul_bound (L.log_bound hw)

lemma cost_compare (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hy : (D.spot u).y ≲ₐ (D.spot v).y) :
    T*C.l₀ i (D.spot u) ≲ₐ T*C.l₀ i (D.spot v) :=
  (Pattern.unit_down C (L.basic _ hu) (L.basic _ hv) i (L.fix_x hv hu).upper hy).mul_left _

lemma profile_compare (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hy : (D.spot u).y ≲ₐ (D.spot v).y) :
    P.G (D.spot u) ≲ₐ P.G (D.spot v) :=
  P.level (L.basic _ hu) (L.basic _ hv) (L.fix_x hu hv) hy

end Phase
end Leg
end FastSector

end STLC3
