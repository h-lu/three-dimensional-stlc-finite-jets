/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowPrimitive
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


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}

local notation "Ψ" => world (w := w) (L := L) (C := C)
local notation "δ₀" => V.δ w i

variable {A} {B : BoxTime → Space} {Φ : ℝ → Space → Space}

variable {D₁ : BoxTime → Space} {t : ℝ}

lemma explicit_of_group
    (hs : Differentiable ℝ (Function.uncurry Φ))
    (hz : ∀ p, Φ 0 p = p) (ha : ∀ a b p, Φ b (Φ a p) = Φ (a+b) p)
    (hv : ∀ p, HasDerivAt (fun u => Φ u p) (A.limit p) 0) : A.Explicit Φ := by
  refine ⟨hs.continuous,hz,ha,?_⟩
  intro r t hr
  have hh : HasDerivAt (fun u => Φ (u-t) (r t)) (A.limit (r t)) t := by
    simpa only [one_smul] using! (hv (r t)).scomp_of_eq t
      ((hasDerivAt_id' t).sub_const t) (sub_self _).symm
  have hd := (hs (-t,r t)).hasFDerivAt
  have hu := hd.comp_hasDerivAt_of_eq t (((hasDerivAt_id' t).neg).prodMk hh)
    (by simp [hz])
  have h₀ : fderiv ℝ (Function.uncurry Φ) (-t,r t) (-1,A.limit (r t)) = 0 := by
    apply hu.unique
    apply (hasDerivAt_const _ (Φ (-t) (r t))).congr_of_eventuallyEq
    filter_upwards with u
    simp only [Function.comp_apply,Function.uncurry,Pi.neg_apply,ha]
    rw [show u-t + -u = -t by ring]
  exact (hd.comp_hasDerivAt_of_eq t (((hasDerivAt_id' t).neg).prodMk hr) rfl).congr_deriv h₀

end Lens.Model
end FastSector

namespace FastSector
open MonotoneChart
namespace PolynomialFlow

variable {h k n : ℕ} {a b c d t u v : ℝ}

def rise (h k n : ℕ) (a b t : ℝ) (p : Space) : Space :=
  (p.1,p.2.1+t*(a*p.1^h),p.2.2+b*p.1^k*primitive n p.2.1 (a*p.1^h) t)

def velocity (h k n : ℕ) (a b : ℝ) (p : Space) : Space :=
  (0,a*p.1^h,b*p.1^k*p.2.1^n)

lemma rise_start (p : Space) : rise h k n a b 0 p = p := by simp [rise]

lemma rise_add (p : Space) :
    rise h k n a b u (rise h k n a b t p) = rise h k n a b (t+u) p := by
  simp only [rise,add_mul,add_assoc,← mul_add,increment]

lemma rise_rate (p : Space) : HasDerivAt (fun u => rise h k n a b u p)
    (velocity h k n a b p) 0 := by
  have he := (((rate n p.2.1 (a*p.1^h) 0).const_mul (b*p.1^k)).const_add p.2.2)
  have hy := ((hasDerivAt_id' (0:ℝ)).mul_const (a*p.1^h)).const_add p.2.1
  simpa only [mul_zero,zero_mul,add_zero,one_mul] using!
    (hasDerivAt_const (0:ℝ) p.1).prodMk (hy.prodMk he)

lemma rise_diff : Differentiable ℝ (Function.uncurry (rise h k n a b)) := by
  unfold Function.uncurry rise primitive
  fun_prop

end PolynomialFlow
end FastSector

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}

local notation "Ψ" => world (w := w) (L := L) (C := C)
local notation "δ₀" => V.δ w i

variable {A} {B : BoxTime → Space} {Φ : ℝ → Space → Space}

variable {D₁ : BoxTime → Space} {t : ℝ}

open PolynomialFlow
lemma upward {h k n : ℕ} {a b : ℝ}
    (he : ∀ p, A.limit p = velocity h k n a b p) : A.Explicit (rise h k n a b) :=
  explicit_of_group rise_diff rise_start (fun _ _ _ => rise_add _)
    (fun p => (rise_rate p).congr_deriv (he p).symm)

end Lens.Model
end FastSector

end STLC3
