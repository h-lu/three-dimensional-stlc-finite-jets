/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.UniformStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System.Ray
variable {m : ℕ} {X : System m} {L : Axis} {R C p ε K b J : ℝ}
    {f : ℝ → ℝ} {q : ℝ → State}

/-- The local mass bound is per unit of budget. The budget used by
successive steps may vary, and the lower step bound only has to be
positive for the single annulus in question. -/
def CanRepeat (X : System m) (L : Axis) (R : ℝ) (q : ℝ → State) (f : ℝ → ℝ)
    (p ε K C J b : ℝ) :=
  ∀ x ∈ Icc p (4*p), ∃ y t T D, t ∈ Icc b ε ∧ |y-x| ≤ K*t ∧
    X.Route L R (q x) (q y) T D 0 ∧ J*t ≤ D ∧ T+D ≤ C*t + f y - f x

theorem accumulate (h : CanRepeat X L R q f p ε K C J b)
    (hp : 0 < p) (he : 0 < ε) (hb : 0 < b) (hk : 0 ≤ K) (hh : K*(2*ε) ≤ p) :
    ∃ x ∈ Icc p (4*p), ∃ t ∈ Icc ε (2*ε), ∃ T D,
      X.Route L R (q (2*p)) (q x) T D 0 ∧ J*t ≤ D ∧ T+D ≤ C*t + f x - f (2*p) := by
  have mem {x t : ℝ} (ht : t ≤ 2*ε) (hx : |x-2*p| ≤ K*t) : x ∈ Icc p (4*p) := by
    obtain ⟨hu,hv⟩ := abs_le.mp (hx.trans ((mul_le_mul_of_nonneg_left ht hk).trans hh))
    constructor <;> linarith
  have hi (n : ℕ) : ∃ x t T D, (ε ≤ t ∨ n*b ≤ t) ∧ t ≤ 2*ε ∧ |x-2*p| ≤ K*t ∧
      X.Route L R (q (2*p)) (q x) T D 0 ∧ J*t ≤ D ∧ T+D ≤ C*t + f x - f (2*p) := by
    induction n with
    | zero =>
      exact ⟨2*p,0,0,0,.inr (by simp),by linarith,by simp,Route.refl _,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨x,t,T,D,ht,ht',hx,hr,hd,hc⟩ := ih
      rcases le_or_gt ε t with ht₀|ht₀
      · exact ⟨x,t,T,D,.inl ht₀,ht',hx,hr,hd,hc⟩
      obtain ⟨y,u,U,E,hu,hy,hs,he',hh'⟩ := h x (mem ht' hx)
      refine ⟨y,t+u,T+U,D+E,.inr ?_,by linarith [hu.2],?_,by simpa using hr.join hs,?_,?_⟩
      · rw [Nat.cast_succ,add_mul,one_mul]
        exact add_le_add (ht.resolve_left ht₀.not_ge) hu.1
      · have hv := abs_sub_le y x (2*p)
        linarith only [hv,hx,hy]
      · rw [mul_add]; exact add_le_add hd he'
      linarith only [hc,hh']
  obtain ⟨n,hn⟩ := exists_nat_gt (ε/b)
  obtain ⟨x,t,T,D,ht,ht',hx,hr,hd,hc⟩ := hi n
  have ht₀ := ht.elim id (fun h => ((div_lt_iff₀ hb).mp hn).le.trans h)
  exact ⟨x,mem ht' hx,t,⟨ht₀,ht'⟩,T,D,hr,hd,hc⟩

end System.Ray
end STLC3
