/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TubePush
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Coupled
open Tame Tame.Radius MonotoneChart Turn ArcFlow
variable {m n k l j : ℕ} {F : Frame} {X : System m} {u v : Input m}
    {x y z e r q : State} {V W : Field} {a b d c s t : ℝ}
    {Q R U : ℝ → State} {f g h p : ℝ → ℝ} {N : ℝ → Axis}

variable {S : Ground F}

variable {B : Leg S X u} {D : Leg S X v}

variable {p₀ p₁ p₂ p₃ : State} {w : Space}

lemma scaled_det (hx : vol F x y z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    vol F (a • x) (b • y) (b • z) ≠ 0 := by
  rw [vol_scale,vol_second,vol_cycle,vol_second,← vol_cycle]
  exact mul_ne_zero ha (mul_ne_zero hb (mul_ne_zero hb hx))

def scaled (a c : ℝ) (w : Space) : Space := (c+a*w.1,w.2)

lemma project_scale (hx : vol F x y z ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a*d = b) (r : State) (c : ℝ) :
    project F (a • x) (b • y) (b • z) (c • a • x + b • r) =
      scaled d c (project F x y z r) := by
  have hh (w : Space) : combine (a • x) (b • y) (b • z) (scaled d c w) =
      c • a • x + b • combine x y z w := by
    rw [← he]
    simp only [combine,scaled]
    module
  rw [← recover (scaled_det hx ha hb) (scaled d c (project F x y z r)),hh,solve hx]

namespace Tube
variable (G : Tube B)

def field (v : Input m) (z : Box) :=
  project F (G.E z) (G.T z) (G.Z z) (X.velocity v (G.map z.1 z.2))

/-- A joint analytic representation for all three coefficients of
the transformed second field, even if the horizontal and transverse
scales have distinct orders. -/
theorem representation (ho : Ordered B D) :
    ∃ A : Box → Space, AnalyticAt ℝ A 0 ∧
      ∀ᶠ z in 𝓝 (0:Box), 0 < z.1 →
        vol F (G.E z) (G.T z) (G.Z z) ≠ 0 ∧ G.field v z = A z := by
  obtain ⟨U,hU,h₀,h₁⟩ := G.speed
  obtain ⟨c,V,hc,hV,h₂⟩ := G.cancelled ho
  let M := fun z => project F (U z) (G.K G.j z) (G.K (F.point 0 1) z) (V z)
  have hd : vol F (U 0) (G.K G.j 0) (G.K (F.point 0 1) 0) ≠ 0 := by
    rw [h₀,G.K_zero,G.K_zero,vol_last]
    exact G.apart
  have hm : AnalyticAt ℝ M 0 := project_an hU (G.K_an _) (G.K_an _) hV hd
  have ha := hc.fun_add (((analytic_fst _).fun_pow (B.l-B.k)).fun_mul ((analytic_fst _).comp hm))
  refine ⟨fun z => scaled (z.1^(B.l-B.k)) (c z) (M z),ha.prod ((analytic_snd _).comp hm),?_⟩
  filter_upwards [h₁,h₂,(vol_an F hU (G.K_an _) (G.K_an _)).continuousAt.eventually_ne hd]
    with z he hw hn hz
  have hu := pow_ne_zero B.k hz.ne'
  have hv := pow_ne_zero B.l hz.ne'
  have h : z.1^B.k * z.1^(B.l-B.k) = z.1^B.l := by
    rw [← pow_add,Nat.add_sub_of_le B.order]
  unfold field E T Z
  rw [hw,he]
  exact ⟨scaled_det hn hu hv,project_scale hn hu hv h _ _⟩

end Tube
end Coupled
end STLC3
