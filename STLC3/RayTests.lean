/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LocalMenu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

variable {M₁ M₂ : Move} {O : Outlet}

variable {H₀ : ContactSequence A'} {i₀ : ℕ} {A₀ : Study} {β₀ : ℚ}

variable {K J : Kit X Z}

variable {S₁ S₂ : ℝ → Set State} {M₃ M₄ : Move}


/-- The actual local test relation may be used at any sufficiently
small initial state, or after any allowed source at zero radius. -/
structure TestsFor (O : Outlet) (S : ℝ → Set State) (M : Move) : Prop where
  local_test : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ x : State, ‖x‖ ≤ δ →
    ∀ y, M (t,x,y) → ∀ p, O (t,p,x,y)
  source : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ S t, ∀ y, M (t,x,y) → O (t,0,0,y)

lemma Permits.tests (h : Permits O S₁ M₂) (hs : X.Sources S₁) (he : Included M₁ M₂) :
    TestsFor O S₁ M₁ := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp he
  constructor
  · refine ⟨_,half_pos hδ,?_⟩
    intro t ht x hx y hy p
    apply h.1 _ ht.1 _ _ _
    apply hb (a := (t,x)) _ ht.1 _ hy
    rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.1]
    exact (max_le ht.2 hx).trans_lt (half_lt_self hδ)
  obtain ⟨C,hC,hu⟩ := (hs.front 0 0).budget
  filter_upwards [hu,h.2,Ioo_mem_nhdsGT hδ,Ioo_mem_nhdsGT (div_pos hδ hC)]
    with t hu hm ht ht' x hx y hy
  apply hm _ hx
  apply hb (a := (t,x)) _ ht.1.le _ hy
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.1.le]
  exact max_lt ht.2 ((hu _ hx).1.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp ht'.2))

structure RayTests (A : Study) (X : System m) (F : Frame) (a b : ℝ)
    (S₁ S₂ : ℝ → Set State) (M₁ M₂ : Move) : Prop where
  frame : A.frame = F
  direction_eq : A.dir = direction a
  price : A.price = b
  valid : A.Valid X
  left : TestsFor A.left S₁ M₁
  right : TestsFor A.right S₂ M₂
  bound : A.RayBound

/-- Ray comparison for any two finite menus. In the chosen
orientation the positive endpoint starts a reversed test. -/
theorem ray_menus (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (hg : Generic F X a) (hn : Distinct X (T F a))
    (hs : X.Sources S₁) (hu : X.opposite.Sources S₂)
    (hp : 0 < b) (hμ : F.invNorm*(b⁻¹+1) ≤ μ)
    (hl : Menu X (T F a) F.Z μ false M₁) (hr : Menu X (T F a) F.Z μ true M₂)
    (N M : ℕ) :
    ∃ A, RayTests A X F a b S₁ S₂ (M₁.many N) (M₂.many M) := by
  have hμ₀ : 0 ≤ μ := le_trans (mul_nonneg F.invNorm_nonneg
    (add_nonneg (inv_nonneg.mpr hp.le) zero_le_one)) hμ
  obtain ⟨U,hu',hl,hU⟩ := hl
  obtain ⟨V,hv',hr,hV⟩ := hr
  change U.Valid X F.Z at hu'
  change V.Valid X.opposite (-F.Z) at hv'
  obtain ⟨k,β,hβ,hb⟩ := Study.bracket X F (direction a) ho
  obtain ⟨L,hL,hp₁,he₁,hl₁⟩ := (hl.many hu' N).source hs (hu'.many N) k
  obtain ⟨R,hR,hp₂,he₂,hr₁⟩ := (hr.many hv' M).source hu (hv'.many M) k
  let A : Study := ⟨F,direction a,b,L,R⟩
  have ha : A.Valid X := ⟨hp,hL,hR⟩
  have he : A.Bracket β := ⟨hβ,hb A rfl rfl ha hl₁ hr₁⟩
  refine ⟨A,rfl,rfl,rfl,ha,he₁.tests hs (hU.many hu' N),he₂.tests hu (hV.many hv' M),?_⟩
  exact playable_ray ha rfl ho hX hfail hg hn he hμ₀ hμ hp₁ hp₂

/-- In particular, arbitrary numbers of ordinary pieces and jumps,
with no interface hypothesis on their implementation. -/
theorem ray_ordinary (ho : F.Oriented X) (hX : X.drift 0 = 0)
    (hfail : ¬X.PowerBall) (hg : Generic F X a) (hn : Distinct X (T F a))
    (hs : X.Sources S₁) (hu : X.opposite.Sources S₂)
    (hp : 0 < b) (c : ℝ) (N M : ℕ) :
    ∃ A, RayTests A X F a b S₁ S₂
      (((Move.ordinary X).choose (Move.jumps F.Z c)).many N)
      (((Move.ordinary X.opposite).choose (Move.jumps (-F.Z) c)).many M) :=
  ray_menus ho hX hfail hg hn hs hu hp (le_max_right c (F.invNorm*(b⁻¹+1)))
    (menu_forward hg (le_max_left _ _)) (menu_backward hg (le_max_left _ _)) N M

end Cut
end System
end STLC3
