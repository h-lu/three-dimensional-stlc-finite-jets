/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandRoutes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open MonotoneChart Transport Transport.Sheet PlaneWeight
variable {ν m d x y r : ℝ} {q p : Space} {t : ℕ}

namespace Piece
variable {D E : Piece} {A B : Mode} {Y W : Space → Space}
open Mode
variable {ι : Type} {M : ι → Mode} {a b : ι} {s : Set ℝ}


lemma Route.carry {c : ι} (R : D.Route M ν m s a) (S : E.Route M ν m s b)
    (hf : (M a).force (M b) ν m = 0)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (he : D.reading ν m x = E.reading ν m y) (h : D.Fits ν m (M c)) : E.Fits ν m (M c) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have ht := R.trail.twice R.reg (R.mem _ h₀) (R.mem _ h₁) (h.hit h₀) (h.hit h₁)
  have hb := S.sol.1.hit hy
  rw [← he] at hb
  have hu := R.reg.relay (R.mem _ hx) (R.sol.2 _ hx) (R.sol.1.hit hx) hb (h.hit hx) hf ht
  exact S.sustain hu hy (he ▸ h.hit hx)

end Piece
end FastSector

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}

namespace Node
variable {h : f.Node a I} {V : View H} {C : Lens V} {ν : Power}
variable {w : PlaneWeight} {ρ : ℝ} {t A₀ L : ℕ} {p : Fin B} {d : Label m}
open Taylor Transport.FlowWord
open MonotoneChart PlaneWeight
variable {A : f.Scene b α μ R k} {j' y : Fin n}

namespace Blowup
variable {Z : h.Blowup A C w l r t L p}
variable {c e c' e' : ℕ} {z : Fin n}

variable {ι : Type} {T : Set ℝ} {x : ℝ}
open Mode

namespace Band
variable (R₀ : Z.Band c e T)
include R₀


lemma pass (hj : h.Present c e j) (hk : h.Present c e j') (J : Z.Jump j j')
    (hf : Z.force (i j) (i j') = 0) : Z.meets j d ↔ Z.meets j' d := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hₐ := R₀.route hj J.source
  have hᵦ := R₀.route hk J.target
  exact ⟨hₐ.carry hᵦ hf h₁ h₀ (J.linked.reading _ _),
    hᵦ.carry hₐ (Even.flip hf) h₀ h₁ (J.linked.reading _ _).symm⟩

lemma relay (hj : h.Present c e j) (hk : h.Present c e j') (he : j ≤ j')
    (ha : Z.active j) (hb : Z.active j') (hf : Z.Even j j') :
    Z.meets j d ↔ Z.meets j' d := by
  rcases he.eq_or_lt with rfl|hlt
  · exact Iff.rfl
  let P := fun u v : Fin n => Z.active u → Z.active v → (Z.meets u d ↔ Z.meets v d)
  suffices P j j' from this ha hb
  refine interval_induction P j j' ?_ hlt
  intro u v hu hv huv ih h₁ h₂
  by_cases hd : ∃ z ∈ Ioo u v, Z.active z
  · obtain ⟨z,hz,hh⟩ := hd
    exact ((ih z hz).1 h₁ hh).trans ((ih z hz).2 hh h₂)
  have hl := R₀.mid hj hk hu h₁
  have hr := R₀.mid hj hk hv h₂
  have J := R₀.jump hl hr huv h₁ h₂ hd
  exact R₀.pass hl hr J (hf _ _ hu.1 hv.2 J)

end Band
end Blowup
end Node
end Hierarchy.Family

end STLC3
