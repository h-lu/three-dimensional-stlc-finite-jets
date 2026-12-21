/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceReference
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

open PolynomialFlow Lens.Model
variable {w : PlaneWeight} {L : ℕ} {J : Individual C i}
    {A : C.Model w 0 L i} {B : BoxTime → Space} {P₀ : FastSector.Pattern C}
    {q : ℝ → Space} {γ : ℝ → ℝ} {u₀ t : ℝ}

namespace Spot.Detour
variable (B₀ : S.Detour D E J r M)

def firstTime (S D : Spot) (r s : ℝ) := (D.q s).1-r*(S.q s).1
def lastTime (s : ℝ) := B₀.x s-(E.q s).1

lemma first_eq : along tiny (firstTime S D r) = D.x-scalar tiny r*S.x := rfl

lemma first_size (r : ℝ) (hd : D.Basic) (hx : S.x ≪ₐ D.x) :
    0 < along tiny (firstTime S D r) ∧ along tiny (firstTime S D r) ≲ₐ D.x := by
  have hh := Faint.unit_mul (scalar_size tiny r) hx
  rw [first_eq]
  exact ⟨sub_pos.mpr ((le_abs_self _).trans_lt (hh.lt hd.xp)),(same _).sub hh.weak⟩

lemma last_size (hr : 0 < r) (h : S.Basic) (hx : E.x ≪ₐ S.x) :
    0 < along tiny B₀.lastTime ∧ along tiny B₀.lastTime ≲ₐ S.x := by
  have hh := B₀.radius.size.trans (scalar_factor hr.ne' _)
  have hp := B₀.radius.pos (mul_pos (scalar_pos.mpr hr) h.xp)
  change 0 < along tiny B₀.x-E.x ∧ along tiny B₀.x-E.x ≲ₐ S.x
  exact ⟨sub_pos.mpr ((le_abs_self _).trans_lt ((hx.trans hh.2).lt hp)),hh.1.sub hx.weak⟩

lemma time_pos (hr : 0 < r) (h : S.Charged P i false T) :
    0 < along tiny B₀.t :=
  B₀.duration.pos (mul_pos (scalar_pos.mpr (one_div_pos.mpr (pow_pos hr _))) h.positive)

lemma short (h : S.Charged P i false T) : along tiny B₀.t ≪ₐ 1 :=
  B₀.duration.upper.faint (Faint.unit_mul (scalar_size _ _) h.small_unit)

lemma new_height (hg : J.amount S ≲ₐ M) : along tiny B₀.z ≲ₐ M :=
  add_diff B₀.height.weak ((scalar_size _ _).unit_mul hg)

lemma start (hn : C.ε < 0) (h : S.Basic) (hd : D.Basic) (r : ℝ) :
    ∀ᶠ s in tiny, X.evolve (corner_cube V.ref.val) (firstTime S D r s) (C.write (D.q s)) =
      C.write (r*(S.q s).1,(D.q s).2) := by
  have ht : Tendsto (firstTime S D r) tiny (𝓝 0) := infinitesimal.mp
    ((hd.small).sub (Faint.unit_mul (scalar_size _ _) h.small))
  filter_upwards [(hd.tends.prodMk_nhds ht).eventually (Lens.radial_flow hn)] with s hs
  simpa only [firstTime,sub_sub_cancel] using! hs

lemma stop (hn : C.ε < 0) (h : S.Basic) (he : E.Basic) (hg : J.amount S ≲ₐ M)
    (hm : M ≪ₐ 1) :
    ∀ᶠ s in tiny, X.evolve (corner_cube V.ref.val) (B₀.lastTime s)
      (C.write (B₀.x s,(E.q s).2.1,B₀.z s)) = C.write ((E.q s).1,(E.q s).2.1,B₀.z s) := by
  have hx := B₀.radius.upper.faint (Faint.unit_mul (scalar_size _ _) h.small)
  have ht : Tendsto B₀.lastTime tiny (𝓝 0) := infinitesimal.mp (hx.sub he.small)
  have hu : Tendsto (fun s => (B₀.x s,(E.q s).2.1,B₀.z s)) tiny (𝓝 0) :=
    (infinitesimal.mp hx).prodMk_nhds ((infinitesimal.mp he.thin).prodMk_nhds
      (infinitesimal.mp ((B₀.new_height hg).faint hm)))
  filter_upwards [(hu.prodMk_nhds ht).eventually (Lens.radial_flow hn)] with s hs
  simpa only [lastTime,sub_sub_cancel] using! hs

end Spot.Detour
end FastSector

end STLC3
