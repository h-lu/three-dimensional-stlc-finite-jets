/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MatchedHeight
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

variable {e : FastLabel F X}

open Monom
namespace Spot
variable {f : Space → ℝ} {u₀ : ℝ × ℝ → ℝ}

variable {Q : Pattern (C.pivot e)} {d : Label m × Bool}
namespace Matched
variable (h : S.Matched P e Q)
include h

lemma calibrated_z : (S.slide C e).z ≪ₐ P.G S := by
  by_contra hn
  have hg := not_not.mp (mt smaller hn)
  have ht := h.major hg (same _)
  obtain ⟨k,_,hk,hs,hy⟩ := h.z_pure hn
  have hu : (S.slide C e).z ≍ₐ S.y^k := hs
  have ho := h.toReport.calibrated h.valid hg (fun h₀ => h.old _ hk (h₀.trans hu))
  have hp := h.next.calibrated h.approval ht (fun h₀ => h.fresh _ hk (h₀.trans hu))
  have hc := h.valid.carrier
  have hr := ((h.lateral_unit hc).lower.mul_right _).faint hp
  have hd := h.shift hc hg (same _)
  have hh : C.l₀ C.carrier S*dyZ S C e C.carrier ≪ₐ (S.slide C e).z := by
    have hw := hd.reverse.resume hr
    simpa only [Lens.l₀,add_sub_cancel_left] using hw.sub ho
  have ha := h.toReport.planar.l_speed h.valid hc (by rw [floor_z,mul_zero]; exact no_cost _)
  have hb := ha.size.trans (scalar_factor (neg_ne_zero.mpr C.ε_ne) _)
  have hz := hu.1.trans hy.2
  rw [h.toBasic.ground_y (C.cz_an e)] at hz
  have hx : (S.slide C e).z ≲ₐ C.l₀ C.carrier S*dyZ S C e C.carrier := by
    rw [dyZ,← mul_assoc]
    exact hz.trans (hb.2.mul_right _)
  exact hh.not_ge (hu.ne (pow_ne_zero _ h.yp.ne')) hx

lemma principal (hd : d ∈ P.roles) :
    (C.pivot e).unit d (S.slide C e)*(S.slide C e).atPlane ((C.pivot e).G d.1) -
      scalar tiny (P.main d)*P.G S ≪ₐ P.G S := by
  have hz := h.calibrated_z
  have hs := h.shift hd (same _) hz.weak
  have ht := (h.shear hd).faint hz
  have hu : C.unit d S*(S.slide C e).atPlane ((C.pivot e).G d.1) -
      scalar tiny (P.main d)*P.G S ≪ₐ P.G S := by
    apply hs.step
    convert ((show _ - _ ≪ₐ _ from h.scaled hd).add ht) using 1
    ring
  apply Faint.step _ hu
  rw [← sub_mul]
  exact ((h.time hd).error.mul_right _).trans (add_diff hu.weak ((scalar_size _ _).bounded _))

lemma profile : P.G S ≍ₐ Q.G (S.slide C e) := by
  refine ⟨?_,h.major (same _) h.calibrated_z.weak⟩
  by_contra hn
  by_cases he : P.key = 0
  · apply hn
    simp only [Pattern.G,he,↓reduceIte]
    exact no_size _
  obtain ⟨d,hd,hc⟩ := P.realized he (fun _ hh => h.valid.speed hh)
  have hm := (h.next.scaled (d := d) (h.roles.symm ▸ hd)).bound
  have ht := (h.principal hd).reverse.resume (hm.faint (smaller hn))
  exact ht.not_ge (P.positive he h.toBasic).ne' (scalar_factor hc _).2

end Matched
end Spot
end FastSector

end STLC3
