/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FrozenRates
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

namespace Spot
variable {S D : Spot}

variable {d e : Value tiny} 


def pairVs (S : Spot) (Y W : Space → Space) :=
  S.pay (fun q => fderiv ℝ W q (Y q))
def bracket (S : Spot) (Y W : Space → Space) := S.pairVs Y W - S.pairVs W Y

lemma pairVs_eq (S : Spot) (Y W : Space → Space) :
    S.pairVs Y W = S.vx Y * S.pay (push W eX) +
      S.vy Y * S.pay (push W eY) + S.vz Y * S.pay (push W eZ) := by
  apply along_eq.mpr
  filter_upwards with s
  let a := Y (S.q s)
  have he : a = a.1 • eX + a.2.1 • eY + a.2.2 • eZ := by
    ext <;> simp [eX,eY,eZ]
  change dot3 (S.p s) (fderiv ℝ W (S.q s) a) = a.1 * dot3 (S.p s) (push W eX (S.q s)) +
    a.2.1 * dot3 (S.p s) (push W eY (S.q s)) + a.2.2 * dot3 (S.p s) (push W eZ (S.q s))
  conv_lhs => rw [he,map_add,map_add,map_smul,map_smul,map_smul]
  simp only [push,dot3,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma Frozen.follow (h : S.Frozen Y d R) (g : S.Frozen W e R) :
    d*e*S.pairVs Y W ≲ₐ R := by
  rw [pairVs_eq,mul_add,mul_add]
  have hx := h.x.mul_right (e*S.pay (push W eX))
  have hy := h.y.mul_right (e*S.pay (push W eY))
  have hz := h.z.mul_bound g.rz
  rw [show S.x*(e*S.pay (push W eX)) = e*S.x*S.pay (push W eX) by ring] at hx
  rw [show S.y*(e*S.pay (push W eY)) = e*S.y*S.pay (push W eY) by ring] at hy
  convert ((hx.trans g.rx).add (hy.trans g.ry)).add hz using 1
  ring

lemma Frozen.bracket (h : S.Frozen Y d R) (g : S.Frozen W e R) :
    d*e*S.bracket Y W ≲ₐ R := by
  have ht := g.follow h
  rw [mul_comm e d] at ht
  rw [Spot.bracket,mul_sub]
  exact (h.follow g).sub ht

end Spot
end FastSector

end STLC3
