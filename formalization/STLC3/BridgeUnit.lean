/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BridgeZoom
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

open Monom
variable {w : PlaneWeight} {L : ℕ} {d : Label m × Bool} {P : Pattern C}

variable {N a b : Value tiny} {E : Spot}

namespace Zoom
variable (Z : S.Zoom w L)
include Z

omit Z in
lemma side_pos (hn : C.ε < 0) (hv : P.Valid) (hi : (i,false) ∈ P.roles) :
    0 < C.side i (V.height i) := pos_of_mul_pos_right (hv.vertical i hi) (neg_nonneg.mpr hn.le)

def step (Z : S.Zoom w L) (C : Lens V) (i : Label m) :=
  (Z.q 0).2.1 / (C.side i (V.height i) * (Z.q 0).1^(V.height i))

lemma step_pos (hn : C.ε < 0) (h : S.Charged P i false T) : 0 < Z.step C i :=
  div_pos (Z.yp h.toBasic)
    (mul_pos (side_pos hn h.valid h.member) (pow_pos (Z.xp h.toBasic) _))

lemma duration (hn : C.ε < 0) (h : S.Charged P i false T) :
    C.l₀ i S ∼ₐ scalar tiny (Z.step C i) * V.factor w i := by
  have hx := (Z.xp h.toBasic).ne'
  have hy := (Z.yp h.toBasic).ne'
  have he := (h.lateral h.member).index h.toBasic Z.fits
  have hu := ((Z.scaled_y.main hy).div ((Z.scaled_x.main hx).pow (V.height i))).div
    (equivalent_self (scalar tiny (C.side i (V.height i))))
  rw [C.l_eq,abs_of_pos (side_pos hn h.valid h.member)]
  apply hu.trans
  change (scalar tiny _ * grain^w.y)/(scalar tiny _ * grain^w.x)^V.height i / _ ∼ₐ
    (scalar tiny (Z.q 0).2.1 /
      (scalar tiny (C.side i (V.height i)) * (scalar tiny (Z.q 0).1)^(V.height i))) *
        grain^(V.δ w i)
  rw [← he,pow_add,pow_mul,mul_pow]
  have hp := pow_ne_zero (V.height i) (pow_ne_zero w.x grain_pos.ne')
  apply (show ∀ u v : Value tiny, u = v → u ∼ₐ v from fun _ _ h => h ▸ equivalent_self _)
  field_simp

lemma model_z (A : C.Model w 0 L i) :
    AtScale (V.factor w i*S.vz (C.vector i)) (grain^L) (A.limit (Z.q 0)).2.2 := by
  have ht := tiny_limit.prodMk_nhds (Z.analytic.continuousAt.tendsto.comp tiny_limit)
  have hh := ((A.analytic (v := Z.q 0) (.inl rfl)).continuousAt.tendsto.comp ht)
  apply AtScale.from_limit ((continuousAt_snd.tendsto.comp continuousAt_snd.tendsto).comp hh)
  apply along_eq.mpr
  filter_upwards [ht.eventually (A.equation (.inl rfl)),Z.state] with s he hs
  simp only [Function.comp_apply,id_eq] at he
  rw [hs] at he
  exact congrArg (fun y : Space => y.2.2) he.symm

end Zoom
end Spot
end FastSector

end STLC3
