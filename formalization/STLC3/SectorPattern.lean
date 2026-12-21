/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.JointList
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

open Monom
variable {Ω : Set (Label m × Bool)} {d : Label m × Bool} {e : ℕ × ℕ} {S : Spot}


namespace Lens
variable (C : Lens V)

def rawSpeed (d : Label m × Bool) :=
  if d.2 then C.U d.1 else C.side d.1 (V.height d.1)

def speed (d : Label m × Bool) := |C.rawSpeed d|
@[simp] lemma speed_h (i : Label m) : C.speed (i,true) = |C.U i| := rfl
@[simp] lemma speed_v (i : Label m) : C.speed (i,false) = |C.side i (V.height i)| := rfl

def timeScale {V : View H} (d : Label m × Bool) (S : Spot) :=
  if d.2 then S.x else S.y / S.x^(V.height d.1)

def unit (d : Label m × Bool) (S : Spot) :=
  timeScale (V := V) d S / scalar tiny (C.speed d)

def d₀ (i : Label m) := C.unit (i,true)
def l₀ (i : Label m) := C.unit (i,false)

lemma d_eq (S : Spot) (i : Label m) :
    C.d₀ i S = S.x / scalar tiny |C.U i| := rfl

lemma l_eq (S : Spot) (i : Label m) :
    C.l₀ i S = (S.y / S.x^(V.height i)) / scalar tiny |C.side i (V.height i)| := rfl

lemma shift_eq (h : S.Basic) (d : Label m × Bool) :
    val (V.shift d) S.x S.y = timeScale (V := V) d S * S.x^V.cap := by
  rcases d with ⟨i,_|_⟩
  · have he := V.height_le i
    change S.x^(V.cap-V.height i)*S.y^1 = S.y/S.x^(V.height i)*S.x^V.cap
    conv_rhs => rw [← Nat.sub_add_cancel he,pow_add]
    rw [pow_one]
    have hn := h.xp.ne'
    field_simp
  change S.x^(V.cap+1)*S.y^0 = S.x*S.x^V.cap
  rw [pow_zero,mul_one,pow_succ']

lemma unit_size (hd : C.speed d ≠ 0) (S : Spot) :
    C.unit d S ≍ₐ timeScale (V := V) d S := by
  rw [unit,div_eq_mul_inv,mul_comm]
  have he : (scalar tiny (C.speed d))⁻¹ = scalar tiny (C.speed d)⁻¹ := rfl
  rw [he]
  exact scalar_factor (inv_ne_zero hd) _

lemma positive (hd : C.speed d ≠ 0) (h : S.Basic) : 0 < C.unit d S := by
  apply div_pos _ (scalar_pos.mpr (lt_of_le_of_ne (abs_nonneg _) hd.symm))
  unfold timeScale
  split
  · exact h.xp
  exact div_pos h.yp (pow_pos h.xp _)

end Lens

structure Pattern (C : Lens V) where
  roles : Set (Label m × Bool)
  key : ℕ × ℕ
  valid : key ∈ front (C.joint roles) ∨ key = 0 ∧ ¬ (C.joint roles).Nonempty

instance (C : Lens V) : Finite (Pattern C) := by
  let M := ⋃ Ω, front (C.joint Ω)
  have hm : M.Finite := Set.finite_iUnion fun _ => front_finite _
  have := (hm.insert 0).to_subtype
  let F (P : Pattern C) : Set (Label m × Bool) × ↥(insert 0 M) :=
    (P.roles,⟨P.key,P.valid.elim (fun h => .inr (mem_iUnion.mpr ⟨_,h⟩)) (fun h => .inl h.1)⟩)
  apply Finite.of_injective F
  rintro ⟨u,a,ha⟩ ⟨v,b,hb⟩ he
  have h : u = v := congrArg Prod.fst he
  have h' : a = b := congrArg (fun q => q.2.val) he
  subst v b
  rfl

end FastSector

end STLC3
