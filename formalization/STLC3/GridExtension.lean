/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ContactSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Radius
variable {f g : ℝ → ℝ} {d e : ℕ} {j k : ℚ} {a b c : ℝ}

lemma OnGrid.reindex (h : OnGrid d f) (he : 0 < e) : OnGrid (d*e) f := by
  obtain ⟨n,u,hu,hh⟩ := h
  refine ⟨(e:ℤ)*n,fun t => u (t^e),hu.comp_of_eq (analyticAt_id.fun_pow e)
    (zero_pow he.ne'),?_⟩
  filter_upwards [(powers he).eventually hh] with s hs
  rw [Nat.mul_comm,pow_mul,hs,zpow_mul,zpow_natCast]

lemma Lattice.reindex (h : Lattice d k) (he : 0 < e) : Lattice (d*e) k := by
  obtain ⟨n,rfl⟩ := h
  exact ⟨n*e,by rw [Nat.cast_mul,Int.cast_mul,Int.cast_natCast,
    mul_div_mul_right _ _ (show (e:ℚ) ≠ 0 by positivity)]⟩

lemma extend_grid (k : ℕ → ℚ) (hd₀ : 0 < d) (m : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ i, i < m → Lattice (d*e) (k i) := by
  let e := ∏ i ∈ Finset.range m, (k i).den
  have he : 0 < e := Finset.prod_pos fun i _ => (k i).den_pos
  refine ⟨e,he,?_⟩
  intro i hi
  have hd : (k i).den ∣ e := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  obtain ⟨l,hl⟩ := hd
  have hl' : 0 < l := (Nat.pos_of_mul_pos_left (hl ▸ he : 0 < (k i).den*l))
  have hm : Lattice (k i).den (k i) := ⟨(k i).num,(Rat.num_div_den _).symm⟩
  rw [hl,Nat.mul_comm d]
  exact (hm.reindex hl').reindex (by positivity)

end Tame.Radius
end STLC3
