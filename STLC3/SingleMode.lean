/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.BandFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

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



variable (Z) in
structure Single (c e : ℕ) (T : Set ℝ) (d : Label m) : Prop extends Z.Band c e T where
  same : ∀ j, h.Present c e j → Z.active j → Z.route T j d

lemma Band.single (R₀ : Z.Band c e T)
    (hf : ∀ j j', h.Present c e j → h.Present c e j' → Z.Even j j')
    (hj : h.Present c e j) (ha : Z.active j) : Z.Single c e T (i j) := by
  refine ⟨R₀,fun u hu hh => ?_⟩
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have hm := R₀.route hj ha
  refine R₀.other hu hh ?_ (R₀.mem _ hj _ h₀) (hm.sol.2 _ h₀)
  rcases le_total u j with he|he
  · exact (R₀.relay hu hj he hh ha (hf _ _ hu hj)).mpr hm.sol.1
  exact (R₀.relay hj hu he ha hh (hf _ _ hj hu)).mp hm.sol.1

namespace Single
variable (S : Z.Single c e T d) {d' : Label m}
include S

lemma path (hj : h.Present c e j) (hk : h.Present c e j') (he : j ≤ j')
    (ha : Z.active j) (hb : Z.active j') : Z.trail d (Z.point j 0) (Z.point j' 1) :=
  S.toBand.path hj hk he ha hb (fun _ hy hh => S.same _ (S.toBand.mid hj hk hy hh) hh)

lemma propagate (hj : h.Present c e j) (hk : h.Present c e j')
    (ha : Z.active j) (hb : Z.active j')
    (hf : Z.force d d' = 0) (hx : Z.meets j d') : Z.meets j' d' := by
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  rcases le_total j j' with he|he
  · exact (S.same _ hk hb).sustain hf h₁
      (((S.path hj hk he ha hb).transfer hf).mp (hx.hit h₀))
  exact (S.same _ hk hb).sustain hf h₀
    (((S.path hk hj he hb ha).transfer hf).mpr (hx.hit h₁))

lemma everywhere (hj : h.Present c e j) (ha : Z.active j)
    (hf : Z.force d d' = 0) (hx : Z.meets j d') (hk : h.Present c e j') :
    Z.meets j' d' := by
  by_cases hb : Z.active j'
  · exact S.propagate hj hk ha hb hf hx
  intro x hx'
  change (Z.mode d').Hit (w.ratio w.y) (Z.point j' x)
  rcases le_total j j' with he|he
  · obtain ⟨_,_,hp,hh,hr⟩ := S.toBand.last_active hj hk he ha
    have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
    rw [Z.point_fixed (S.toBand.full hk) hb hx' h₁,hr]
    exact (S.propagate hj hp ha hh hf hx).hit h₁
  obtain ⟨_,_,hp,hh,hr⟩ := S.toBand.first_active hk hj he ha
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  rw [Z.point_fixed (S.toBand.full hk) hb hx' h₀,hr]
  exact (S.propagate hj hp ha hh hf hx).hit h₀

end Single
end Blowup
end Node
end Hierarchy.Family

end STLC3
