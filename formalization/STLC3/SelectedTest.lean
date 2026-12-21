/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.EntryCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Plan
variable {m : ℕ} {X : System m} {U : X.Region} {δ : ℝ} {a : State}

lemma cut_extend {p w v t u : Plan m} (he : w = t ++ u)
    (hf : (p ++ w ++ v).Fits U δ a) (b : Axis) (j : Label m) :
    atCut X (v.pull X b (w.finish X (p.finish X a))) (p.finish X a) t u j =
      atCut X b a (p ++ t) (u ++ v) j := by
  subst w
  rw [List.append_assoc,List.append_assoc] at hf
  rw [atCut,atCut,finish_append,finish_append,hf.rest.rest.pull_append]

end Plan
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
variable {j' y : Fin n}
variable {Ξ : Finset Power} 

open FastSector.Monom
variable {P : FastSector.Pattern C} {Ω : Set (Label m × Bool)} {Q : ℝ → State}

variable {c e o w₀ : ℕ} {τ : Bool}


lemma Selected.test (hs : h.Selected j) (A : f.Scene b α μ R k) (C : Lens V)
    (hd : d ∈ I) (hn : d ≠ i j) :
    -(f.slotCharge j)/scalar tiny K < (f.spot C j 0).pay (C.vector d) := by
  obtain ⟨L,T,hl,hj⟩ := hs
  have hL : ∀ c ∈ L, c ∈ I := fun c hc =>
    mem_cycles (n := B*B) (by rw [hl]; exact List.mem_append_left _ hc)
  have hi : i j ∈ I := mem_cycles (n := B*B) (by rw [hl]; simp)
  rw [Record.pair_field,slotCharge,← along_neg,← along_const,← along_div,along_lt]
  apply Eventually.filter_mono tiny_le
  filter_upwards [h.priced_design A.actual,A.actual.observe,f.price_times,f.entry_cut j]
    with s hh ho hu he
  obtain ⟨p,w,v,hw,hp,_,hz⟩ := hh
  obtain ⟨t,z,u,q,e,hq,ht,hz,_,_,_,hb⟩ := hz.marks L _ T hl
  have h₁ := expanded_width B h.depth hL
  rw [← ht,Plan.letters,List.length_map] at h₁
  have h₂ := tree_size B (I := I.erase (i j)) (d := f.depth.val)
    (by rw [List.length_erase_of_mem hi,h.depth,Nat.add_sub_cancel])
  rw [← hz,Plan.letters,List.length_map] at h₂
  let x := ((i j,q),e)::u
  have heq : w = t ++ z ++ x := by rw [hq]; simp [x]
  have hj' : j.val = (p ++ (t ++ z)).length := by rw [hj]; simp [hp,h₁,h₂,Nat.add_assoc]
  have ht' : f.priced s = (p ++ (t ++ z)) ++ (x ++ v) := by
    rw [hw,heq]; simp
  have hv := lookup f s j
  rw [ht',hj',List.getElem?_append_right (le_refl _),Nat.sub_self] at hv
  simp only [x,List.cons_append,List.getElem?_cons_zero,Option.some.injEq] at hv
  have hc : q = f.coeffs s j := congrArg (fun y => y.1.2) hv
  obtain ⟨o⟩ := ho
  have hf := o.forward.optimal.fits
  rw [hw] at hf
  have hb' := hb d hd hn
  rw [Plan.cut_extend heq hf,hc,hu] at hb'
  rw [← he,ht',hj',List.take_left,List.drop_left]
  exact hb'
end Node
end Hierarchy.Family

end STLC3
