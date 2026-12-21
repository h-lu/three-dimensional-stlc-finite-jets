/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RecordIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
variable {ι : Type} [LinearOrder ι] {u v w : ι} {s : Set ι} {n m i j : ℕ}
    {P Q : ι → ι → Prop}

variable {R : Type} [LinearOrder R] {f : ι → R} {e : ι → Prop} {x y z : ι}


def Spans (P : ι → ι → Prop) :=
  ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → P a b → P c d → P a d

lemma Extensions.spans (he : Extensions P e) : Spans P :=
  fun _ _ _ _ _ h h' ha hb =>
    he.2 _ _ _ _ (he.1 _ _ ha).1 (he.1 _ _ hb).2 le_rfl (h.trans h') ha

lemma Spans.record (h : Spans P) (f : ι → R) (u : ι) : Spans (Record P f u) := by
  intro a b c d h₁ h₂ h₃ ha hb
  obtain ⟨hd,x,hx,hg⟩ := hb
  exact ⟨h _ _ _ _ h₁ h₂ h₃ ha.1 hd,x,⟨h₁.trans (h₂.trans hx.1),hx.2⟩,hg⟩

lemma Blocks.group (hp : Spans P) (h : Blocks s (n*m) P) (hm : 0 < m)
    (hq : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → Blocks (Icc a b) m P → Q a b) :
    Blocks s n (fun a b => P a b ∧ Q a b) := by
  obtain ⟨W,hw,h⟩ := h
  refine ⟨W.group hm,W.group_inside hm hw,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := W.group_inside hm hw i hi
  have hl := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at hl
  have ht := Series.last_lt hm hi
  have hi' := Nat.mul_lt_mul_of_pos_right hi hm
  constructor
  · obtain he|he := (Nat.le_add_right (i*m) (m-1)).eq_or_lt
    · change P (W.a (i*m)) (W.b (i*m+(m-1)))
      rw [← he]
      exact h _ hi'
    exact hp _ _ _ _ (W.le _ hi') (W.gap _ _ he ht) (W.le _ ht) (h _ hi') (h _ ht)
  refine hq _ ha _ hb ((W.group hm).le i hi)
    ⟨W.portion (i*m) m hl,?_,fun _ _ => h _ (by omega)⟩
  intro j hj
  have ha' := W.left (Nat.le_add_right (i*m) j) (by omega)
  have hb' := W.right (i := i*m+j) (by omega) ht
  have hc := W.le (i*m+j) (by omega)
  exact ⟨⟨ha',hc.trans hb'⟩,⟨ha'.trans hc,hb'⟩⟩

variable {κ : Type} {L : κ → ι → ι → Prop}

def Hereditary (L : κ → ι → ι → Prop) :=
  ∀ i a b c d, a ≤ c → d ≤ b → L i a b → L i c d

def SmallOn (P : ι → ι → Prop) (L : κ → ι → ι → Prop) (V : Set κ) (a b : ι) :=
  P a b ∧ ∀ i ∈ V, ¬L i a b

lemma Spans.smallOn (h : Spans P) (hL : Hereditary L) (V : Set κ) :
    Spans (SmallOn P L V) := by
  intro a b c d hab hbc hcd ha hb
  exact ⟨h _ _ _ _ hab hbc hcd ha.1 hb.1,fun i hi hg =>
    ha.2 i hi (hL _ _ _ _ _ le_rfl (hbc.trans hcd) hg)⟩

/-- A substitute for the pair-color selection in count-proof.tex.
For each letter, either keep a whole good span, or group the intervals
so every remaining block separately fails its hereditary test. -/
theorem classify (l : List κ) (hp : Spans P) (hL : Hereditary L)
    (hm : 0 < m) (h : Blocks (Icc u v) (m^(2^l.length)) P) :
    ∃ a ∈ Icc u v, ∃ b ∈ Icc u v, a ≤ b ∧ ∃ V : Set κ,
      (∀ i ∈ l, i ∉ V → L i a b) ∧ Blocks (Icc a b) m (SmallOn P L V) := by
  induction l generalizing m with
  | nil =>
    simp only [List.length_nil,pow_zero,pow_one] at h
    have huv : u ≤ v := by
      obtain ⟨W,hw,_⟩ := h
      exact (hw _ hm).1.1.trans (hw _ hm).1.2
    exact ⟨u,left_mem_Icc.mpr huv,v,right_mem_Icc.mpr huv,huv,∅,by simp,
      h.mono Subset.rfl fun _ _ _ _ _ he => ⟨he,by simp⟩⟩
  | cons i l ih =>
    rw [List.length_cons,pow_succ',pow_mul, sq] at h
    obtain ⟨x,hx,y,hy,hxy,V,hV,hb⟩ := ih (m := m*m) (by positivity) h
    by_cases h' : ∃ a ∈ Icc x y, ∃ b ∈ Icc x y, a ≤ b ∧ L i a b ∧
        Blocks (Icc a b) m (SmallOn P L V)
    · obtain ⟨a,ha,b,hb,hab,hi,h⟩ := h'
      have he := Icc_subset_Icc hx.1 hy.2
      refine ⟨a,he ha,b,he hb,hab,V,?_,h⟩
      intro j hj hn
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      exact hL j x y a b ha.1 hb.2 (hV j hj hn)
    have hg := Blocks.group (Q := fun a b => ¬L i a b) (hp.smallOn hL V) hb hm
      (fun a ha b hb hab H h₁ => h' ⟨a,ha,b,hb,hab,h₁,H⟩)
    refine ⟨x,hx,y,hy,hxy,insert i V,?_,hg.mono Subset.rfl ?_⟩
    · intro j hj h₁
      rw [Set.mem_insert_iff,not_or] at h₁
      exact hV j ((List.mem_cons.mp hj).resolve_left h₁.1) h₁.2
    intro a _ b _ _ hh
    refine ⟨hh.1.1,?_⟩
    intro j hj
    rcases Set.mem_insert_iff.mp hj with rfl|hj
    · exact hh.2
    exact hh.1.2 j hj

end IntervalChain
end STLC3
