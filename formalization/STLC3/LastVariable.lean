/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ParameterBase

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α ι : Type} {l : Filter α} {u : Ultrafilter α}
    {x : α → E} {t : α → ℝ} {f : E → ℝ}

variable {U : Ultrafilter (E × ℝ)} {G : E × ℝ → ℝ}

abbrev Atom (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Bool × {f : E → ℝ // Func f}

def read (i : Atom E) (p : E × ℝ) :=
  if i.1 then p.2 - i.2.val p.1 else i.2.val p.1

lemma read_tame (i : Atom E) : Func (read i) := by
  rcases i with ⟨_|_,i⟩
  · exact i.property.comp Func.fst
  exact Func.snd.sub (i.property.comp Func.fst)

namespace Last

abbrev localFilter (U : Ultrafilter (E × ℝ)) := changes U read
abbrev centerBase (U : Ultrafilter (E × ℝ)) := center U read

def input (z : (E × ℝ) × (E × ℝ)) := z.2.1
def extra (z : (E × ℝ) × (E × ℝ)) := z.2.2

lemma sign (U : Ultrafilter (E × ℝ)) (g : E → ℝ) (hg : Func g) :
    SignStable (localFilter U) (g ∘ input) :=
  stable_change U read (false,⟨g,hg⟩)

def base (U : Ultrafilter (E × ℝ)) := parameterBase input (sign U)

lemma control (U : Ultrafilter (E × ℝ)) :
    Controlled (base U) (centerBase U) (delta read) := by
  rintro a ⟨g,hg,he⟩
  exact (factored_at U read (false,⟨g,hg⟩)).congr he

lemma shifted {a} (ha : (base U).known a) :
    Factored (centerBase U) (delta read) (fun z => extra z - a z) := by
  obtain ⟨g,hg,he⟩ := ha
  apply (factored_at U read (true,⟨g,hg⟩)).congr
  exact he.mono fun z h => congrArg (extra z - ·) h

lemma order (U : Ultrafilter (E × ℝ)) :
    (base U).known extra ∨ StrictCut (base U) extra := by
  by_cases h : (base U).known extra
  · exact Or.inl h
  right
  rintro a ⟨g,hg,he⟩
  rcases stable_change U read (true,⟨g,hg⟩) with h₀|hl|hr
  · exact (h ⟨g,hg,h₀.mono fun _ h => (sub_eq_zero.mp h).symm⟩).elim
  · exact .inl ((hl.and he).mono fun _ h => (sub_neg.mp h.1).trans_eq h.2)
  exact .inr ((hr.and he).mono fun _ h => h.2.symm.trans_lt (sub_pos.mp h.1))

lemma extension (U : Ultrafilter (E × ℝ)) :
    ∃ L : Base (localFilter U), L.Tuple Prod.snd ∧
      Controlled L (centerBase U) (delta read) := by
  have hx : (base U).Tuple input := parameter_tuple (sign U)
  rcases order U with he|he
  · exact ⟨_,hx.prod ((base U).tuple_scalar he),control U⟩
  obtain ⟨L,hL,ht,hc⟩ := (control U).strict (t := extra) (fun _ h => shifted h) he
  have h : L.Tuple input := fun A => hL (hx A)
  exact ⟨L,h.prod (L.tuple_scalar ht),hc⟩

theorem factor (U : Ultrafilter (E × ℝ)) (h : Func G) :
    Factored (centerBase U) (delta read) (fun z => G z.2) := by
  obtain ⟨L,hL,hc⟩ := extension U
  exact hc (h L hL).scalar

end Last
end Tame.Preparation
end STLC3
