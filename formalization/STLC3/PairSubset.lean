/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PairStrict

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Hinge
open Times
variable {α β : Type*} [LinearOrder α] [LinearOrder β] {d n : ℕ}

theorem sample {s : Finset α} (h : d ≤ s.card) :
    ∃ e : Fin d ↪o α, ∀ i, e i ∈ s := by
  obtain ⟨u,hu,hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨u.orderEmbOfFin hc, fun j => hu (u.orderEmbOfFin_mem hc j)⟩

/-- Taking every other entry works even when the original list is
right up against the cardinality bound. -/
theorem sparse {s : Finset α} (h : 2*d < s.card) :
    ∃ e : Fin (d+1) ↪o α, (∀ i, e i ∈ s) ∧
      ∀ a b, a < b → ∃ c, e a < c ∧ c < e b := by
  obtain ⟨f,hf⟩ := sample (d := 2*d+1) h
  let g : Fin (d+1) → Fin (2*d+1) := fun a => ⟨2*a.val,by omega⟩
  have hg : StrictMono g := by
    intro a b hab
    change 2*a.val < 2*b.val
    omega
  refine ⟨OrderEmbedding.ofStrictMono _ (f.strictMono.comp hg),fun j => hf (g j),?_⟩
  intro a b hab
  let k : Fin (2*d+1) := ⟨2*a.val+1,by omega⟩
  exact ⟨f k,f.strictMono (show g a < k by change 2*a.val < 2*a.val+1; omega),
    f.strictMono (show k < g b by change 2*a.val+1 < 2*b.val; omega)⟩

namespace Pairs
variable (P : Pairs α (Fin n))

def pull (e : β ↪o α) : Pairs β (Fin n) where
  i := P.i ∘ e
  j := P.j ∘ e
  σ := P.σ ∘ e
  l := P.l ∘ e
  h := P.h ∘ e
  lt _ := P.lt _
  ordered _ _ h := P.ordered _ _ (e.strictMono h)

def Separate := ∀ a b, a < b → P.j a < P.i b

theorem pull_separate (e : β ↪o α)
    (h : ∀ a b, a < b → ∃ c, e a < c ∧ c < e b) : (P.pull e).Separate := by
  intro a b hab
  obtain ⟨c,hc,hc'⟩ := h a b hab
  exact (P.ordered _ _ hc).trans_lt ((P.lt c).trans_le (P.ordered _ _ hc'))

variable {P} {j : α → Fin n} {r : ℝ} {t : Times n} {R S M : ℝ}

lemma Coefficients.pull (h : P.Coefficients t R S M) (e : β ↪o α) :
    (P.pull e).Coefficients t R S M :=
  ⟨h.big,h.pos,fun _ => h.magnitude _,fun _ => h.coeff _,fun _ => h.max _⟩

lemma Separate.strict (hs : P.Separate) (hj : ∀ a, j a = P.i a ∨ j a = P.j a) :
    StrictMono j := by
  intro a b h
  have h₁ : j a ≤ P.j a := (hj a).elim (fun e => e.le.trans (P.lt a).le) Eq.le
  have h₂ : P.i b ≤ j b := (hj b).elim Eq.ge (fun e => (P.lt b).le.trans e.ge)
  exact h₁.trans_lt ((hs _ _ h).trans_le h₂)

lemma Separate.picks (hs : P.Separate) (hj : ∀ a, j a = P.i a ∨ j a = P.j a)
    (hr : ∀ a, r ≤ |P.localCoeff a (j a)|) :
    P.Picks ⟨j,(hs.strict hj).injective⟩ r := by
  refine ⟨hj,hr,?_⟩
  intro a b hab
  have hm : j a < P.i b ∨ P.j b < j a := by
    rcases lt_or_gt_of_ne hab with h|h
    · left
      have h₁ : j a ≤ P.j a := (hj a).elim (fun e => e.le.trans (P.lt a).le) Eq.le
      exact h₁.trans_lt (hs _ _ h)
    right
    have h₂ : P.i a ≤ j a := (hj a).elim Eq.ge (fun e => (P.lt a).le.trans e.ge)
    exact (hs _ _ h).trans_le h₂
  have hi : j a ≠ P.i b := hm.elim LT.lt.ne (fun h => ((P.lt b).trans h).ne')
  have hk : j a ≠ P.j b := hm.elim (fun h => (h.trans (P.lt b)).ne) LT.lt.ne'
  change P.localCoeff b (j a) = 0
  simp [localCoeff,unit_apply,hi,hk]

end Pairs
end Hinge
end STLC3
