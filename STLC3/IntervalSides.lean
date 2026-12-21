/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowBounds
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

variable {κ : Type} {l : ι → κ} {D : Set κ} {x y z a b : ι}


variable {R : Type} [_root_.Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {w₀ : κ → R} {δ : R} {E : κ}

open Scale

lemma Hits.restrict {t : Set ι} (h : Hits s n P) (ht : t ⊆ s) :
    Hits t n P :=
  fun Y hy => h Y fun i hi => ⟨ht (hy i hi).1,ht (hy i hi).2⟩

lemma Hits.combine (hp : Hits (Icc a b) n P) (hq : Hits (Icc a b) m Q) (hm : 0 < m)
    (her : ∀ u v x y, u ≤ x → y ≤ v → P u v → P x y) :
    Hits (Icc a b) (n*m) (fun x y => P x y ∧ Q x y) := by
  refine hp.comp hm ?_
  intro u hu v hv _ h Y hy
  obtain ⟨i,hi,he⟩ := hq.restrict (Icc_subset_Icc hu.1 hv.2) Y hy
  exact ⟨i,hi,her _ _ _ _ (hy i hi).1.1 (hy i hi).2.2 h,he⟩

lemma Hits.all_letters {P₀ : κ → ι → ι → Prop} (L : List κ) (hn : 0 < n)
    (h : ∀ i, Hits (Icc a b) n (P₀ i)) (her : Hereditary P₀) :
    Hits (Icc a b) (n^L.length) (fun u v => ∀ i ∈ L, P₀ i u v) := by
  induction L with
  | nil => simpa using (Hits.one (s := Icc a b) (P := fun _ _ => True)
      (fun _ _ _ _ _ => trivial))
  | cons j L ih =>
    rw [List.length_cons,pow_succ]
    intro Y hy
    obtain ⟨i,hi,h₁,h₂⟩ := ih.combine (h j) hn
      (fun _ _ _ _ hl hr e k hk => her k _ _ _ _ hl hr (e _ hk)) Y hy
    exact ⟨i,hi,fun k hk => (List.mem_cons.mp hk).elim (fun he => he.symm ▸ h₂) (h₁ k)⟩

def Side (f Q : ι → R) (a b : ι) :=
  (∀ x ∈ Icc a b, max (f x) 0 ≲ₐ Q x) ∨ (∀ x ∈ Icc a b, max (-f x) 0 ≲ₐ Q x)

omit [IsStrictOrderedRing R] in
lemma Side.subset {f Q₁ : ι → R} (h : Side f Q₁ a b) (hu : a ≤ u) (hv : v ≤ b) :
    Side f Q₁ u v :=
  h.imp (fun h x hx => h x (Icc_subset_Icc hu hv hx))
    (fun h x hx => h x (Icc_subset_Icc hu hv hx))

lemma Side.raise {f Q₁ Q₂ : ι → R} (h : Side f Q₁ a b)
    (hq : ∀ x ∈ Icc a b, Q₁ x ≲ₐ Q₂ x) : Side f Q₂ a b :=
  h.imp (fun h x hx => (h x hx).trans (hq x hx))
    (fun h x hx => (h x hx).trans (hq x hx))

namespace Tape

/-- The endpoint version of the integrated speed estimate, with the
shift integral comparable to A/σ. -/
def EndpointEstimate (B : Tape ι κ R) :=
  ∀ (i : κ) (u v : ι) (H : R), u ≤ v → 0 < B.A u v → 0 < H →
    B.ξ ≪ₐ B.A u v^2*H → (∀ x ∈ Icc u v, B.size x ≤ H) →
    (∀ x ∈ Icc u v, B.P x ≲ₐ B.A u v*H) →
    B.Z i u ≲ₐ B.A u v*H → B.Z i v ≲ₐ B.A u v*H →
    Side (B.Y i) (fun _ => B.σ*H) u v → B.Y i v ≲ₐ B.σ*H

/-- The direction count, used with chain starting at level two. -/
def SideEstimate (B : Tape ι κ R) (n : ℕ) :=
  ∀ (a b : ι) (Q : ι → R), a ≤ b → MonotoneOn Q (Icc a b) →
    (∀ x ∈ Icc a b, 0 < Q x ∧ B.size x ≤ Q x) →
    (∀ x ∈ Icc a b, B.ξ ≪ₐ B.σ^2*Q x) →
    (∀ x ∈ Icc a b, B.P x ≲ₐ B.σ*Q x) →
    ∀ i, Hits (Icc a b) n (Side (B.Y i) (fun t => B.σ*Q t))

def Modest (B : Tape ι κ R) (D : Set κ) (Q : ι → R) (a b : ι) :=
  ∀ x ∈ Icc a b, B.l x ∉ D → B.Y (B.l x) x ≲ₐ B.σ*Q x

omit [IsStrictOrderedRing R] in
lemma Modest.subset {B : Tape ι κ R} {Q₁ : ι → R} (h : B.Modest D Q₁ a b)
    (hu : a ≤ u) (hv : v ≤ b) : B.Modest D Q₁ u v :=
  fun x hx => h x (Icc_subset_Icc hu hv hx)

end Tape
end IntervalChain
end STLC3
