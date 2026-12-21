/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.WindowDrop

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame

variable {α : Type*} {l : Filter α}

variable {K : Base l} {t z w : α → ℝ}

open Companion

def Base.Contains (L K : Base l) := ∀ ⦃f⦄, K.known f → L.known f

namespace Immediate
variable (h : Immediate K t)

lemma polynomial {d : ℕ} (hz : Window K t z) {c : α → Coeff d}
    (hc : ∀ i, K.known (fun x => c x i)) :
    (Base.scale h.atlas).Factor (fun x => poly (c x) (z x)) := by
  induction d using Nat.strong_induction_on generalizing z with
  | ind d ih =>
    cases d with
    | zero =>
      apply (Base.factor h.atlas (K.const 1)).congr
      exact Eventually.of_forall fun x => by simp [poly,ev_apply]
    | succ d =>
      obtain ⟨k,hk,g,a,w,u,hw,hg,ha,hu,⟨r,hr,ht⟩,he⟩ := hz.lower h hc
      have hu' : h.atlas.Expr u := ⟨⟨w,hw⟩,hu⟩
      exact (((Base.factor h.atlas ha).mul (Scale.Factor.unit _ hu' hr ht)).mul
        (ih k hk hw hg)).congr (he.mono fun _ hx => hx.symm)

theorem normal : (Base.scale h.atlas).Normal := by
  rintro f ⟨i,hi⟩
  rcases hi.prepared with h₀|⟨d,c,m,u,hc,hm,hu,⟨r,hr,ht⟩,he⟩
  · exact Or.inl h₀
  have hu' : h.atlas.Expr u := ⟨i,hu⟩
  exact (((Base.factor h.atlas hm).mul (Scale.Factor.unit _ hu' hr ht)).mul
    (h.polynomial i.property hc)).congr (he.mono fun _ hx => hx.symm)

include h in
theorem extend : ∃ L : Base l, L.Contains K ∧ L.known t := by
  let L := Scale.Normal.extension (h.normal)
  have hk : L.Contains K := fun _ hf => Base.factor h.atlas hf
  obtain ⟨z,hz⟩ := h.start
  have hz' : L.known z := h.normal (h.atlas.coord ⟨z,hz⟩)
  obtain ⟨_,c,s,hc,hs,_,he⟩ := hz
  exact ⟨L,hk,L.congr (L.add (hk hc) (L.mul (hk hs) hz')) (he.mono fun _ hx => hx.symm)⟩

end Immediate
end Tame
end STLC3
