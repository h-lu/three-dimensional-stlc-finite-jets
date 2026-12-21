/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FibreDerivative
public import STLC3.TameNeighborhood
public import STLC3.UniformEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Radius Preparation STLC3.Scale
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℝ × ℝ → E} {a b : ℝ × ℝ → ℝ}

/-- Equality also just outside the endpoints, for time derivatives. -/
def StripEq {Y : Type} (f g : ℝ × ℝ → Y) :=
  ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1,
    (fun v => f (s,v)) =ᶠ[𝓝 u] (fun v => g (s,v))

def OnStrip (f : ℝ × ℝ → E) := ∃ g, Func g ∧ StripEq f g

namespace StripEq
variable {Y Z H : Type} {p q : ℝ × ℝ → Y} {p' q' : ℝ × ℝ → Z}

lemma point (h : StripEq p q) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, p (s,u) = q (s,u) :=
  h.mono fun _ he u hu => (he u hu).self_of_nhds

lemma selected (h : StripEq p q) {u : ℝ → ℝ}
    (hu : ∀ᶠ s in 𝓝[>] (0:ℝ), u s ∈ Icc (0:ℝ) 1) :
    (fun s => p (s,u s)) =ᶠ[tiny] (fun s => q (s,u s)) :=
  ((h.point.and hu).mono fun _ he => he.1 _ he.2).filter_mono tiny_le

lemma map (h : StripEq p q) (L : Y → H) :
    StripEq (fun x => L (p x)) (fun x => L (q x)) := by
  filter_upwards [h] with s hs u hu
  exact (hs u hu).mono fun _ he => congrArg L he

lemma map₂ (h : StripEq p q) (h' : StripEq p' q') (L : Y → Z → H) :
    StripEq (fun x => L (p x) (p' x)) (fun x => L (q x) (q' x)) := by
  filter_upwards [h,h'] with s hs ht u hu
  filter_upwards [hs u hu,ht u hu] with v hv hw
  exact congrArg₂ L hv hw

lemma symm (h : StripEq p q) : StripEq q p := h.mono fun _ he u hu => (he u hu).symm

lemma trans {r : ℝ × ℝ → Y} (h : StripEq p q) (h' : StripEq q r) :
    StripEq p r := (h.and h').mono fun _ he u hu => (he.1 u hu).trans (he.2 u hu)

end StripEq

namespace OnStrip

lemma of_func (h : Func f) : OnStrip f := ⟨_,h,Eventually.of_forall fun _ _ _ => .rfl⟩

lemma const (x : E) : OnStrip (fun _ => x) := of_func (Func.const _)

lemma analytic [CompleteSpace E] (h : ∀ u ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (0,u)) :
    OnStrip f := by
  have hk : IsCompact ({(0:ℝ)} ×ˢ Icc (0:ℝ) 1) := isCompact_singleton.prod isCompact_Icc
  obtain ⟨g,hg,he⟩ := near_compact hk (f := f) (by
    rintro ⟨s,u⟩ ⟨(rfl : s = 0),hu⟩; exact h u hu)
  refine ⟨g,hg,?_⟩
  have ht : ∀ᶠ s in 𝓝 (0:ℝ), ∀ u ∈ Icc (0:ℝ) 1, f =ᶠ[𝓝 (s,u)] g :=
    tube (P := fun z => f =ᶠ[𝓝 z] g) isCompact_Icc fun u hu =>
      (he (0,u) ⟨rfl,hu⟩).eventuallyEq_nhds
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with s hs u hu
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hs u hu)

lemma parameter {w : ℝ → ℝ} (h : one.known w) : OnStrip (fun z => w z.1) := by
  obtain ⟨g,hg,he⟩ := one_model h
  exact ⟨_,hg.comp Func.fst,he.mono fun _ hs _ _ => Eventually.of_forall fun _ => hs⟩

lemma congr (h : OnStrip f) (he : StripEq f g) : OnStrip g := by
  obtain ⟨p,hp,hh⟩ := h
  exact ⟨_,hp,he.symm.trans hh⟩

lemma map (h : OnStrip f) {L : E → F} (hl : Func L) :
    OnStrip (fun z => L (f z)) := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨_,hl.comp hp,he.map L⟩

lemma map₂ {j : ℝ × ℝ → F} (h : OnStrip f) (k : OnStrip j) (L : E → F → G)
    (hl : ∀ (p : ℝ × ℝ → E) (q : ℝ × ℝ → F), Func p → Func q → Func (fun z => L (p z) (q z))) :
    OnStrip (fun z => L (f z) (j z)) := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,hh⟩ := k
  exact ⟨_,hl p q hp hq,he.map₂ hh L⟩


lemma add (h : OnStrip f) (k : OnStrip g) : OnStrip (fun z => f z + g z) :=
  h.map₂ k (· + ·) fun _ _ p q => p.add q

lemma sub (h : OnStrip f) (k : OnStrip g) : OnStrip (fun z => f z - g z) :=
  h.map₂ k (· - ·) fun _ _ p q => p.sub q

lemma smul (h : OnStrip a) (k : OnStrip f) : OnStrip (fun z => a z • f z) :=
  h.map₂ k (· • ·) fun _ _ p q => p.smul q

lemma mul (h : OnStrip a) (k : OnStrip b) : OnStrip (fun z => a z * b z) := h.smul k

lemma div (h : OnStrip a) (k : OnStrip b) : OnStrip (fun z => a z / b z) :=
  h.map₂ k (· / ·) fun _ _ p q => p.div q

lemma pow (h : OnStrip a) (n : ℕ) : OnStrip (fun z => a z^n) :=
  h.map (Func.id.pow n)

lemma abs (h : OnStrip a) : OnStrip (fun z => |a z|) := h.map Func.id.abs

lemma inv (h : OnStrip a) : OnStrip (fun z => (a z)⁻¹) := h.map Func.id.inv

lemma clm [FiniteDimensional ℝ E] {D : ℝ × ℝ → E →L[ℝ] F}
    (h : OnStrip D) (k : OnStrip f) : OnStrip (fun z => D z (f z)) :=
  h.map₂ k (fun L x => L x) fun _ _ p q => p.clm q

lemma linear (h : OnStrip f) (L : E →L[ℝ] F) : OnStrip (fun z => L (f z)) :=
  h.map (Func.linear L)

lemma deriv (h : OnStrip a) :
    OnStrip (fun z => _root_.deriv (fun v => a (z.1,v)) z.2) := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨_,hp.deriv Func.fst Func.snd,?_⟩
  filter_upwards [he] with s hs u hu
  exact (hs u hu).eventuallyEq_nhds.mono fun _ hv => hv.deriv_eq
end OnStrip
end Tame
end STLC3
