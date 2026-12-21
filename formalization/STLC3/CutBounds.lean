/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SharedCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open STLC3.System
variable {m : ℕ} {X : System m} {F : Frame} {a c t δ : ℝ} {B : X.Region}
    {b : ℝ≥0} {M N : System.Move} {n k : ℕ} {S U : Set (State × ℝ)}
    {x y : State} {p : Plane} {s r : State × ℝ} {w u v : Plan m}
    {D : PriceData X} {J : PriceData X.opposite}

variable {γ : ℝ → Plane} {C η ε l α q : ℝ} {j : Label m}

variable {U₁ U₂ : ℝ → Set State} {M₁ M₂ : Move} {μ : ℝ} {L Z : Axis}

/-- Uniform comparison and restart data, with no prices in the hypotheses. -/
structure Frame.CutBounds (F : Frame) (a t : ℝ) (S U : Set (State × ℝ))
    (M N : Move) where
  arc : ℝ → Plane
  c : ℝ
  C : ℝ
  η : ℝ
  regular : RegularCut arc
  pos : 0 < c
  rate : 0 < C
  rad : 0 < η
  compare : F.Comparison a c t S U M N
  left : F.RestartCut C t η arc S M
  right : F.flip.RestartCut C t η arc U N

def Frame.CutBounds.flip (H : F.CutBounds a t S U M N) : F.flip.CutBounds a t U S N M :=
  ⟨H.arc,H.c,H.C,H.η,H.regular,H.pos,H.rate,H.rad,H.compare.flip,H.right,
    by rw [Frame.flip_flip]; exact H.left⟩

namespace System.Cut

lemma Included.sources (h : Included M N) (hs : X.Sources U₁) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ U₁ t, ∀ y, M (t,x,y) → N (t,x,y) := by
  obtain ⟨C,hc,hh⟩ := (hs.front 0 0).budget
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [hh,Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT (div_pos hr hc)]
    with t hu ht ht' x hx y hy
  refine he (a := (t,x)) ?_ ht.1.le _ hy
  rw [mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.1.le]
  exact max_lt ht.2 ((hu _ hx).1.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp ht'.2))

lemma Menu.source_comparison (h : Menu X L F.Z μ false M) (h' : Menu X L F.Z μ true N)
    (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall) (ha : 0 < a)
    (hs : X.Sources U₁) (hu : X.opposite.Sources U₂) (n k : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      F.Comparison a 1 t (U₁ t ×ˢ {0}) (U₂ t ×ˢ {0}) (M.many n) (N.many k) := by
  obtain ⟨V,hv,_,he⟩ := h
  obtain ⟨W,hw,_,he'⟩ := h'
  change V.Valid X F.Z at hv
  change W.Valid X.opposite (-F.Z) at hw
  have ht := (hv.many n).compare rfl (hw.many k) (hs.front F.Z 0)
    (hu.front (-F.Z) 0) ho hX hf ha
  filter_upwards [ht,(he.many hv n).sources hs,(he'.many hw k).sources hu]
    with t ht he he' s hs r hr x y hx hy
  rw [show s.2 = 0 from hs.2,show r.2 = 0 from hr.2,add_zero,mul_zero,neg_zero]
  exact ht _ hs.1 _ hr.1 x y (he _ hs.1 x hx) (he' _ hr.1 y hy)

lemma RayTests.bounds {A : Study} {β : ℝ}
    (h : RayTests A X F a β U₁ U₂ M N)
    (hs : X.Sources U₁) (hu : X.opposite.Sources U₂) (hi : Initial U₁) (hj : Initial U₂) :
    ∃ V W : ℝ → Set (State × ℝ), Starts V ∧ Starts W ∧
      (∀ t, U₁ t ×ˢ {0} ⊆ V t) ∧ (∀ t, U₂ t ×ˢ {0} ⊆ W t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (F.CutBounds β t (V t) (W t) M N) := by
  obtain ⟨H⟩ := h.bound.lifts h.valid
  refine ⟨H.starts U₁,H.flip.starts U₂,H.starts_ok hs hi,H.flip.starts_ok hu hj,
    fun _ _ hg => Or.inl hg,fun _ _ hg => Or.inl hg,?_⟩
  filter_upwards [H.safe h.valid,H.flip.safe h.valid.flip,H.launch h.left,
    H.flip.launch h.right,self_mem_nhdsWithin] with t h₁ h₂ h₃ h₄ ht
  rw [← h.frame,← h.price]
  refine ⟨fun q => q • A.dir,H.c,H.C,t,RegularCut.ray (by rw [h.direction_eq]; exact direction_ne _),
    H.pos,H.coeff,ht,?_,h₁.restart h₃,h₂.restart h₄⟩
  intro s hs r hr x y hx hy
  exact h₁.compare h₃ h₄ (le_of_lt ht) hs hr hx hy

end System.Cut

end STLC3
