/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CutBounds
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

namespace System.Cut
variable {β : ℝ} {A : Study}

/-- Include vertices and a zero jump even when extra profiles have
been prescribed. These moves are available with either sign of time. -/
def options (X : System m) (Z : Axis) (μ : ℝ) (M : Move) : Move :=
  (Move.ordinary X).choose ((Move.jumps Z μ).choose M)

lemma Pieces.options_mem (h : Pieces X Z μ M) : Pieces X Z μ (options X Z μ M) :=
  .either .vertex (.either (.jump μ le_rfl) h)

lemma options_lists (X : System m) (Z : Axis) (μ : ℝ) (M : Move) (n : ℕ) :
    ((options X Z μ M).many n).Lists X n :=
  Move.lists (fun _ hh => .inl hh) n

lemma options_hold (X : System m) (Z : Axis) (μ : ℝ) (M : Move)
    (ht : 0 ≤ t) (x : State) (n : ℕ) : (options X Z μ M).many n (t,x,x) := by
  have h := (Move.jumps_valid X Z μ).hold x t ht
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨x,.inr (.inl h),ih⟩

lemma common_restart (h : F.Comparison a 1 t S U M N)
    (hn : ∀ x, N (t,x,x)) (hs : ∀ q ∈ Icc 0 η, ∃ x, (x,0) ∈ S ∧ (x,0) ∈ U ∧ F.P x = γ q)
    (hw : ∀ s ∈ S, s.2 = 0) : F.RestartCut 1 t η γ S M := by
  intro q hq
  obtain ⟨y,hy,hy',he⟩ := hs _ hq
  refine ⟨(y,0),hy,he,?_⟩
  intro s hs u hu x _ hx hp
  have hh := h s hs (y,0) hy' _ _ hx (hn y)
  simp only [Frame.gain,hp,he,sub_self,norm_zero,mul_zero,sub_zero,hw _ hs,add_zero,neg_zero] at hh
  rw [hw _ hs,mul_zero]
  exact hh

lemma common_bounds (h : F.Comparison β 1 t (U₁ t ×ˢ {0}) (U₂ t ×ˢ {0}) M N)
    (ht : 0 < t) (hm : ∀ x, M (t,x,x)) (hn : ∀ x, N (t,x,x))
    (hf : ¬Distinct X (T F a)) (hs : X.paths 1 t ⊆ U₁ t)
    (hu : X.opposite.paths 1 t ⊆ U₂ t) :
    Nonempty (F.CutBounds β t (U₁ t ×ˢ {0}) (U₂ t ×ˢ {0}) M N) := by
  obtain ⟨γ,η,hg,hη,he⟩ := shared_cut hf ht
  refine ⟨γ,1,1,η,hg,one_pos,one_pos,hη,h,?_,?_⟩
  · refine common_restart h hn ?_ (fun _ h => h.2)
    intro q hq
    obtain ⟨x,hx,hy,he⟩ := he _ hq
    exact ⟨x,⟨hs hx,rfl⟩,⟨hu hy,rfl⟩,he⟩
  refine common_restart h.flip hm ?_ (fun _ h => h.2)
  intro q hq
  obtain ⟨x,hx,hy,he⟩ := he _ hq
  exact ⟨x,⟨hu hy,rfl⟩,⟨hs hx,rfl⟩,he⟩

/-- The two exhaustive cases for the cut. In the common-axis
case the only initial states needed are the actual sources. -/
theorem cut_cases (ho : F.Oriented X) (hX : X.drift 0 = 0) (hf : ¬X.PowerBall)
    (hb : 0 < β) (hs : X.Sources U₁) (hu : X.opposite.Sources U₂)
    (hi : Initial U₁) (hj : Initial U₂) (hp : ∀ t, X.paths 1 t ⊆ U₁ t)
    (hp' : ∀ t, X.opposite.paths 1 t ⊆ U₂ t)
    (hl : Pieces X F.Z μ M) (hr : Pieces X.opposite (-F.Z) μ N) (n k : ℕ) :
    ∃ V W : ℝ → Set (State × ℝ), Starts V ∧ Starts W ∧
      (∀ t, U₁ t ×ˢ {0} ⊆ V t) ∧ (∀ t, U₂ t ×ˢ {0} ⊆ W t) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (F.CutBounds β t (V t) (W t)
        ((options X F.Z μ M).many n) ((options X.opposite (-F.Z) μ N).many k)) := by
  obtain ⟨a,hg⟩ := generic_exists ho hX
  by_cases hn : Distinct X (T F a)
  · obtain ⟨A,hA⟩ := ray_profiles ho hX hf hg hn hs hu hb hl.options_mem hr.options_mem n k
    exact hA.bounds hs hu hi hj
  have he := (hl.options_mem.forward hg).source_comparison (hr.options_mem.backward hg)
    ho hX hf hb hs hu n k
  refine ⟨_,_,Starts.sources hs hi,Starts.sources hu hj,fun _ => Subset.rfl,fun _ => Subset.rfl,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t he ht
  exact common_bounds he ht (fun _ => options_hold _ _ _ _ (le_of_lt ht) _ _)
    (fun _ => options_hold _ _ _ _ (le_of_lt ht) _ _) hn (hp _) (hp' _)
end System.Cut

end STLC3
