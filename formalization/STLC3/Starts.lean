/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.LiftCharges
public import STLC3.SourceLists
public import STLC3.Protected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


open Tame
variable {m : ℕ} {X : System m} {F : Frame} {a t : ℝ} {S U : ℝ → Set State}
    {V : ℝ → Set (State × ℝ)} {B : X.Region} {δ : ℝ}
namespace System

/-- Weighted initial states, fixed before a layout receives prices. -/
structure Starts (V : ℝ → Set (State × ℝ)) : Prop where
  compact : ∀ᶠ t in 𝓝[>] (0:ℝ), IsCompact (V t)
  tame : ∀ᶠ t in 𝓝[>] (0:ℝ), Rel (· ∈ V t)
  origin : ∀ᶠ t in 𝓝[>] (0:ℝ), (0 : State × ℝ) ∈ V t
  weights : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ V t, 0 ≤ s.2
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ V t, ‖s.1‖ ≤ ε

lemma Initial.rel (h : Fibres S) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Rel (· ∈ S t) := by
  obtain ⟨P,hp,he⟩ := h
  filter_upwards [he] with t ht
  exact (hp.comp ((Func.const t).prod Func.id)).congr fun x => (ht x).symm

lemma Starts.sources (h : X.Sources S) (hi : Initial S) :
    Starts (fun t => S t ×ˢ {0}) := by
  refine ⟨hi.mono fun _ h => h.1.prod isCompact_singleton,?_,hi.mono fun _ h => ⟨h.2,rfl⟩,
    Eventually.of_forall fun _ s hs => (show s.2 = 0 from hs.2).ge,?_⟩
  · filter_upwards [Initial.rel h.tame] with t ht
    exact (ht.comp Func.fst).and (Func.snd.eq (Func.const 0))
  intro ε hε
  obtain ⟨C,hC,he⟩ := (h.front 0 0).budget
  filter_upwards [he,Ioo_mem_nhdsGT (div_pos hε hC)] with t he ht s hs
  exact (he _ hs.1).1.trans (by rw [mul_comm]; exact ((lt_div_iff₀ hC).mp ht.2).le)

lemma Starts.union {W : ℝ → Set (State × ℝ)} (h : Starts V) (h' : Starts W) :
    Starts (fun t => V t ∪ W t) := by
  refine ⟨(h.compact.and h'.compact).mono fun _ h => h.1.union h.2,
    (h.tame.and h'.tame).mono fun _ h => h.1.or h.2,h.origin.mono fun _ h => .inl h,?_,?_⟩
  · filter_upwards [h.weights,h'.weights] with t hv hw s hs
    exact hs.elim (hv s) (hw s)
  intro ε hε
  filter_upwards [h.small _ hε,h'.small _ hε] with t hv hw s hs
  exact hs.elim (hv s) (hw s)

end System

/-- Uniform choice for all prices and all layouts of the prescribed
length. The chart, budget and weighted sources remain fixed. -/
structure Depot (X : System m) where
  B : X.Region
  δ : ℝ
  chart : System.Chart B δ
  S : Set (State × ℝ)
  T : ℝ
  compact : IsCompact S
  tame : Rel (· ∈ S)
  origin : 0 ∈ S
  weights : ∀ s ∈ S, 0 ≤ s.2
  pos : 0 < T
  small : T ≤ δ
  size : ∀ s ∈ S, ‖s.1‖ + B.M*T ≤ δ

def Depot.price (D : Depot X) (L : Layout m) (h : ∀ i ∈ L, 1 ≤ i.2) : PriceData X :=
  ⟨D.B,D.δ,D.chart,D.S,L,D.T,D.compact,D.origin,D.weights,h,D.pos,D.small,D.size⟩

theorem System.Starts.depot (h : System.Starts V) (hc : System.Chart B δ) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ∃ D : Depot X, D.S = V T ∧ D.T = T ∧ D.B = B ∧ D.δ = δ := by
  filter_upwards [h.compact,h.tame,h.origin,h.weights,h.small _ (half_pos hc.pos),
    Ioo_mem_nhdsGT hc.pos,Ioo_mem_nhdsGT (div_pos (half_pos hc.pos) B.Mpos)]
    with t hh he ho hw hs ht h'
  refine ⟨⟨B,δ,hc,V t,t,hh,he,ho,hw,ht.1,ht.2.le,?_⟩,rfl,rfl,rfl,rfl⟩
  intro s hp
  linarith only [hs _ hp,(lt_div_iff₀ B.Mpos).mp h'.2]

end STLC3
