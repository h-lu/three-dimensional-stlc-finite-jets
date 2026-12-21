/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ChainSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace IntervalChain
open Scale
variable {Ω : Type} {U : Ultrafilter Ω} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Ω → ℕ → ℝ → E} {Z : Ω → ℕ → ℝ → ℝ}
  {x y z C : Ω → ℝ} {M N H K : Value U} {d n : ℕ}

namespace Sample
variable {F : Sample Ω}

variable {ε δ : ℝ} {L : Ω → ℝ}


def threshold (F : Sample Ω) (L : Ω → ℝ) (i : Ω) (t : ℝ) :=
  F.G i t / L i + F.e i

def amount (F : Sample Ω) (L : Ω → ℝ) (i : Ω) :=
  F.C i*((F.b i-F.a i)+F.mass i*L i)

def Often (F : Sample Ω) (U : Ultrafilter Ω) (Y : Ω → ℕ → ℝ → E) (L : Ω → ℝ)
    (δ ε : ℝ) (n : ℕ) :=
  ∀ᶠ i in U, Hits (Icc (F.a i) (F.b i)) n
    (Good (Y i 0) (F.threshold L i) δ ε)

def Budget (d : ℕ) (δ : ℝ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, ∃ η : ℝ, 0 < η ∧
    ∀ {Ω : Type} {U : Ultrafilter Ω} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : Sample Ω) (Y : Ω → ℕ → ℝ → E) (L : Ω → ℝ),
      F.Drives U d Y → 0 < along U L →
      (∀ᶠ i in U, F.mass i ≤ D) → (∀ᶠ i in U, F.amount L i ≤ η) →
      F.Often U Y L δ ε n

theorem budget (k : ℕ) (hδ : 0 < δ) (hd : δ ≤ 1/16) :
    ∃ n : ℕ, 0 < n ∧ Budget (k+1) δ n := by
  obtain ⟨m,hm,h⟩ := differential_count k hδ hd
  refine ⟨m,hm,fun ε he D => ?_⟩
  obtain ⟨η,hη,hg⟩ := h ε he D
  refine ⟨η,hη,?_⟩
  intro Ω U E _ _ F Y L hz hl ha hb
  filter_upwards [hz,along_pos.mp hl,ha,hb] with i hi hp ht hw
  refine hg hi.le ?_ ?_ (hi.weighted hp) ht ?_
  · intro x hx y hy hxy
    exact add_le_add_left (div_le_div_of_nonneg_right (hi.mono hx hy hxy) hp.le) _
  · intro x hx
    exact add_nonneg (div_nonneg (hi.base x hx) hp.le) hi.nn
  rwa [hi.weight_int]

lemma Budget.weak (hb : Budget d δ n) (h : F.Uniform U) (hy : F.Drives U d Y) :
    ∃ l : ℝ, 0 < l ∧ F.Often U Y (fun _ => l) δ 1 n := by
  obtain ⟨D,hD,ha⟩ := at_most h.total
  obtain ⟨C,hC,hc⟩ := at_most h.const
  obtain ⟨η,hη,hg⟩ := hb 1 one_pos D
  have h₁ : 0 < D := by linarith
  have h₂ : 0 < C := by linarith
  let l := η/(2*C*D)
  have hl : 0 < l := by unfold l; positivity
  refine ⟨l,hl,hg F Y _ hy (scalar_pos.mpr hl) ha ?_⟩
  have hw : along U (fun i => F.b i-F.a i) ≪ₐ 1 := h.width
  filter_upwards [hc,ha,eventually_small hw (show 0 < D*l by positivity),hy] with i hi ht he hf
  have h₀ : 0 ≤ F.mass i := hf.mass
  unfold amount
  calc
    _ ≤ C * (D*l+D*l) := mul_le_mul hi
      (add_le_add ((le_abs_self _).trans he.le) (mul_le_mul_of_nonneg_right ht hl.le))
      (add_nonneg (sub_nonneg.mpr hf.le) (mul_nonneg h₀ hl.le)) h₂.le
    _ = η := by unfold l; field_simp; ring

lemma Budget.strong (hb : Budget d δ n) (h : F.Uniform U) (hy : F.Drives U d Y)
    (hl : 0 < along U L) (hs : along U F.mass * along U L ≪ₐ 1) (he : 0 < ε) :
    F.Often U Y L δ ε n := by
  obtain ⟨D,_,ha⟩ := at_most h.total
  obtain ⟨η,hη,hg⟩ := hb ε he D
  apply hg _ _ _ hy hl ha
  have ht : along U (F.amount L) ≪ₐ 1 :=
    (h.const.bounded _).faint (h.width.add hs)
  filter_upwards [eventually_small ht hη] with i hi
  exact (le_abs_self _).trans hi.le

end Sample
end IntervalChain
end STLC3
