/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.FlowScaledCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame Tame.Preparation Transport Transport.Sheet MonotoneChart Taylor
variable {m n : ℕ} {F : Frame} {X : System m} {H : Fan F X} {V : View H}
    {C : Lens V} {i j : Label m} {k : ℕ} {Y W : Space → Space}
    {M R T : Value tiny} {u v r : ℝ}


variable {P : Pattern C} {S D E : Spot} {N a b : Value tiny}

namespace Lens.Model
open PlaneWeight
variable {w : PlaneWeight} {L : ℕ} (A : C.Model w 0 L i)
    {p q : Space} {a b : ℝ}

local notation "Ψ" => world (w := w) (L := L) (C := C)
local notation "δ₀" => V.δ w i

variable {A} {B : BoxTime → Space} {Φ : ℝ → Space → Space}

variable {D₁ : BoxTime → Space} {t : ℝ}

lemma Explicit.global (e : A.Explicit Φ) (hd : 0 < δ₀) (p : Space) (t : ℝ) :
    ∃ B, A.Carries Φ p t B := by
  let U := {a : ℝ | ∃ B, A.Carries Φ p a B}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    rintro a ⟨B,hB⟩
    have ht : Tendsto (fun t : ℝ => (p,t)) (𝓝 a) (𝓝 (p,a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually hB.near).mono fun _ hh => ⟨B,hh⟩
  have hc : IsClosed U := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨D,hD⟩ := e.local_flow (Φ a p)
    have ht : Tendsto (fun t : ℝ => (Φ t p,a-t)) (𝓝 a) (𝓝 (Φ a p,0)) := by
      have h₁ : Tendsto (fun t : ℝ => Φ t p) (𝓝 a) (𝓝 (Φ a p)) :=
        (e.smooth.tendsto (a,p)).comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
      exact h₁.prodMk_nhds (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 a)).const_sub a)
    apply (ht.eventually hD.near).mono
    rintro b hb ⟨B,hB⟩
    exact ha (hB.next e hd (t := a) hb)
  have he : U = univ := IsClopen.eq_univ ⟨hc,hu⟩ ⟨0,e.local_flow p⟩
  exact show t ∈ U by rw [he]; exact mem_univ _

def line (c t : ℝ) (p : Space) : Space := (p.1+t*c,p.2)

lemma straight {c : ℝ} (h : ∀ p, A.limit p = (c,0,0)) :
    A.Explicit (line c) := by
  refine ⟨by unfold Function.uncurry line; fun_prop,by simp [line],?_,?_⟩
  · intro a b p
    simp only [line,add_mul,add_assoc]
  intro r t hr
  rw [h] at hr
  have hf : HasDerivAt (fun u => (r u).1) c t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hr
  have hs : HasDerivAt (fun u => (r u).2) (0,0) t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hr
  have hx := hf.add (((hasDerivAt_id' t).neg).mul_const c)
  have hw := hx.prodMk hs
  simpa only [one_mul,neg_mul,add_neg_cancel] using! hw

end Lens.Model
end FastSector

end STLC3
