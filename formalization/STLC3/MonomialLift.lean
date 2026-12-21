/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace FastSector
open Scale Tame.Preparation Taylor
variable {e a b c : ℕ × ℕ} {s t : Set (ℕ × ℕ)} {x y u v : Value tiny}
    {w : PlaneWeight} {k l n : ℕ} {f g : ℝ × ℝ → ℝ} {Ξ : Finset Power}

namespace Monom
open PlaneWeight
variable {p : ℝ × ℝ} {A B c₀ d : ℝ} {G : Block → ℝ}


def model (a : ℕ × ℕ) (c : ℝ) (p : ℝ × ℝ) := c * (p.1^a.1*p.2^a.2)

structure Lift (w : PlaneWeight) (n : ℕ) (f g : ℝ × ℝ → ℝ) (G : Block → ℝ) : Prop where
  source : AnalyticAt ℝ f 0
  smooth : ∀ p, AnalyticAt ℝ G (0,p)
  limit : ∀ p, 0 < p.1 → G (0,p) = g p
  scaled : ∀ p, ∀ᶠ z in 𝓝 ((0:ℝ),p), G z * z.1^n = f (w.stretch z)

def Principal (w : PlaneWeight) (f : ℝ × ℝ → ℝ) (a : ℕ × ℕ) (c : ℝ) :=
  ∃ G, Lift w (wt w a) f (model a c) G

lemma First.principal (h : First (support f) a w.R w.S)
    (hf : AnalyticAt ℝ f 0) : Principal w f a (Taylor.cell f a.1 a.2) := by
  obtain ⟨P,G,hP,hG⟩ := expand hf h.allows
  rw [face h hP] at hG
  refine ⟨G,hf,hG.analytic,fun p hp => (hG.value p hp).trans
    (initial_value _ _ _ hp),fun p => ?_⟩
  filter_upwards [hG.local_eq p] with z hz
  rw [mul_comm,hz,pow_zero,one_mul]

lemma flat_principal (hf : AnalyticAt ℝ f 0) (he : f =ᶠ[𝓝 0] 0)
    (w : PlaneWeight) (a : ℕ × ℕ) : Principal w f a 0 := by
  refine ⟨fun _ => 0,hf,fun _ => analyticAt_const,by simp [model],fun p => ?_⟩
  have ht := (w.analytic_stretch (0,p)).continuousAt.tendsto
  rw [stretch_zero] at ht
  filter_upwards [ht.eventually he] with z hz
  rw [zero_mul,hz]; rfl

def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ f p (p.1,0)
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ f p (0,p.2)

lemma dx_an (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (dx f) p :=
  analytic_eval hf.fderiv ((analytic_fst _).prod analyticAt_const)

lemma dy_an (hf : AnalyticAt ℝ f p) : AnalyticAt ℝ (dy f) p :=
  analytic_eval hf.fderiv (analyticAt_const.prod (analytic_snd _))

lemma dir {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {φ : α → ℝ}
    {p : α} (h : AnalyticAt ℝ φ p) (v : α) :
    HasDerivAt (fun t : ℝ => φ (p + t • v)) (fderiv ℝ φ p v) 0 := by
  have he := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  simpa only [zero_smul,add_zero,one_smul] using!
    ((show AnalyticAt ℝ φ (p + (0:ℝ) • v) by simpa using h).differentiableAt.hasFDerivAt.comp_hasDerivAt _ he)

end Monom
end FastSector

end STLC3
