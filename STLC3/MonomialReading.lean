/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.MonomialEuler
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


variable {α β : ℝ → ℝ}

lemma normalize (h : AnalyticAt ℝ α 0) (hn : 0 < along tiny α)
    (hw : along tiny α ≍ₐ grain^k) :
    ∃ u : ℝ → ℝ, ∃ b : ℝ, 0 < b ∧ Tendsto u (tiny : Filter ℝ) (𝓝 b) ∧
    ∀ᶠ s in tiny, s^k*u s = α s := by
  have he := real_lead h hw.1
  have ht := (positive_iff he hn.le).mpr hw.2
  refine ⟨_,_,ht,he.scaled.mono_left tiny_le,?_⟩
  filter_upwards [tiny_pos] with s hs
  exact mul_inv_cancel_left₀ (pow_ne_zero _ hs.ne') _

lemma Principal.eval (h : Principal w f a c₀)
    (hx : AnalyticAt ℝ α 0) (hy : AnalyticAt ℝ β 0)
    (hp : 0 < along tiny α) (hq : 0 < along tiny β)
    (hu : along tiny α ≍ₐ w.R) (hv : along tiny β ≍ₐ w.S) :
    along tiny (fun s => f (α s,β s)) - scalar tiny c₀ * val a (along tiny α) (along tiny β)
      ≪ₐ val a (along tiny α) (along tiny β) := by
  obtain ⟨G,hG⟩ := h
  obtain ⟨u,b,hb,ht,he⟩ := normalize hx hp hu
  obtain ⟨v,d,_,hs,hh⟩ := normalize hy hq hv
  let p := (b,d)
  let z (s : ℝ) := (s,u s,v s)
  have ht' : Tendsto z (tiny : Filter ℝ) (𝓝 (0,p)) :=
    tiny_limit.prodMk_nhds (ht.prodMk_nhds hs)
  let E := fun s => G (z s) - model a c₀ (u s,v s)
  have hd : along tiny E ≪ₐ 1 := by
    apply infinitesimal.mpr
    have hm : Continuous (model a c₀) := by unfold model; fun_prop
    have ht₁ := ((hG.smooth p).continuousAt.tendsto.comp ht').sub
      ((hm.tendsto _).comp (ht.prodMk_nhds hs))
    rwa [hG.limit p hb,sub_self] at ht₁
  have eq : along tiny (fun s => f (α s,β s)) - scalar tiny c₀ * val a (along tiny α) (along tiny β) =
      along tiny E * grain^(wt w a) := by
    apply along_eq.mpr
    filter_upwards [ht'.eventually (hG.scaled p),he,hh] with s h₁ h₂ h₃
    change f (α s,β s) - c₀*(α s^a.1*β s^a.2) = E s * s^(wt w a)
    have hz : w.stretch (z s) = (α s,β s) := Prod.ext h₂ h₃
    unfold E
    rw [sub_mul,← hz,← h₁,← h₂,← h₃]
    simp only [z,model,wt,level,zero_add,pow_add,pow_mul,mul_pow]
    ring
  rw [eq,← val_wt]
  exact (hd.bounded _).trans ((hu.2.pow _).mul (hv.2.pow _))

end Monom
end FastSector

end STLC3
