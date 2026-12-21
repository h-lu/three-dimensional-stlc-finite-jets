/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.PositiveBase

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame
open Sturm

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {l : Filter E} {K : Base l}

lemma Func.zpow {f : E → ℝ} (hf : Func f) (n : ℤ) : Func (fun x => f x ^ n) := by
  cases n with
  | ofNat n => simpa using hf.pow n
  | negSucc n => simpa [zpow_negSucc] using (hf.pow (n+1)).inv

namespace Radius

def Joint (f : E × ℝ → ℝ) (d : ℕ) (k : ℤ) (A : E × ℝ → ℝ) (x : E) :=
  AnalyticAt ℝ A (x,0) ∧ ∀ᶠ z in 𝓝 (x,(0:ℝ)), 0 < z.2 →
    f (z.1,z.2^d) = z.2^k * A z

variable {f : E × ℝ → ℝ} {d : ℕ} {k : ℤ}

lemma Ramified.joint (h : Regular K) (hf : Func f) (hr : Ramified K f d k) :
    ∃ A, ∀ᶠ x in l, Joint f d k A x ∧ A (x,0) ≠ 0 := by
  obtain ⟨hd,P,_,_,_,p,F,hp,hF,he⟩ := hr
  let A := fun z : E × ℝ => F (p z.1,z.2)
  let R := fun z : (E × P) × ℝ => f (z.1.1,z.2^d) = z.2^k * F (z.1.2,z.2)
  have hR : Rel R := by
    have x := Func.fst (E := E × P) (F := ℝ)
    have y := Func.snd (E := E × P) (F := ℝ)
    exact (hf.comp ((Func.fst.comp x).prod (y.pow d))).eq
      ((y.zpow k).mul (hF.comp ((Func.snd.comp x).prod y)))
  have hh := h.joint hR (h.point.prod hp) (he.mono fun _ hx => hx.2.2)
  refine ⟨A,?_⟩
  filter_upwards [hh,he,h.analytic hp] with x hx hx' hxp
  exact ⟨⟨hx'.1.comp_of_eq ((hxp.comp (analytic_fst (x,(0:ℝ)))).prod (analytic_snd _)) rfl,hx⟩,hx'.2.1⟩

theorem joint (h : Regular K) (hf : Func f) :
    ∃ d : ℕ, 0 < d ∧ ∃ (k : ℤ) (A : E × ℝ → ℝ), (A = 0 ∨ ∀ᶠ x in l, A (x,0) ≠ 0) ∧
      ∀ᶠ x in l, Joint f d k A x := by
  have hx := (param h.point).prod ((field K).tuple_scalar (radius K))
  rcases ramified (f := f) (hf (field K) hx).scalar with h₀|⟨d,k,hr⟩
  · refine ⟨1,one_pos,0,0,Or.inl rfl,?_⟩
    have hh := h.joint (hf.eq (Func.const 0)) h.point (eventually_curry_iff.mp h₀)
    filter_upwards [hh] with x hx
    refine ⟨analyticAt_const,?_⟩
    filter_upwards [hx] with z hz hp
    simpa using hz hp
  obtain ⟨A,hA⟩ := hr.joint h hf
  exact ⟨d,hr.1,k,A,Or.inr (hA.mono fun _ hx => hx.2),hA.mono fun _ hx => hx.1⟩

end Radius
end Tame
end STLC3
