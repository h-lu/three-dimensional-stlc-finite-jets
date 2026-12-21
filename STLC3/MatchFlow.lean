/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ThinContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace System
open Tame RayHeight

variable {m : ℕ} {X : System m} {F : Frame} {i j : Label m}
variable {x y z a b t : ℝ} {p q u v w : State}

namespace Cut
variable {V W : Field}

open Tame.Radius
variable {L B : Axis} {f g : ℝ → ℝ} {s r θ ε δ η γ c d : ℝ} {n k l : ℕ}

variable {α C : ℝ} {P : State → ℝ → Prop} {u' v' : ℝ → ℝ} {p' q' : ℝ → State}

namespace Transit
variable (D : Transit X (T F a) i) (W : Transit X (T F a) j)


lemma retouch_limit (θ : ℝ) (hf : Flat f) (hp : Tendsto p' (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun y => D.baseY θ (p' y)) (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun y => D.retouch θ f (p' y)) (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun y => T F a (p' y)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((T F a).continuous.tendsto _).comp hp
  exact (D.surface_limit θ).comp (((hy.mono_right nhdsWithin_le_nhds).prodMk_nhds
    (hf.curve.limit.comp hy)).prodMk_nhds hx)

lemma tap_transverse (θ : ℝ) (hf : Flat f) (hx : Tendsto g (𝓝[>] 0) (𝓝 0)) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), T F a (D.line θ f y (g y)) = g y ∧
      T F a (D.tap W θ f n y (g y)) = g y + kick n y := by
  filter_upwards [(grid_tends hf hx).eventually (D.chart_surface θ),
    ((D.line_tends θ hf hx).prodMk_nhds (kick_tends n)).eventually W.shift] with y he hs
  have hh : T F a (D.line θ f y (g y)) = g y := congrArg Prod.snd he
  exact ⟨hh,hs.trans (congrArg (· + kick n y) hh)⟩

lemma step_retouch (θ : ℝ) (hf : Flat f) (hg : Flat g) (hx : Tendsto u' (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun y => W.baseY θ (D.line θ f y (u' y))) (𝓝[>] 0) (𝓝[>] 0)) (n : ℕ) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      let p := D.line θ f y (u' y)
      W.flow (W.retouch θ g p,kick n y) =
        W.line θ g (W.baseY θ p) (u' y + kick n y) := by
  have ht := ((hv.mono_right nhdsWithin_le_nhds).prodMk_nhds
    (hg.curve.limit.comp hv)).prodMk_nhds hx
  filter_upwards [D.tap_transverse W θ hf hx n,(ht.prodMk_nhds (kick_tends n)).eventually
    (W.line_step θ)] with y he hs
  dsimp only [retouch]
  rw [he.1]
  exact hs.symm

lemma transmit (h : Thin F α P) (hd : D.Resolves θ α) (hw : W.Resolves θ α)
    (hf : Flat f) (hg : Flat g) (hx : Tendsto u' (𝓝[>] 0) (𝓝 0))
    (hv : Tendsto (fun y => W.baseY θ (D.line θ f y (u' y))) (𝓝[>] 0) (𝓝[>] 0))
    (n : ℕ) (hy : Tendsto (fun y => D.baseY θ (D.tap W θ f n y (u' y))) (𝓝[>] 0) (𝓝[>] 0)) :
    ∀ᶠ y in 𝓝[>] (0:ℝ),
      let p := D.line θ f y (u' y)
      let v := W.baseY θ p
      let w := D.baseY θ (D.tap W θ f n y (u' y))
      let x := u' y + kick n y
      let ε := y^(precision n+3)
      P p ε → P (W.line θ g v (u' y)) ε → P (W.line θ g v x) ε → P (D.line θ f w x) ε →
      |D.crossingError W θ f y (u' y)| ≤ y^n := by
  have hp := D.line_tends θ hf hx
  have hq := W.retouch_limit θ hg hp hv
  have hr := D.tap_tends W θ hf hx n
  filter_upwards [Ioo_mem_nhdsGT one_pos,D.tap_derivative W θ hf hx n,
    D.tap_transverse W θ hf hx n,D.step_retouch W θ hf hg hx hv n,
    W.matched h hw hg hp hv (precision n+2),W.move_near h hp hq (kick_tends n) (precision n+1),
    D.matched h hd hf hr hy (precision n)] with y h₀ he ht hs hb hm ha
  dsimp only
  intro hp hw hw' hd
  have hle (k : ℕ) (hk : k ≤ precision n+3) := pow_le_pow_of_le_one h₀.1.le h₀.2.le hk
  have h₁ := hb hp (by unfold retouch; rw [ht.1]; exact hw)
  have h₂ := hm h₁.1 (by rw [hs]; exact h.enlarge hw' (hle _ (by omega)))
  have h₃ := ha h₂ (by unfold retouch; rw [ht.2]; exact h.enlarge hd (hle _ (by omega)))
  exact he.2 h₃.2

def Tile (θ : ℝ) (f : ℝ → ℝ) (P : State → ℝ → Prop) (η y x ε : ℝ) :=
  ∀ v : ℝ, |v-y| ≤ η*y → P (D.line θ f v x) ε

lemma tile_at (ht : D.Tile θ f P η y x ε) (hη : 0 < η) (hy : 0 < y) :
    P (D.line θ f y x) ε :=
  ht _ (by rw [sub_self,abs_zero]; exact (mul_pos hη hy).le)

lemma stays_pos (hη : η < 1) (hp : Tendsto u' (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ y in 𝓝[>] (0:ℝ), |u' y-y| ≤ η*y) :
    Tendsto u' (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨hp,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with y hh hy
  change 0 < u' y
  linarith only [(abs_le.mp hh).1,mul_lt_mul_of_pos_right hη hy]


end Transit

end Cut
end System
end STLC3
