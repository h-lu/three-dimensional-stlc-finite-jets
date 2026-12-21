/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TwinSector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular
variable {m : ℕ} {X : System m} {i j : Label m} {x y p q : State}
  {a t r z b d u v C M : ℝ} {Q : ℝ → State} {f g : State → ℝ}

variable {Y : Coordinates} {I : Space → State} {B h : ℝ → ℝ}
  {k : Position.Kernel} {ρ : ℝ → ℝ}

variable (G : Chart X i j)

variable {Z R S α β : ℝ → ℝ}

variable {F : Frame} {L : State ≃L[ℝ] Space} {K : Space → ℝ}

variable {φ : ℝ → ℝ}

variable {n : Axis} {N : ℝ → Axis}

open Turn System.Cut
variable {J L₁ L₂ : Axis} {E W : State}

variable {s : ℝ} {n₀ k l : ℕ} {P : ℝ → State}

variable {D : Channel F X i} {V : Channel F X j}


variable {c e : ℝ}

lemma apart_neg (h : Apart F E W) : Apart F E (-W) := by
  apply Apart.symm
  have he : area F (-W) E = -area F W E := by simpa using area_parallel F E W 1
  exact he.trans_ne (neg_ne_zero.mpr h.symm)

theorem sector_supply (hf : F.Z (X.vertex i 0) = 0)
    (hw : Apart F (X.vertex i 0) W) (hc : 0 < c) (he : X.vertex j 0 = c • X.vertex i 0)
    (hJ : J (F.point 0 1) = 0) (hp : 0 < J (X.vertex i 0)) (hb : 0 ≤ b) :
    ∃ S : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q, Opposed F X i j Q b →
      (∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ J (Q s)) → Sector F X i W Q →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S.sets τ, 0 < F.gain a x (Q s) := by
  obtain ⟨U⟩ := Anchor.exists_of_fast hw hf
  have hv : Apart F (X.vertex j 0) (-W) := by
    apply Apart.symm
    rw [Apart,he,area_parallel]
    exact mul_ne_zero hc.ne' (neg_ne_zero.mpr hw.symm)
  obtain ⟨V⟩ := Anchor.exists_of_fast hv (by rw [he,map_smul,hf,smul_zero])
  obtain ⟨D,hd⟩ := U.channel hJ hp
  obtain ⟨E,hh⟩ := V.channel hJ (by rw [he,map_smul,smul_eq_mul]; exact mul_pos hc hp)
  have h : Twin D E := by
    refine ⟨by rw [hd,hh]; rfl,?_⟩
    rw [hd,hh]
    change fderiv ℝ V.T 0 = -fderiv ℝ U.T 0
    rw [V.dt.fderiv,U.dt.fderiv,he,dual_parallel F _ _ hc]
  obtain ⟨C,hC⟩ := exists_gt (max 1 (2*b*‖F.P W‖))
  obtain ⟨hC,hW⟩ := max_lt_iff.mp hC
  obtain ⟨S,hs⟩ := h.sources C
  refine ⟨S,?_⟩
  filter_upwards [hs] with τ hs a Q ht hj hq
  obtain ⟨N,hn⟩ := ht.adverse
  obtain ⟨O⟩ := ht.left
  obtain ⟨O'⟩ := ht.right
  obtain ⟨h₁,h₂⟩ := hq.dials ht hc he U V
  have hl : Dial (D.Y.A ∘ Q) := hd.symm ▸ h₁
  have hr : Dial (E.Y.A ∘ Q) := hh.symm ▸ h₂
  have h₃ : ∀ᶠ s in 𝓝[>] (0:ℝ), |D.Y.Z (Q s)| < C*D.Y.A (Q s) := by
    rw [hd]
    filter_upwards [O.estimate U hb hW,h₁.positive] with s hu hp
    rwa [abs_of_pos (show 0 < U.T (Q s) from hp)] at hu
  have hx : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ D.Y.T (Q s) := by rw [hd]; exact hj
  have hdial := h.positive hn.arc hn.zero hn.pointed.zero hC hx hl hr h₃
  apply hs a Q N hn ⟨b,ht.left⟩ ⟨b,ht.right⟩
  refine ⟨hn.pointed.zero,hC,hdial,hl,hr,h₃,?_⟩
  rw [hh]
  filter_upwards [O'.estimate V hb (by simpa using hW),h₂.positive] with s hv hp
  rwa [abs_of_pos (show 0 < V.T (Q s) from hp)] at hv


theorem parallel_supply (hf : F.Z (X.vertex i 0) = 0)
    (hw : F.P (X.vertex i 0) ≠ 0) (hc : 0 < c) (he : X.vertex j 0 = c • X.vertex i 0)
    (hJ : J (F.point 0 1) = 0) (hp : 0 < J (X.vertex i 0)) (hb : 0 ≤ b) :
    ∃ S : X.Supply, ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ (a : ℝ) Q, Opposed F X i j Q b →
      (∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ J (Q s)) →
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ x ∈ S.sets τ, 0 < F.gain a x (Q s) := by
  obtain ⟨W,hW⟩ := apart_exists hw
  obtain ⟨S,hs⟩ := sector_supply hf hW hc he hJ hp hb
  obtain ⟨U,hu⟩ := sector_supply hf (apart_neg hW) hc he hJ hp hb
  refine ⟨S.union U,?_⟩
  filter_upwards [hs,hu] with τ hs hu a Q h ht
  rcases h.choose_side hW hf with hq|hq
  · filter_upwards [hs a Q h ht hq] with s hh
    obtain ⟨x,hx,hr⟩ := hh
    exact ⟨x,Or.inl hx,hr⟩
  filter_upwards [hu a Q h ht hq] with s hh
  obtain ⟨x,hx,hr⟩ := hh
  exact ⟨x,Or.inr hx,hr⟩

theorem parallel_exclusion (hf : F.Z (X.vertex i 0) = 0)
    (hw : F.P (X.vertex i 0) ≠ 0) (hc : 0 < c) (he : X.vertex j 0 = c • X.vertex i 0)
    (hb : 0 ≤ b) : Excludes F X (fun Q => Opposed F X i j Q b) := by
  let J := along F (F.P (X.vertex i 0))
  have hJ : J (F.point 0 1) = 0 := by simp [J,along_eq,dot]
  have hp : 0 < J (X.vertex i 0) := by unfold J; rw [along_self]; positivity
  obtain ⟨S,hs⟩ := parallel_supply hf hw hc he hJ hp hb
  have h₁ : F.flip.Z (X.opposite.vertex i 0) = 0 := by simp [hf]
  have h₂ : F.flip.P (X.opposite.vertex i 0) ≠ 0 := by simpa using hw
  have h₃ : X.opposite.vertex j 0 = c • X.opposite.vertex i 0 := by simp [he]
  have h₄ : (-J) (F.flip.point 0 1) = 0 := by simp [J,along_eq,dot,Frame.flip_point]
  have h₅ : 0 < (-J) (X.opposite.vertex i 0) := by simpa using hp
  obtain ⟨U,hu⟩ := parallel_supply h₁ h₂ hc h₃ h₄ h₅ hb
  refine ⟨S,U,?_⟩
  filter_upwards [hs,hu] with τ hs hu a d Q h
  obtain ⟨N,hn⟩ := h.adverse
  rcases one.dichotomy (one.const 0) (hn.pointed.known J) with hq|hq
  · exact Or.inl (hs a Q h hq)
  right
  simpa only [gain_flip] using (hu d Q h.reverse (hq.mono fun _ hp => neg_nonneg.mpr hp.le))

end MonotoneChart
end STLC3
