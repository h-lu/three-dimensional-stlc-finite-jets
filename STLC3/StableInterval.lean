/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.CommonRectangle
public import STLC3.JointExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Tame.Preparation
open RayHeight
variable {f g A : ℝ × ℝ → ℝ} {T : ℝ} {d : ℕ} {k : ℤ}

/-- The first argument of the original function is time. In the
local representation the radius is fixed and time varies near T. -/
def atTime (f : ℝ × ℝ → ℝ) (T : ℝ) (z : ℝ × ℝ) := f (T+z.2,z.1)

def Stable {α V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : Ultrafilter α) (f : α × V → ℝ) :=
  Relative (fixed u V) Prod.snd (fun z => f (z.1,0)) f

lemma joint_factor (hd : 0 < d) (h : Radius.Joint f d k A T) :
    ∃ g, Pack tiny g ∧ Tendsto g (box tiny ℝ) (𝓝 (A (T,0))) ∧
      ∀ᶠ z in box tiny ℝ, atTime f T z = root d z.1 ^ k * g z := by
  have hr := (root_near hd).mono_left tiny_le
  have hr₀ := hr.mono_right nhdsWithin_le_nhds
  let w := fun z : ℝ × ℝ => (T+z.2,root d z.1)
  have ht : Tendsto w (box tiny ℝ) (𝓝 (T,0)) := by
    have hw : Tendsto (@Prod.snd ℝ ℝ) (box tiny ℝ) (𝓝 0) := tendsto_snd
    exact (show Tendsto (fun z : ℝ × ℝ => T+z.2) (box tiny ℝ) (𝓝 T) by
      simpa using hw.const_add T).prodMk_nhds (hr₀.comp tendsto_fst)
  have hw : Pack tiny w :=
    ((pack_const tiny ℝ T).add (pack_var tiny ℝ)).prod (pack_param ℝ hr₀)
  refine ⟨_,hw.bind ht h.1,h.1.continuousAt.tendsto.comp ht,?_⟩
  filter_upwards [ht.eventually h.2,tendsto_fst.eventually tiny_pos] with z hz hp
  have he := hz (root_pos d hp)
  simp only [w,root_pow hd hp.le] at he
  exact he

lemma joint_stable (hd : 0 < d) (h : Radius.Joint f d k A T) (hn : A (T,0) ≠ 0) :
    Stable tiny (atTime f T) := by
  obtain ⟨g,hg,ht,he⟩ := joint_factor hd h
  let w := fun z : ℝ × ℝ => g (z.1,0)
  have h₀ := ht.comp (box_zero tiny ℝ)
  have hw : Pack tiny w := pack_param ℝ h₀
  have hl : Tendsto w (box tiny ℝ) (𝓝 (A (T,0))) := h₀.comp tendsto_fst
  refine ⟨_,hg.mul (hw.inv hl hn),?_,?_⟩
  · simpa [mul_inv_cancel₀ hn] using ht.mul (hl.inv₀ hn)
  filter_upwards [he,tendsto_fst.eventually ((box_zero tiny ℝ).eventually he),
    hl.eventually_ne hn] with z hz h₀ hw
  change atTime f T (z.1,0) = root d z.1 ^ k * w z at h₀
  rw [hz,h₀]
  field_simp

theorem stable_interval (h : Func f) : ∀ᶠ T in tiny, Stable tiny (atTime f T) := by
  obtain ⟨d,hd,k,A,ha,hA⟩ := Radius.joint Radius.regular h
  apply Eventually.filter_mono tiny_le
  rcases ha with rfl|ha
  · filter_upwards [hA] with T hT
    have hh : ∀ᶠ z in box tiny ℝ, atTime f T z = 0 := by
      have h := (root_near hd).mono_left tiny_le
      have hw : Tendsto (@Prod.snd ℝ ℝ) (box tiny ℝ) (𝓝 0) := tendsto_snd
      have ht := (hw.const_add T).prodMk_nhds
        ((h.mono_right nhdsWithin_le_nhds).comp tendsto_fst)
      rw [add_zero] at ht
      filter_upwards [ht.eventually hT.2,tendsto_fst.eventually tiny_pos] with z hz hp
      simpa [atTime,root_pow hd hp.le] using hz (root_pos d hp)
    refine ⟨_,pack_const tiny ℝ 1,tendsto_const_nhds,?_⟩
    filter_upwards [hh,tendsto_fst.eventually ((box_zero tiny ℝ).eventually hh)] with z h₁ h₂
    rw [h₁,h₂,zero_mul]
  exact (ha.and hA).mono fun _ hh => joint_stable hd hh.2 hh.1

end Tame.Preparation
end STLC3
