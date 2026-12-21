/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.SlowSlope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace MonotoneChart
open Tame Tame.Radius RayHeight Singular Division
namespace Channel
variable {m : ℕ} {F : Frame} {X : System m} {i : Label m} (D : Channel F X i)
  {v : Input m} (hv : InCube v) {u : Input m} {t s r x z a b c e C L M : ℝ}
  {k n : ℕ} {p : Pair} {w : Space} {Q P : ℝ → State} {A B H T U Z : ℝ → ℝ}

variable {D hv} {δ : ℝ} {S : Space → ℝ}
open Position

def floorX (k : ℕ) (δ t : ℝ) := root k |t/δ|

lemma floor_func (hk : 0 < k) (δ : ℝ) : Func (floorX k δ) :=
  (root_func hk).comp (Func.id.div (Func.const δ))

lemma floor_limit (hk : 0 < k) (hδ : 0 < δ) :
    Tendsto (floorX k δ) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun t : ℝ => |t/δ|) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).div_const δ).abs
    filter_upwards [self_mem_nhdsWithin] with t hh
    exact abs_pos.mpr (div_pos hh hδ).ne'
  exact (root_near hk).comp ht

lemma floor_mem (hk : 0 < k) (ht : 0 < t) (hδ : 0 < δ) :
    0 < floorX k δ t ∧ floorX k δ t ^ k = t/δ := by
  unfold floorX
  rw [abs_of_pos (div_pos ht hδ)]
  exact ⟨root_pos k (div_pos ht hδ),root_pow hk (div_pos ht hδ).le⟩

lemma floor_le (hk : 0 < k) (ht : 0 < t) (hδ : 0 < δ) (hx : floorX k δ t ≤ x) :
    0 < x ∧ t/x^k ≤ δ := by
  obtain ⟨hp,he⟩ := floor_mem hk ht hδ
  have h := pow_le_pow_left₀ hp.le hx k
  rw [he,div_le_iff₀ hδ,mul_comm] at h
  have hx' := hp.trans_le hx
  exact ⟨hx',(div_le_iff₀ (by positivity)).mpr h⟩

lemma Outer.region (ha : Outer k C A H) (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), A t ∈ Icc (floorX k δ t) δ := by
  filter_upwards [ha.close.eventually (Ioo_mem_nhdsGT hδ),ha.small.eventually_lt_const hδ,
    self_mem_nhdsWithin] with t ht hs hp
  rw [div_lt_iff₀ (pow_pos ht.1 _),mul_comm] at hs
  obtain ⟨_,he⟩ := floor_mem hk hp hδ
  exact ⟨(lt_of_pow_lt_pow_left₀ k ht.1.le (he.trans_lt ((div_lt_iff₀ hδ).mpr hs))).le,ht.2.le⟩

def table (S : Space → ℝ) (k : ℕ) : Kernel :=
  fun p => lifted S (p.2,p.1.1/p.2^k,p.1.2)

lemma table_func (hS : Func S) (k : ℕ) : Func (table S k) := by
  have h₁ : Func (fun p : (ℝ × ℝ) × ℝ => p.1.1) := Func.fst.comp Func.fst
  have h₂ : Func (fun p : (ℝ × ℝ) × ℝ => p.1.2) := Func.snd.comp Func.fst
  have hs := h₁.div (Func.snd.pow k)
  exact hS.comp (Func.snd.prod (hs.prod (hs.mul h₂)))

lemma pack_scale (k : ℕ) (hx : 0 < x) (t z : ℝ) :
    Twin.Scale.pack k (scale_in (x,t/x^k,z)) = (x,t,t*z) := by
  simp only [Twin.Scale.pack,scale_in,Prod.smul_mk,smul_eq_mul]
  rw [mul_div_cancel₀ _ (pow_pos hx k).ne',← mul_assoc,mul_div_cancel₀ _ (pow_pos hx k).ne']

end Channel
end MonotoneChart
end STLC3
