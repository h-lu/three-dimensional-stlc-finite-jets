/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.ReplaceSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3

namespace Hierarchy.Family
open Times Positions Transport Scale FastSector Tame.Preparation Tame.OnStrip
variable {B D n m a N : ℕ} {K : ℝ} {X : System m} {F : Frame}
    {i : Fin n → Label m} {f : Family B D F i X univ K}
    {I : List (Label m)} {j : Fin n} {g : Fin B} {l r : ℕ}
    {b : ℝ≥0} {α μ : ℝ} {R : System.Move} {k : ℕ}
    {H : Fan F X} {κ : Type} {u v : ℝ → ℝ} {s t : ℝ}


open Taylor MonotoneChart
variable {V : View H} {C : Lens V} {ρ : ℝ} {d : Label m} {j' : Fin n}

variable {x y z : Fin n} {L : ℕ} {u₀ u₁ u₂ u₃ : Trial → State}

variable {M T : Value tiny} {θ : ℝ → ℝ} {d₀ : ℝ → State} {q : ℝ → Times n}

def levy (f : Family B D F i X univ K) (q : ℝ → Times n) :=
  along tiny (fun s => charge (f.toll s) (q s))

lemma Scene.exit_compare (A : f.Scene b α μ R k) (h : (f.spot C z 0).Basic)
    (hm : M ≪ₐ 1) (hz : (f.spot C z 0).z ≲ₐ M) (hθ : along tiny θ ≲ₐ M)
    (hq : Tendsto q tiny (𝓝 0)) (hp : ∀ᶠ s in tiny, 0 ≤ q s)
    (he : ∀ᶠ s in tiny, endpoint i X (f.start s) (q s) =
      f.exitMap C z (s,landing (f.spot C z 0) θ s)) :
    Slack ((f.spot C z 0).z+f.levy f.dur) (along tiny θ+f.levy q) M := by
  let S := f.spot C z 0
  let δ := fun s => θ s-(S.q s).2.2
  obtain ⟨d,hd,hh⟩ := vertical_exit h (hθ.faint hm)
  let e := fun s => F.Z (δ s • d s) + b*‖F.P (δ s • d s)‖
  have hr : along tiny e - (along tiny θ - S.z) ≪ₐ M :=
    penalty_error (θ := δ) b hd (hθ.sub hz)
  have hu : 0 ≤ along tiny e + (f.levy q - f.levy f.dur) := by
    rw [levy,levy,← along_sub,← along_add,along_nn]
    filter_upwards [A.compare_small hq hp,he,hh] with s hv hq' hh'
    simp only [excess,hq',hh'] at hv
    unfold e δ S
    linarith only [hv]
  exact ⟨_,hr,by change S.z + _ ≤ _; linarith only [hu]⟩

lemma splice_small (f : Family B D F i X univ K) (y z : Fin n) (hq : Tendsto q tiny (𝓝 0)) :
    Tendsto (fun s => f.splice y z s (q s)) tiny (𝓝 0) := by
  have hp : Tendsto (Visit.after f y).pre tiny (𝓝 0) :=
    (Visit.after f y).pre_limit.fst_nhds.comp tiny_limit
  have ht : Tendsto (fun s => Times.last z.val (f.dur s)) tiny (𝓝 0) :=
    (last_limit f.dur_analytic f.dur_zero z.val).snd_nhds.comp tiny_limit
  simpa only [zero_add] using! (hp.add hq).add ht

lemma splice_nn (f : Family B D F i X univ K) (y z : Fin n) (hp : ∀ᶠ s in tiny, 0 ≤ q s) :
    ∀ᶠ s in tiny, 0 ≤ f.splice y z s (q s) := by
  filter_upwards [f.dur_nonneg.filter_mono tiny_le,hp] with s hs hh k
  rw [splice,Pi.add_apply,Pi.add_apply,Visit.after_pre,Times.last]
  exact add_nonneg (add_nonneg (ite_nonneg (hs k) le_rfl) (hh k)) (ite_nonneg (hs k) le_rfl)

end Hierarchy.Family

end STLC3
