/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.RawTest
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

variable {β A B' u v ρ w' : ℝ}

variable {rev : Bool} {G : ℝ → ℝ} {N : ℕ} {j' : ℕ} {r' : ℝ → State}

variable {z' : ℕ → ℝ → State} {w : State} {H : ℕ → ℝ}

variable {west : Bool} {s' t' : ℝ}

variable {p₀ q₀ : ℝ → ℝ → State} {τ ξ r₀ s₀ : ℝ → ℝ} {d' : ℕ}

variable {D M : ℕ} {σ ω R G' : ℝ → ℝ}


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Pack E}
    {p₁ q₁ z₁ : State} {w₁ w₂ : ℝ}


variable {A' : Study} {U V' : Move} {d₁ : ℕ}

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {B' : Pack H}
    {Z : Axis} {μ δ' : ℝ} {z₀ : ℕ → State}

open Study
variable {Z₀ : ℝ → ℝ} {u₀ v₀ : ℝ → ℝ}

variable {e₀ : ℕ}

def HasTest (A : Study) (X : System m) (a : ℝ) (U V : Move) (B : Pack E)
    (μ : ℝ) (N : ℕ) (f g : ℝ → ℝ) (rev : Bool) (D : ℕ) :=
  ∃ p τ G, RawTest A X a U V B μ N f g rev D p τ G

lemma comparison_slope (F : Frame) (μ : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ c*‖F.P‖ ≤ α ∧ c*‖F.P‖*μ ≤ 1/2 := by
  have ht := (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0)
    from tendsto_id'.mpr nhdsWithin_le_nhds).mul_const ‖F.P‖
  rw [zero_mul] at ht
  have hv := ht.mul_const μ
  rw [zero_mul] at hv
  exact (eventually_mem_nhdsWithin.and ((ht.eventually_le_const hα).and
    (hv.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)))).exists

theorem no_raw_test [FiniteDimensional ℝ E] (H : ContactSequence A')
    (ha : A'.Valid X) (hc : A'.Divided) (ho : A'.frame.Oriented X)
    (hX : X.drift 0 = 0) (hfail : ¬X.PowerBall) (hd : A'.dir = direction a)
    (hn : Distinct X (T A'.frame a))
    (hu : U.Valid X A'.frame.Z) (hv : V'.Valid X.opposite (-A'.frame.Z))
    (hb : B.Uses U) (hμ : 0 ≤ μ) (N D : ℕ) :
    ∀ᶠ i in atTop, HasTest A' X a U V' B μ N (H.U i) (H.D i) false D →
      ¬HasTest A' X a U V' B μ N (H.U i) (H.D i) true D := by
  obtain ⟨K,hK,hK',hK'',B',hB,hp⟩ := Pack.power hb N
  have h₁ := hu.many N
  have h₂ := hv.many N
  obtain ⟨α,hα,hn⟩ := no_tracks H ha hc ho hX hfail hd hn h₁ hB
  obtain ⟨c,hc',hs,hz⟩ := comparison_slope A'.frame μ hα
  obtain ⟨d,_,h₃⟩ := H.corridor ha hc ho hX hfail h₁ h₂ hc'
  obtain ⟨k,_,h₄⟩ := H.two_gap ha hc ho hX hfail h₁ h₂ hc'
  obtain ⟨n,hn,hn'⟩ := ((hn D (remoteOrder d k)).and (eventually_gt_atTop 0)).exists
  have hl := precise D d k n
  filter_upwards [h₃,h₄,hn,gap_at H ha hc (tripOrder D d k n+2),H.gap_small ha hc (n+2)]
    with i h₃ h₄ hn hg he
  rintro ⟨_,_,_,h₅⟩ ⟨_,_,_,h₆⟩
  obtain ⟨t,⟨δ,h₃⟩,h₄,hn,⟨δ',hd',hp⟩,hu,hv⟩ := (h₃.and (h₄.and (hn.and
    (hp.and (h₅.path.slices.and h₆.path.slices))))).exists
  obtain ⟨b,h₃,h₄⟩ := (h₃.and h₄).exists
  exact hn _ (thin_of_corridor h₃ hs) (agreement h₃ hn' (H.ratio_U i) he)
    (h₅.track hd h₃ h₄ hμ hz hl hu hg hd' hp)
    (h₆.track hd h₃ h₄ hμ hz hl hv hg hd' hp)

end Cut
end System
end STLC3
