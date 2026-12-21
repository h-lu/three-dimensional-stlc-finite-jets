/-
Copyright (c) 2026 STLC3 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import STLC3.TransportSite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology NNReal
namespace STLC3


namespace Transport
open Scale
variable {Ω : Type} {U : Ultrafilter Ω}

namespace Site
variable {A : Site U} {V W K : Ω → Jet} {H L : Ω → Hess} {j : Ω → State}
    {w r : Ω → ℝ} {x y z₀ M N D : Value U} {k : ℕ}


def Well (A : Site U) := ∀ᶠ i in U, (A.B i).Valid

namespace Well
variable (h : A.Well)
include h

lemma FK (V K : Ω → Jet) : A.pair V K =
    A.a V*A.F K + A.b V*A.change K + A.c V*A.eD K - A.ell V K :=
  along_eq.mpr (h.mono fun i hi => hi.FK (V i) (K i))

lemma ellE (V : Ω → Jet) :
    A.ellE V = A.F V + A.b V*A.dE + A.c V*A.Ee :=
  along_eq.mpr (h.mono fun i hi => hi.ellE (V i))

lemma ellJ (V : Ω → Jet) :
    A.ellJ V = A.change V - A.a V*A.dE - A.c V*A.dpZ :=
  along_eq.mpr (h.mono fun i hi => hi.ellJ (V i))

lemma ell_eval (V K : Ω → Jet) :
    A.ell V K = A.a K*A.ellE V + A.b K*A.ellJ V + A.c K*A.ellZ V :=
  along_eq.mpr (h.mono fun i hi => hi.eval ((A.B i).ell (V i)) (K i))

lemma ell_tangent (V K : Ω → Jet) :
    A.ell V K = A.a K*A.G V + A.b K*A.ellJ V + A.γ K*A.ellZ V :=
  along_eq.mpr (h.mono fun i hi => hi.ell_tangent (V i) (K i))

lemma ellZ (V : Ω → Jet) :
    A.ellZ V = A.eD V - A.a V*A.Ee + A.b V*A.dpZ :=
  along_eq.mpr (h.mono fun i _ => (A.B i).ell_apply (V i) (A.B i).e)

lemma formula (V : Ω → Jet) :
    A.G V = A.F V + A.b V*A.dE + A.c V*A.Ee - A.θ*A.ellZ V :=
  along_eq.mpr (h.mono fun i hi => hi.formula (V i))

lemma switch (V W : Ω → Jet) :
    A.pair V W = A.a V*A.G W - A.a W*A.G V +
      A.b V*A.change W - A.b W*A.change V + A.γ V*A.eD W - A.γ W*A.eD V +
      (A.b W*A.γ V - A.b V*A.γ W)*A.dpZ :=
  along_eq.mpr (h.mono fun i hi => hi.switch (V i) (W i))

lemma normalized (hz : A.dpZ = 0) (V W : Ω → Jet) :
    A.pair V W = A.a V*A.F W - A.a W*A.F V +
      A.b V*A.change W - A.b W*A.change V +
      (A.a V*A.b W-A.a W*A.b V)*A.dE + A.c V*A.eD W - A.c W*A.eD V +
      (A.a V*A.c W-A.a W*A.c V)*A.Ee :=
  along_eq.mpr ((h.and (along_eq.mp hz)).mono fun i hi => hi.1.normalized hi.2 (V i) (W i))

lemma actual (V : Ω → Jet) (w : Ω → ℝ) :
    A.dotA V V w = A.a V*A.πK V + A.c V*A.πD V - along U w*A.b V*A.a V :=
  along_eq.mpr (h.mono fun i hi => hi.actual (V i) (w i))

lemma actualB (V : Ω → Jet) :
    A.dotB V = A.a V*A.ψK V + A.c V*A.ψD V := by
  apply along_eq.mpr
  filter_upwards [h] with i hi
  simpa only [zero_mul,sub_zero] using hi.actualB (V i) 0

lemma variation (V W : Ω → Jet) (r w : Ω → ℝ) (j : Ω → State) :
    (1+along U r*A.b V)*A.dotA V W w =
      A.a V*A.πK W + A.b V*A.alongA V W r j - A.b W*A.alongA V V r j +
      A.c V*A.πD W + (A.a V*A.c W-A.a W*A.c V)*A.πE -
      along U w*A.b W*A.a V + along U r*A.b W*A.dotA V V w :=
  along_eq.mpr (h.mono fun i hi => hi.variation (V i) (W i) (r i) (w i) (j i))

lemma nab (V : Ω → Jet) :
    A.nab V = (-A.πK V+A.θ*A.πD V)*A.G V +
      (-A.ψK V+A.θ*A.ψD V)*(A.ellJ V-A.pJ/A.z*A.ellZ V) :=
  along_eq.mpr (h.mono fun i hi => hi.nabU_eval (V i))

lemma derivative (V : Ω → Jet) (H L : Ω → Hess) :
    A.dotG V H L - A.a V*A.F (A.next V H L) =
      A.nab V - A.a V*A.θ*A.eD (A.next V H L) + A.c V*A.curvature L +
      A.dotB V*(A.dE-A.θ*A.dpZ) - A.c V*A.EDe V +
      ((A.a V*A.F V + A.c V*A.eD V - A.dotB V*A.pJ)/A.z)*A.Ee :=
  along_eq.mpr (h.mono fun i hi => hi.derivative (V i) (H i) (L i))

end Well
end Site
end Transport
end STLC3
