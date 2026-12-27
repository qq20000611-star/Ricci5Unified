import Ricci5.KummerRegularReading
import Ricci5.KummerScaleProjection
import Ricci5.KummerScaleShift
import Ricci5.KummerShortTransitions

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A short transition with a constant signed frame on the torus
cover. Only the size of a translation and the reading scale enter. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

def ReadsPair (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν s H : ℝ)
    (c : LocalPatch) (h : ℝ) (j : I) (x z : E) : Prop :=
    ∃ (y : Resolved) (v w : E) (L R : E →L[ℝ] ℝ),
      v ∈ closedBall (p y).center s ∧ w ∈ closedBall (p y).center s ∧
      ‖L‖ ≤ H ∧ h*‖L-R‖ ≤ H*‖x-z‖ ∧ h*‖v-w‖ ≤ H*s*‖x-z‖ ∧
      ∀ u : OneForm,
        rowWeight (-(ν+1)) h c * sourceValues P ν u c j x = L ((p y).read P (ν+2) u v) ∧
        rowWeight (-(ν+1)) h c * sourceValues P ν u c j z = R ((p y).read P (ν+2) u w)

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν δ s h H θ D b : ℝ} {c : LocalPatch} {j : I} {x z : E} {y : Resolved}

theorem regular_test_pair (lo : 0 < ν) (hs : 0 < s) (le : s ≤ δ) (hh : 0 < h)
    (hd : 0 < D) (hot : D*θ ≤ s) (cost : D ≤ H*s) (norm : D^(ν+2) ≤ H)
    (close : ‖x-z‖ < θ*h) (valid : (p y).valid P y δ) (nc : ¬ CapPatch (p y))
    (hb : 0 < b) (bound : b ≤ D*(p y).scale P)
    (repr : ∀ t : Torus, quotientPoint t = blowdown y →
      ∃ (e : ℝ) (d : E), |e| = 1 ∧ h*‖d‖ ≤ b*‖x-z‖ ∧ ∀ u : OneForm,
        rowWeight (-(ν+1)) h c * sourceValues P ν u c j x = b^(ν+2) * (e * onTorus u t j) ∧
        rowWeight (-(ν+1)) h c * sourceValues P ν u c j z =
          b^(ν+2) * (e * onTorus u (t + wrap d) j)) :
    ReadsPair P p ν s H c h j x z := by
  obtain ⟨t,base,read⟩ := regular_reading valid nc
  obtain ⟨e,d,he,move,ident⟩ := repr t base
  obtain ⟨L,nL,proj⟩ := scaled_projection valid.scale_pos hb (by positivity) he bound norm j
  have hp := (Real.rpow_pos_of_pos hd (ν+2)).trans_le norm
  obtain ⟨mem,coord⟩ := shift_bound valid.scale_pos hh hd hot cost close
    (move.trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _)))
  let v := (p y).center
  let w := v + ((p y).scale P)⁻¹ • d
  refine ⟨y,v,w,L,L,mem_closedBall_self hs.le,?_,nL,?_,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    simpa only [w,v,add_sub_cancel_left] using mem
  · rw [sub_self,norm_zero,mul_zero]
    positivity
  · rw [norm_sub_rev]
    simpa only [w,add_sub_cancel_left] using coord
  · intro u
    have at0 := read 0 (by simpa using hs.le.trans le) (ν+2) u
    simp only [smul_zero,add_zero,FlatHodge.wrap_zero] at at0
    dsimp only [v,w]
    rw [at0,read d (mem.trans le),← proj,← proj]
    exact ident u

end Ricci5.Kummer.RealGeometry
