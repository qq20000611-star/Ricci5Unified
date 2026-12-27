import Mathlib.Analysis.Calculus.Deriv.Add
import Ricci5.KummerOrthogonalRepresentative

/-! At the reference inner product the derivative of the
representative splits into the unperturbed representative of
the varied class and an exact correction. No derivative of
the unknown representatives is assumed. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : Submodule ℝ H) [P.HasOrthogonalProjection]

variable {G : ℝ → End H} {D : End H} {u : ℝ → H} {v : H} {t : ℝ}

theorem adjusted_derivative (d : HasDerivAt G D t) :
    HasDerivAt (fun s => adjusted P (G s)) (P.starProjection * D) t :=
  ((d.sub_const 1).const_mul P.starProjection).const_add 1

theorem inverse_derivative (e : G t=1) (d : HasDerivAt G D t) :
    HasDerivAt (fun s => Ring.inverse (adjusted P (G s))) (-(P.starProjection * D)) t := by
  have m : (↑(1 : (End H)ˣ) : End H)=adjusted P (G t) := by rw [e,adjusted_one,Units.val_one]
  have a := (hasFDerivAt_ringInverse (𝕜:=ℝ) (1 : (End H)ˣ)).comp_hasDerivAt_of_eq t
    (adjusted_derivative P d) m
  simpa only [inv_one,Units.val_one,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,one_mul,mul_one,Function.comp_def] using a

theorem derivative (e : G t=1) (d : HasDerivAt G D t) (h : HasDerivAt u v t) :
    HasDerivAt (fun s => representative P (G s) (u s))
      (standard P v - P.starProjection (D (standard P (u t)))) t := by
  have f : HasDerivAt (fun s => standard P (u s)) (standard P v) t :=
    h.sub (P.starProjection.hasFDerivAt.comp_hasDerivAt t h)
  have a := (inverse_derivative P e d).clm_apply f
  rw [e,adjusted_one,Ring.inverse_one,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,neg_add_eq_sub] at a
  exact a

theorem representative_derivative {w : ℝ → H} (e : G t=1) (d : HasDerivAt G D t)
    (h : HasDerivAt u v t) (a : ∀ᶠ s in 𝓝 t, represents P (G s) (u s) (w s)) :
    HasDerivAt w (standard P v - P.starProjection (D (w t))) t := by
  have eq : w =ᶠ[𝓝 t] fun s => representative P (G s) (u s) := by
    filter_upwards [a,local_units P e d.continuousAt] with s r k
    exact unique P k r
  have z : w t=standard P (u t) := by
    have y : w t=representative P (G t) (u t) := eq.self_of_nhds
    rwa [e,representative_one] at y
  rw [z]
  exact (derivative P e d h).congr_of_eventuallyEq eq

theorem tracefree_derivative {w : ℝ → H} {L : End H}
    (e : G t=1) (d : HasDerivAt G (-L) t) (h : HasDerivAt u v t)
    (a : ∀ᶠ s in 𝓝 t, represents P (G s) (u s) (w s)) :
    HasDerivAt w (standard P v + P.starProjection (L (w t))) t := by
  simpa only [ContinuousLinearMap.neg_apply,map_neg,sub_neg_eq_add] using
    representative_derivative P e d h a

end Ricci5.PeriodMoments.Harmonic
