import Ricci5.KummerB4Ricci
import Ricci5.KummerB4Derivatives

/-! # Classical variation of the inverse and of the Levi-Civita connection -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {g : ℝ → Form V} {b : ℝ → Sharp V} {t : ℝ} {D : Form V}

def DualAt (A : Form V) (d : Sharp V) := (∀ x, d (A x) = x) ∧ (∀ l, A (d l) = l)

omit [FiniteDimensional ℝ V] in
theorem DualAt.inverse {A : Form V} {d : Sharp V} (a : DualAt A d) :
    A.inverse = d := ContinuousLinearMap.inverse_equiv
      (ContinuousLinearEquiv.equivOfInverse A d a.1 a.2)

theorem DualAt.smooth {A : Form V} {d : Sharp V} (a : DualAt A d) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n ContinuousLinearMap.inverse A := by
  have := FiniteDimensional.complete ℝ V
  exact contDiffAt_map_inverse (ContinuousLinearEquiv.equivOfInverse A d a.1 a.2)

theorem dual_deriv (e : ∀ᶠ r in 𝓝 t, DualAt (g r) (b r)) (h : HasDerivAt g D t) :
    HasDerivAt b (derivInv (b t) D) t := by
  have a := e.self_of_nhds
  have j := ((a.smooth 1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h
  have u := j.congr_of_eventuallyEq (show b =ᶠ[𝓝 t] ContinuousLinearMap.inverse ∘ g from
    e.mono fun _ k => k.inverse.symm)
  convert u using 1
  ext l
  have eq := (h.clm_apply (evald u l)).unique
    ((hasDerivAt_const t l).congr_of_eventuallyEq (e.mono fun _ k => k.2 l))
  have z := congrArg (b t) eq
  rw [map_add,a.1,map_zero] at z
  rw [derivInv_apply]
  exact (neg_eq_of_add_eq_zero_right z)

variable {A : ℝ → Tri V ℝ} {p : Jet V}
theorem christ_deriv {x : V}
    (db : HasDerivAt b (derivInv (b t) (p.d x)) t)
    (da : HasDerivAt A (p.dd x) t) (base : A t = p.d) (y : V) :
    HasDerivAt (fun r => christ (b r) (A r) y) (dc (b t) p x y) t := by
  have k := (koszulL (V:=V)).hasFDerivAt.comp_hasDerivAt t da
  have d := db.clm_comp (evald k y)
  change HasDerivAt (fun r => (b r).comp (koszulL (A r) y)) _ t
  convert d using 1 <;> try rfl
  ext z
  simp only [dc_apply,Function.comp_apply,base,add_apply,ContinuousLinearMap.comp_apply,
    derivInv_apply,map_sub,christ_apply]
  rw [sub_eq_neg_add]
  rfl

end Ricci5.Kummer.Residual
