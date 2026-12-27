import Ricci5.KummerBackgroundMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Real evaluations against all one-forms identify the energy of a
tangent vector. At distinct points the evaluations force both vectors
to vanish, since arbitrary one-forms may be supported at a point. -/
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration.Physical.CutMetric

theorem energy_separated {z y : Resolved} {v : SurfaceTangent z} {w : SurfaceTangent y}
    (P : BackgroundScale) (e : ∀ f : OneForm, (f z v).re = (f y w).re) :
    P.energy z v = P.energy y w := by
  classical
  have ev (f : OneForm) : f z v = f y w := by
    refine Complex.ext (e f) ?_
    have hi := e (fun t => Complex.I • f t)
    change (Complex.I * f z v).re = (Complex.I * f y w).re at hi
    simpa using hi
  have rows (a : Resolved → ℂ) :
      a z • (P.frame z).components v = a y • (P.frame y).components w := by
    apply Prod.ext
    · exact ev (fun t => a t • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
        (P.frame t).components.toContinuousLinearMap)
    · exact ev (fun t => a t • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
        (P.frame t).components.toContinuousLinearMap)
  by_cases same : y = z
  · subst y
    have vw : v = w := (P.frame z).components.injective (by simpa using rows (fun _ => 1))
    rw [vw]
  have vz : v = 0 := by
    apply (P.frame z).components.injective
    simpa [same] using rows (fun t => if t = z then 1 else 0)
  have wy : w = 0 := by
    apply (P.frame y).components.injective
    simpa [same] using (rows (fun t => if t = z then 0 else 1)).symm
  rw [vz, wy, energy_zero, energy_zero]

end Ricci5.Kummer.RealGeometry
