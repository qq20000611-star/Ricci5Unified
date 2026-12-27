import Ricci5.KummerGlobalBackground
import Ricci5.KummerCapPotential

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local Kähler potentials for the global tangent metric, including at the
exceptional divisor. The cap potentials differ by the logarithm of the absolute
square of the holomorphic transition function. -/
noncomputable section
open Set Function
open scoped Manifold
namespace Ricci5.Kummer
open CapMetric CanonicalForm Radial

instance resolvedRealManifold : IsManifold 𝓘(ℝ, ComplexPlane) ⊤ Resolved := by
  apply isManifold_of_contDiffOn
  intro e f he hf x hx
  have h : x∈(e.symm.trans f).source := hx.1
  exact ((atlas_change_analytic he hf h.1 h.2).restrict_scalars ℝ).contDiffWithinAt

theorem capPotential_transition (a S : ℝ) {p : C2} (hp : p.1≠0) :
    capPotential a S (affineChange p)=capPotential a S p-a^2*Real.log (Complex.normSq p.1) := by
  have hf : fibreSquare (affineChange p)=fibreSquare p := by
    exact (radiusSq_square _).symm.trans ((congrArg (fun x : ℝ => x^2) (radiusSq_change hp)).trans (radiusSq_square _))
  unfold capPotential
  rw [hf]
  simp only [affineChange,weight_inv hp,
    Real.log_div (weight_pos p.1).ne' (Complex.normSq_pos.mpr hp).ne']
  ring

namespace BackgroundScale

def potential (P : BackgroundScale) : ChartIndex → C2 → ℝ
  | .window _ => flatNorm
  | .cap _ _ => capPotential P.a P.S

theorem potential_smooth (P : BackgroundScale) (i : ChartIndex) :
    ContDiff ℝ (⊤ : ℕ∞) (P.potential i) := by
  cases i
  · exact (normSq_smooth.comp contDiff_fst).add (normSq_smooth.comp contDiff_snd)
  · exact capPotential_smooth P.ha P.hS

theorem potential_realizes_energy (P : BackgroundScale) (i : ChartIndex) (p v : C2) :
    lineLevi (P.potential i) p v=i.background P.a P.S p v := by
  cases i
  · exact flatPotential_levi p v
  · exact capPotential_levi P.ha P.hS p v

/-- Kählerness in its local potential formulation on the actual metric: on the
open cover, each squared tangent length is the diagonal complex Hessian of a
smooth real function. The Hermitian pairing is determined by polarization. -/
theorem metric_has_local_potentials (P : BackgroundScale) (i : ChartIndex) :
    ∃ Φ : C2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ ∀ (p : i.domain), i.param p∈i.active P.S →
      ∀ v : C2, P.metric (i.param p) ((i.atParam p).components.symm v) ((i.atParam p).components.symm v)=
        (lineLevi Φ p v : ℂ) := by
  refine ⟨_,P.potential_smooth i,fun p h v => ?_⟩
  rw [P.metric_chart_coordinates i p h,HermitianCoframe.diagonal,chartFrame_square,P.potential_realizes_energy]

end BackgroundScale
end Ricci5.Kummer
