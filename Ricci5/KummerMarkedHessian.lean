import Ricci5.KummerMarkedVelocity
import Ricci5.KummerQuadraticPeriodBound

/-! Assembly of the Hessian formula for the graph with three
common period coordinates. The unknown moving representatives
appear only through their defining orthogonality equations and
the first-variation test. -/
noncomputable section
open Matrix Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.PeriodMoments.Harmonic.Diagonal
open Ricci5.PeriodMoments.KummerGraph
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
   (m : Marking Y) (r : Y →ₗ[ℝ] H) (P : Submodule ℝ H) [P.HasOrthogonalProjection]
   {u : ℝ → Coeff} {v : Coeff} {t c : ℝ} {G C : ℝ → End H} {L Q : End H}
   {A : Fin 3 → ℝ → H} {B : ℝ → H}

theorem standard_eq {u w : H} (h : represents P 1 u w) : w=standard P u := by
  simpa only [representative_one] using! unique P
    (show IsUnit (adjusted P (1:End H)) by rw [adjusted_one];exact isUnit_one) h

theorem marked_hessian (i : Fin 3) {du : ℝ → ℝ}
    (hc : c≠0) (hu : 0<delta (u t))
    (x : ∀ j, HasDerivAt (fun s => u s j) (v j) t)
    (e : G t=1) (d : HasDerivAt G (-L) t)
    (f : C t=L) (l : HasDerivAt C (-Q) t)
    (a : ∀ j, ∀ᶠ s in 𝓝 t, represents P (G s) (r (m.plane (u s) j)) (A j s))
    (b : ∀ᶠ s in 𝓝 t, represents P (G s) (r (c • m.orthogonal (u s))) (B s))
    (adj : ∀ y z, ⟪L y,z⟫=⟪y,L z⟫)
    (harm : L (A i t) ∈ Pᗮ)
    (opposite : ⟪L (A i t),L (B t)⟫=0)
    (pos : ∀ j k, ⟪L (A j t),A k t⟫=0)
    (neg : ⟪B t,L (B t)⟫=0)
    (first : ∀ j, HasDerivAt (fun s => m.Q (c • m.total) (m.plane (u s) j))
      ((-1/2:ℝ)*⟪L (A j t),B t⟫) t)
    (test : du =ᶠ[𝓝 t] tested G C (A i) B) :
    deriv du t + (-1/2:ℝ)*⟪Q (A i t),B t⟫=correction c (u t) v i := by
  let h := lift r P
  have ha : (fun j => A j t)=(fun j => h (m.plane (u t) j)) := by
    funext j
    have z := (a j).self_of_nhds
    rw [e] at z
    exact standard_eq P z
  have hb : B t=h (c • m.orthogonal (u t)) := by
    have z := b.self_of_nhds
    rw [e] at z
    exact standard_eq P z
  have hb' : B t=negative (fun j => A j t) (h m.total) (u t) c := by
    rw [hb,ha,plane_negative]
  have y (j) : (-1/2:ℝ)*⟪L (A j t),B t⟫= -8*c*v j := by
    apply (first j).unique
    simp only [m.period]
    exact (x j).const_mul _
  have dh := adjusted_second_derivative P test e d f l (plane_derivative m r x i)
    (test_derivative m r x c) (a i) b adj harm opposite
  rw [dh]
  have dp : standard P (r (v i • m.total)) = v i • h m.total := h.map_smul (v i) _
  have dw : standard P (r ((8*c) • m.base v))=velocity (fun j => A j t) (h m.total) (u t) v c := by
    rw [ha]
    exact plane_velocity m h (u t) v c
  rw [dp,dw]
  exact formula (A:=fun j => A j t) hc hu hb' pos neg adj y i

end Ricci5.PeriodMoments.Harmonic.Diagonal
