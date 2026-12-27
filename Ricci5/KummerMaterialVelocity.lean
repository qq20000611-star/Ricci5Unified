import Ricci5.KummerCapMaterialMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Eulerian and material time derivatives on the actual cap. Even at a
point of the moving lateral face the spatial differential of placement
is an isomorphism. The extra transport vector is determined uniquely. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace Ricci5.Kummer.MovingDisk
open RealGeometry DifferentialGeometry

variable (b : Tip) {A : Circle → Cut} (hA : SmoothCut A) {B : ℝ × Circle → Cut} (hB : SmoothTimeCut B)

def placementDerivative (t : ℝ) (x : AxialTruncation b A hA) :
    TangentSpace (𝓡∂ 5) x ≃ₗ[ℝ] TangentSpace axialModel (placementAt b hA hB t x) := by
  let L := mfderiv (𝓡∂ 5) axialModel (placementAt b hA hB t) x
  apply L.toLinearMap.linearEquivOfInjective (placementAt_injective_mfderiv b hA hB t x)
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))=Module.finrank ℝ (R4 × EuclideanSpace ℝ (Fin 1))
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]

def placementVelocity (t : ℝ) (x : AxialTruncation b A hA) : TangentSpace (𝓡∂ 5) x :=
  (placementDerivative b hA hB t x).symm (mfderiv 𝓘(ℝ,ℝ) axialModel
    (fun s : ℝ => placementAt b hA hB s x) t 1)

theorem placementVelocity_pushed (t : ℝ) (x : AxialTruncation b A hA) :
    mfderiv (𝓡∂ 5) axialModel (placementAt b hA hB t) x (placementVelocity b hA hB t x)=
    mfderiv 𝓘(ℝ,ℝ) axialModel (fun s : ℝ => placementAt b hA hB s x) t 1 :=
  (placementDerivative b hA hB t x).apply_symm_apply _

theorem pullback_scalar_time_chain (u : ℝ × AxialPatch b → ℝ)
    (hu : ContMDiff ((𝓘(ℝ,ℝ)).prod axialModel) 𝓘(ℝ,ℝ) ∞ u)
    (t : ℝ) (x : AxialTruncation b A hA) :
    deriv (fun s : ℝ => u (s,placementAt b hA hB s x)) t =
      deriv (fun s : ℝ => u (s,placementAt b hA hB t x)) t +
      (show ℝ from mfderiv (𝓡∂ 5) 𝓘(ℝ,ℝ) (fun y => u (t,placementAt b hA hB t y)) x (placementVelocity b hA hB t x)) := by
  let W (s : ℝ) := placementAt b hA hB s x
  let S := placementAt b hA hB t
  let z := S x
  have dW : MDifferentiableAt 𝓘(ℝ,ℝ) axialModel W t :=
    ((materialPlacement_smooth b hA hB).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have dS := (placementAt_smooth b hA hB t).mdifferentiableAt (by simp) (x:=x)
  have du := hu.mdifferentiableAt (by simp) (x:=(t,z))
  have time := mfderiv_comp t du (mdifferentiableAt_id.prodMk dW)
  have frozen := mfderiv_comp t du (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c:=z)))
  have space := mfderiv_comp x du ((mdifferentiableAt_const (c:=t)).prodMk dS)
  have scalar (k : ℝ → ℝ) : (show ℝ from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) k t 1)=deriv k t := by
    rw [mfderiv_eq_fderiv]; rfl
  let D := mfderiv ((𝓘(ℝ,ℝ)).prod axialModel) 𝓘(ℝ,ℝ) u (t,z)
  let v := mfderiv 𝓘(ℝ,ℝ) axialModel W t 1
  let speed := placementVelocity b hA hB t x
  have m : deriv (fun s => u (s,W s)) t = (show ℝ from D (1,v)) := by
    rw [mfderiv_prodMk mdifferentiableAt_id dW,mfderiv_id] at time
    exact (scalar _).symm.trans (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) time)
  have c : deriv (fun s => u (s,z)) t = (show ℝ from D (1,0)) := by
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const] at frozen
    exact (scalar _).symm.trans (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) frozen)
  have s : (show ℝ from mfderiv (𝓡∂ 5) 𝓘(ℝ,ℝ) (fun y => u (t,S y)) x speed) =
      (show ℝ from D (0,v)) := by
    rw [mfderiv_prodMk mdifferentiableAt_const dS,mfderiv_const] at space
    have eq := congrArg (fun L : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ => L speed) space
    change _=(show ℝ from D (0,mfderiv (𝓡∂ 5) axialModel S x speed)) at eq
    exact eq.trans (congrArg (fun w => (show ℝ from D (0,w))) (placementVelocity_pushed b hA hB t x))
  change deriv (fun s => u (s,W s)) t = deriv (fun s => u (s,z)) t +
    (show ℝ from mfderiv (𝓡∂ 5) 𝓘(ℝ,ℝ) (fun y => u (t,S y)) x speed)
  rw [m,c,s]
  have sumPair : ((1:ℝ),0)+(0,v)=((1:ℝ),v) := by apply Prod.ext <;> simp
  exact (congrArg (fun w => D w) sumPair.symm).trans (D.map_add ((1:ℝ),0) (0,v))

end Ricci5.Kummer.MovingDisk
