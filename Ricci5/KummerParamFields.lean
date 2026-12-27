import Ricci5.KummerLocalCoordinateField
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coordinate fields for a reparametrized Kummer chart. The new parameter need
only have invertible derivative at the chosen point. The inverse function theorem
provides one local inverse on which all four fields are defined together. -/

noncomputable section
open Bundle Manifold Set Filter Topology VectorField
open scoped Manifold ContDiff
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm

local notation "D" => Fin 4 → ℝ
local notation "J" => 𝓘(ℝ, D)

private def constantAxis (j : Fin 4) (x : D) : TangentSpace J x := (Pi.single j 1 : D)

private theorem constantAxis_smooth (j : Fin 4) (x : D) :
    ContMDiffAt J (J).tangent (⊤ : ℕ∞)
      (fun y => (⟨y,constantAxis j y⟩ : TangentBundle J D)) x := by
  exact (contMDiffAt_vectorSpace_iff_contDiffAt (V := constantAxis j)).2 contDiffAt_const

private theorem constantAxis_commute (j k : Fin 4) :
    mlieBracket J (constantAxis j) (constantAxis k) = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  change lieBracketWithin ℝ (fun _ : D => Pi.single j (1:ℝ))
    (fun _ => Pi.single k (1:ℝ)) univ = (0 : D → D)
  rw [lieBracketWithin_univ]
  funext x
  simp [lieBracket]

private theorem inverse_derivative (F : OpenPartialHomeomorph D Resolved)
    {z : D} (hz : z ∈ F.source)
    (hf : ContMDiffAt J realModel (⊤ : ℕ∞) F z)
    (hg : ContMDiffAt realModel J (⊤ : ℕ∞) F.symm (F z)) :
    (mfderiv realModel J F.symm (F z)).IsInvertible ∧
    (mfderiv realModel J F.symm (F z)).inverse = mfderiv J realModel F z := by
  have hl : F.symm ∘ F =ᶠ[𝓝 z] id := F.eventually_left_inverse hz
  have hr : F ∘ F.symm =ᶠ[𝓝 (F z)] id := F.eventually_right_inverse' hz
  have dl := hl.mfderiv_eq (I:=J) (I':=J)
  have dr := hr.mfderiv_eq (I:=realModel) (I':=realModel)
  have hf' := hf.mdifferentiableAt (by simp)
  have hg' := hg.mdifferentiableAt (by simp)
  have hf'' : MDifferentiableAt J realModel F (F.symm (F z)) := by
    rw [F.left_inv hz]
    exact hf'
  rw [mfderiv_comp z hg' hf',mfderiv_id] at dl
  rw [mfderiv_comp (F z) hf'' hg',F.left_inv hz,mfderiv_id] at dr
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse dl dr,
    ContinuousLinearMap.inverse_eq dl dr⟩

private theorem fields_at (F : OpenPartialHomeomorph D Resolved)
    {z : D} (hz : z ∈ F.source)
    (hf : ContMDiffAt J realModel (⊤ : ℕ∞) F z)
    (hg : ContMDiffAt realModel J (⊤ : ℕ∞) F.symm (F z)) :
    let X := fun j => mpullback realModel J F.symm (constantAxis j)
    (∀ j, ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
      (fun y => (⟨y,X j y⟩ : TangentBundle realModel Resolved)) (F z)) ∧
    (∀ j k, mlieBracket realModel (X j) (X k) (F z) = 0) ∧
    ∀ j, X j (F z) = mfderiv J realModel F z (Pi.single j 1) := by
  obtain ⟨inv,eq⟩ := inverse_derivative F hz hf hg
  refine ⟨fun j => ?_, fun j k => ?_, fun j => ?_⟩
  · exact ContMDiffAt.mpullback_vectorField_preimage (V := constantAxis j)
      (constantAxis_smooth j _) hg inv (by simp)
  · have h := mpullback_mlieBracket (V:=constantAxis j) (W:=constantAxis k)
      ((constantAxis_smooth j _).mdifferentiableAt (by simp))
      ((constantAxis_smooth k _).mdifferentiableAt (by simp)) hg (by simp)
    rw [constantAxis_commute,mpullback_zero] at h
    exact h.symm
  · exact congrArg (fun L : D →L[ℝ] R4 => L (Pi.single j 1)) eq

/-- Coordinate fields induced by a locally invertible smooth parameter change.
Only the restriction to the image of a neighbourhood of the point is used. -/
theorem param_fields (i : ChartIndex) [Nonempty i.domain] (φ : D → C2) (q : D)
    (hs : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ (⊤ : ℕ∞) φ z)
    (hb : Function.Bijective (fderiv ℝ φ q)) (hq : φ q ∈ i.domain) :
    ∃ X : Fin 4 → (y : Resolved) → TangentSpace realModel y,
      ∀ᶠ z in 𝓝 q,
        (∀ j, ContMDiffAt realModel realModel.tangent (⊤ : ℕ∞)
          (fun y => (⟨y,X j y⟩ : TangentBundle realModel Resolved)) ((i.chart.symm ∘ φ) z)) ∧
        (∀ j k, VectorField.mlieBracket realModel (X j) (X k) ((i.chart.symm ∘ φ) z) = 0) ∧
        ∀ j, X j ((i.chart.symm ∘ φ) z) = mfderiv J realModel
          (i.chart.symm ∘ φ) z (Pi.single j 1) := by
  have h := hs.self_of_nhds
  let A := (LinearEquiv.ofBijective (fderiv ℝ φ q).toLinearMap hb).toContinuousLinearEquiv
  have ha : HasFDerivAt φ (A : D →L[ℝ] C2) q :=
    (h.differentiableAt (by simp)).hasFDerivAt
  let e := h.toOpenPartialHomeomorph φ ha (by simp)
  let F := e.trans i.chart.symm
  have hφ : (fderiv ℝ φ q).IsInvertible := ⟨A,rfl⟩
  have near := (h.continuousAt_fderiv (by simp)).eventually hφ.eventually_nhds
  have inF : q ∈ F.source := by
    change q ∈ e.source ∧ φ q ∈ i.chart.target
    exact ⟨h.mem_toOpenPartialHomeomorph_source ha (by simp),by rw [i.chart_target]; exact hq⟩
  refine ⟨fun j => mpullback realModel J F.symm (constantAxis j), ?_⟩
  filter_upwards [hs,near,F.open_source.mem_nhds inF] with z hz inv hF
  have ze : z ∈ e.source := hF.1
  have zz : φ z ∈ i.chart.target := hF.2
  let p : i.domain := ⟨φ z,by rw [i.chart_target] at zz; exact zz⟩
  have d : ContMDiffAt complexCoordinatesModel realModel (⊤ : ℕ∞) i.chart.symm (φ z) :=
    (realChart_symm_smooth (i.atParam p)).contMDiffAt (i.chart.open_target.mem_nhds zz)
  have c : ContMDiffAt realModel complexCoordinatesModel (⊤ : ℕ∞) i.chart (F z) :=
    (realChart_smooth (i.atParam p)).contMDiffAt
      (i.chart.open_source.mem_nhds (i.chart.map_target zz))
  obtain ⟨B,hB⟩ := inv
  have de : ContDiffAt ℝ (⊤ : ℕ∞) e.symm (i.chart (F z)) := by
    change ContDiffAt ℝ (⊤ : ℕ∞) e.symm (i.chart (i.chart.symm (e z)))
    rw [i.chart.right_inv (show e z ∈ i.chart.target from zz)]
    apply e.contDiffAt_symm (f₀' := B) (e.map_source ze)
    · rw [e.left_inv ze,hB]
      exact (hz.differentiableAt (by simp)).hasFDerivAt
    · rw [e.left_inv ze]
      exact hz
  exact fields_at F hF (d.comp z hz.contMDiffAt) (de.contMDiffAt.comp (F z) c)

end Ricci5.Kummer.RealGeometry

