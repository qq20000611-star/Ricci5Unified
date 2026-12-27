import Mathlib.Analysis.Normed.Group.Uniform
import Ricci5.KummerGlobalEnergy
import Ricci5.KummerScalarChartInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Weak inversion of both global scalar divergence equations on the actual
resolution for divergence data. Test covectors are the (1,0) derivatives
of single-valued smooth complex functions in every chart. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration Wirtinger

def chartValue (i : ChartIndex) (f : Resolved → ℂ) (x : C2) : ℂ := by
  classical
  exact if h : x∈i.domain then f (i.param ⟨x,h⟩) else 0

def holPart (D : C2 →L[ℝ] ℂ) : C2 :=
  ((D (axis 0)-Complex.I*D (Complex.I • axis 0))/2,
   (D (axis 1)-Complex.I*D (Complex.I • axis 1))/2)

theorem holPart_add (D E : C2 →L[ℝ] ℂ) : holPart (D+E)=holPart D+holPart E := by
  apply Prod.ext <;> simp [holPart] <;> ring

theorem holPart_smul (c : ℝ) (D : C2 →L[ℝ] ℂ) : holPart (c • D)=c • holPart D := by
  apply Prod.ext <;> simp [holPart,Complex.real_smul] <;> ring

def HasPotential (u : smoothFields) (f : Resolved → ℂ) : Prop :=
  ∀ i : ChartIndex, ContDiffOn ℝ (⊤ : ℕ∞) (chartValue i f) i.domain ∧ ∀ p : i.domain,
    chartCoeffs (i.atParam p) (u.val (i.param p))=holPart (fderiv ℝ (chartValue i f) p.val)

theorem zero_hasPotential : HasPotential 0 0 := by
  intro i
  have v : chartValue i 0=0 := by funext x; simp [chartValue]
  rw [v]
  refine ⟨contDiffOn_const,?_⟩
  intro p
  simp [chartCoeffs,coefficients,holPart]

theorem HasPotential.add {u v : smoothFields} {f g : Resolved → ℂ} (hu : HasPotential u f)
    (hv : HasPotential v g) : HasPotential (u+v) (f+g) := by
  intro i
  have add : chartValue i (f+g)=fun x => chartValue i f x+chartValue i g x := by
    classical
    funext x
    by_cases hx : x∈i.domain <;> simp [chartValue,hx]
  rw [add]
  refine ⟨(hu i).1.add (hv i).1,?_⟩
  intro p
  have df := ((hu i).1.contDiffAt (i.domain_open.mem_nhds p.property)).differentiableAt (by simp)
  have dg := ((hv i).1.contDiffAt (i.domain_open.mem_nhds p.property)).differentiableAt (by simp)
  rw [fderiv_fun_add df dg,holPart_add,←(hu i).2 p,←(hv i).2 p]
  rfl

theorem HasPotential.smul (c : ℝ) {u : smoothFields} {f : Resolved → ℂ} (hu : HasPotential u f) :
    HasPotential (c • u) (c • f) := by
  intro i
  have sm : chartValue i (c • f)=fun x => c • chartValue i f x := by
    classical
    funext x
    by_cases hx : x∈i.domain <;> simp [chartValue,hx]
  rw [sm]
  refine ⟨(contDiffOn_const (c:=c)).smul (hu i).1,?_⟩
  intro p
  have df := ((hu i).1.contDiffAt (i.domain_open.mem_nhds p.property)).differentiableAt (by simp)
  change chartCoeffs _ _=holPart (fderiv ℝ (c • chartValue i f) p.val)
  rw [(df.hasFDerivAt.const_smul c).fderiv,holPart_smul,←(hu i).2 p]
  rfl

def gradients (P : BackgroundScale) (θ : Density) : Submodule ℝ (Fields P θ) where
  carrier := {u | ∃ f, HasPotential u f}
  zero_mem' := ⟨0,zero_hasPotential⟩
  add_mem' := by rintro _ _ ⟨f,hf⟩ ⟨g,hg⟩; exact ⟨f+g,hf.add hg⟩
  smul_mem' := by rintro c _ ⟨f,hf⟩; exact ⟨c • f,hf.smul c⟩

def smoothImage (P : BackgroundScale) (θ : Density) : Submodule ℝ (CotangentL2 P θ) :=
  (gradients P θ).map ((UniformSpace.Completion.toComplL : Fields P θ →L[ℝ] CotangentL2 P θ).toLinearMap)

def energyGradients (P : BackgroundScale) (θ : Density) := (smoothImage P θ).topologicalClosure

instance (P : BackgroundScale) (θ : Density) : CompleteSpace (energyGradients P θ) :=
  (smoothImage P θ).isClosed_topologicalClosure.completeSpace_coe

def weakInverse (P : BackgroundScale) (θ : Density) : CotangentL2 P θ →L[ℝ] CotangentL2 P θ :=
  (energyGradients P θ).starProjection

theorem weakInverse_mem (P : BackgroundScale) (θ : Density) (F : CotangentL2 P θ) :
    weakInverse P θ F∈energyGradients P θ := Submodule.starProjection_apply_mem _ _

/-- The divergence equation tested against actual smooth global potentials. -/
theorem weakInverse_test (P : BackgroundScale) (θ : Density) (F : CotangentL2 P θ)
    {u : Fields P θ} {f : Resolved → ℂ} (test : HasPotential u f) :
    ⟪weakInverse P θ F,(u : CotangentL2 P θ)⟫_ℝ=⟪F,(u : CotangentL2 P θ)⟫_ℝ := by
  have mem : (u : CotangentL2 P θ)∈energyGradients P θ :=
    (smoothImage P θ).le_topologicalClosure ⟨u,⟨f,test⟩,rfl⟩
  exact (sub_eq_zero.mp ((inner_sub_left ..).symm.trans
    (Submodule.starProjection_inner_eq_zero F _ mem))).symm

theorem weakInverse_unique (P : BackgroundScale) (θ : Density) (F v : CotangentL2 P θ)
    (hv : v∈energyGradients P θ)
    (eqn : ∀ (u : Fields P θ) (f : Resolved → ℂ), HasPotential u f →
      ⟪v,(u : CotangentL2 P θ)⟫_ℝ=⟪F,(u : CotangentL2 P θ)⟫_ℝ) :
    v=weakInverse P θ F := by
  have closed : IsClosed {b : CotangentL2 P θ | ⟪F-v,b⟫_ℝ=0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have inc : (smoothImage P θ : Set (CotangentL2 P θ))⊆{b | ⟪F-v,b⟫_ℝ=0} := by
    rintro _ ⟨u,⟨f,hu⟩,rfl⟩
    exact (inner_sub_left ..).trans (sub_eq_zero.mpr (eqn u f hu).symm)
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv
    (fun b hb => closure_minimal inc closed hb)).symm

theorem weakInverse_norm_le (P : BackgroundScale) (θ : Density) (F : CotangentL2 P θ) :
    ‖weakInverse P θ F‖≤‖F‖ := (energyGradients P θ).norm_starProjection_apply_le F

end Ricci5.Kummer.Variational
