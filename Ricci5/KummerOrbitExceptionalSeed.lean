import Ricci5.KummerOrbitModeCriterion

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def reorient (m : Marking) (flip : Bool) : Marking where
  scale := m.scale
  rotation := if flip then component 1 else 1
  unit := by cases flip <;> norm_num [component,imaginary,Quaternion.normSq_def']
  band := by cases flip <;> norm_num [component,imaginary]
  fits := m.fits

def changeTip (M : IndependentMarking) (b : Tip) (flip : Bool) : IndependentMarking where
  atlas := M.atlas
  tip c := if c = b then reorient (M.tip c) flip else M.tip c
  covers c := by split <;> exact M.covers c

def boltFactor (M : IndependentMarking) (b : Tip) :=
  (2 * (Real.pi * (M.tip b).scale.a ^ 2))⁻¹

def exceptionalSeed (M : IndependentMarking) (b : Tip) : WedgeTest :=
  M.boltFactor b • ((M.changeTip b false).markedTest (component 0) -
    (M.changeTip b true).markedTest (component 0))

theorem exceptional_regular (M : IndependentMarking) (b : Tip) :
    M.RegularTest (M.exceptionalSeed b) := by
  have r s := (M.changeTip b s).marked_regular (e:=component 0) rfl
  constructor
  · intro y F
    exact ((r false).smooth F |>.sub ((r true).smooth F)).const_smul (M.boltFactor b)
  · intro y F G hf hg u v D
    simp only [exceptionalSeed,Pi.smul_apply,Pi.sub_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply]
    rw [(r false).natural F G hf hg,(r true).natural F G hf hg]

theorem exceptional_closed (M : IndependentMarking) (b : Tip) (i : ChartIndex) :
    ContDiff ℝ ∞ (M.exceptionalSeed b i) ∧ extDeriv (M.exceptionalSeed b i) = 0 := by
  let T (s) := (M.changeTip b s).markedTest (component 0) i
  have h (s) : ContDiff ℝ ∞ (T s) ∧ extDeriv (T s) = 0 :=
    (M.changeTip b s).smooth_closed _ _
  change ContDiff ℝ ∞ (M.boltFactor b • (T false - T true)) ∧
    extDeriv (M.boltFactor b • (T false - T true)) = 0
  refine ⟨((h false).1.sub (h true).1).const_smul (M.boltFactor b),?_⟩
  funext p
  have c (s) : Mode.ClosedTwoAt (T s) p :=
    ⟨(h s).1.contDiffAt.of_le (by simp),by rw [(h s).2];rfl⟩
  exact (((c false).sub (c true)).smul (M.boltFactor b)).2

theorem exceptional_other (M : IndependentMarking) {b c : Tip} (ne : c ≠ b)
    (s : Bool) (p : C2) : M.exceptionalSeed b (.cap c s) p = 0 := by
  simp [exceptionalSeed,markedTest,field,index,changeTip,ne]

theorem exceptional_window (M : IndependentMarking) (b : Tip) (w : Torus) (p : C2) :
    M.exceptionalSeed b (.window w) p = 0 := by
  simp only [exceptionalSeed,Pi.smul_apply,Pi.sub_apply]
  rw [flat_marked (M.changeTip b false) (M.changeTip b true) w w p p,sub_self,smul_zero]

theorem exceptional_exterior (M : IndependentMarking) (b : Tip) (s : Bool)
    {p : C2} (hp : 2*(M.tip b).scale.S < radiusSq p) : M.exceptionalSeed b (.cap b s) p = 0 := by
  let i := ChartIndex.cap b s
  have e (f) : (M.changeTip b f).markedTest (component 0) i p =
      dOne (referenceOne (M.tip b).scale i (component 0)) p := by
    ext z
    have hz : z = ![z 0,z 1] := by funext k;fin_cases k <;> rfl
    rw [hz,markedTest,field,bundled_apply (((M.changeTip b f).tip (index i)).field_exact _ i p)]
    simp only [i,index,changeTip,↓reduceIte]
    exact cap_outer_reference _ (M.tip b).fits (reorient (M.tip b) f).unit
      (reorient (M.tip b) f).band (e:=component 0) rfl b s hp _ _
  change M.boltFactor b • ((M.changeTip b false).markedTest (component 0) i p -
    (M.changeTip b true).markedTest (component 0) i p) = 0
  rw [e,e,sub_self,smul_zero]

def restrictionDensity (U : WedgeTest) (b : Tip) (s : Bool) (z : ℂ) :=
  U (.cap b s) (boltParameter z).val ![boltInc 1,boltInc Complex.I]

theorem restriction_marked (M : IndependentMarking) (b : Tip) (s : Bool) :
    restrictionDensity (M.markedTest (component 0)) b s = M.density b s 0 := by
  funext z
  let F : SurfaceFrame (exceptionalLine b s z) := ⟨.cap b s,boltParameter z,rfl⟩
  have act : exceptionalLine b s z ∈ F.index.active M.atlas.S := mem_univ _
  have hv (v : ℂ) : F.components (mfderiv 𝓘(ℂ) complexModel (exceptionalLine b s) z v) =
      boltInc v := exceptionalLine_components b s z v
  unfold density
  dsimp only
  rw [M.form_in_frame (e:=component 0) rfl F act,hv,hv]
  exact bundled_apply ((M.tip (index F.index)).field_exact _ F.index F.parameter.val) _ _

theorem exceptional_period (M : IndependentMarking) (b c : Tip) (s : Bool) :
    Integrable (restrictionDensity (M.exceptionalSeed b) c s) ∧
    (∫ z, restrictionDensity (M.exceptionalSeed b) c s z) = if c = b then 1 else 0 := by
  by_cases e : c = b
  case neg =>
    have zero : restrictionDensity (M.exceptionalSeed b) c s = 0 := by
      funext z
      rw [restrictionDensity,exceptional_other M e];rfl
    rw [zero,ite_eq_right e]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩
  subst c
  let D (f : Bool) := (M.changeTip b f).density b s 0
  have eq : restrictionDensity (M.exceptionalSeed b) b s =
      fun z => M.boltFactor b * (D false z - D true z) := by
    unfold D
    rw [←restriction_marked,←restriction_marked]
    funext z
    rfl
  have i (f) : Integrable (D f) := (M.changeTip b f).axisDensity_integrable ![1,0,0] b s
  have a := (M.tip b).scale.ha
  have t : 0 < Real.pi * (M.tip b).scale.a ^ 2 := by positivity
  rw [eq,ite_eq_left rfl]
  refine ⟨((i false).sub (i true)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub (i false) (i true)]
  unfold D
  rw [period,period,boltFactor]
  norm_num [changeTip,reorient,component,imaginary]
  field_simp
  ring

theorem restriction_exact {a : RealCovector} (ha : SmoothCovector a) (b : Tip) (s : Bool) :
    restrictionDensity (exactTest a) b s = planeCurl (boltOne a b s) := by
  funext z
  let F : SurfaceFrame (exceptionalLine b s z) := ⟨.cap b s,boltParameter z,rfl⟩
  unfold restrictionDensity exactTest planeCurl boltOne
  rw [dOne_pull boltInc.contDiff.contDiffAt (show ContDiffAt ℝ ∞ (covChart a (.cap b s))
      (boltInc z) from ha F),boltInc.fderiv]
  rfl

theorem exceptional_corrected_period (M : IndependentMarking) (b c : Tip) (s : Bool)
    {a : RealCovector} (ha : SmoothCovector a) :
    Integrable (restrictionDensity (M.exceptionalSeed b + exactTest a) c s) ∧
    (∫ z, restrictionDensity (M.exceptionalSeed b + exactTest a) c s z) =
      if c = b then 1 else 0 := by
  obtain ⟨it,et⟩ := M.exceptional_period b c s
  obtain ⟨ia,ea⟩ := bolt_stokes ha c s
  have eq : restrictionDensity (M.exceptionalSeed b + exactTest a) c s =
      restrictionDensity (M.exceptionalSeed b) c s + planeCurl (boltOne a c s) := by
    rw [←restriction_exact ha];rfl
  rw [eq]
  exact ⟨it.add ia,by simp only [Pi.add_apply];rw [integral_add it ia,ea,add_zero,et]⟩

end Ricci5.Kummer.Forms.IndependentMarking
