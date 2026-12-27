import Ricci5.KummerOrbitB1PhysicalSlice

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
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1ReadingsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


/-! The functions bounded in the estimates, evaluated on the underlying
surface in the physical frame of the same fixed chart. -/
namespace Length
variable {c C ε l : ℝ} {d : ModeConstants c C}

theorem form_components {y : Resolved} (W : (RTangent y) [⋀^Fin 2]→L[ℝ] ℝ)
    (l : ℝ) (v w : RTangent y) :
    W ![l⁻¹ • v,l⁻¹ • w] = (l^2)⁻¹ * W ![v,w] := by
  have eq : ![l⁻¹ • v,l⁻¹ • w] = fun j : Fin 2 => l⁻¹ • ![v,w] j := by
    funext j;fin_cases j <;> rfl
  rw [eq,W.map_smul_univ (fun _ => l⁻¹) ![v,w],Fin.prod_univ_two,smul_eq_mul,←sq,inv_pow]

def Readings (l : ℝ) (i : GluingChart d ε) : Prop :=
  ∀ u ∈ d.ball, ∀ x ∈ ball (0:C2) (1/4),
    let t := i.s u
    let p := modeContraction x
    let s := i.z.site
    let y := s.point p
    ∃ hy : y ∈ s.region, s.coord y = p ∧
      let e := fun v => l⁻¹ • s.basis hy v
      (∀ j v w, fundamental l t j y (e v) (e w) = i.frame u p j ![v,w]) ∧
      (∀ j k, physicalMetric l t y (e (oriented j)) (e (oriented k)) =
        metricEntries (i.frame u p) j k) ∧
      (∀ b v w, t.Q b y ![e v,e w] = ((l^2)⁻¹ • (i.mode b).omega) u x ![v,w]) ∧
      (∀ b j v w, t.M.globalModeTensor t.A t.seq (t.Q b) j y (e v) (e w) =
        tailEval j v w (((l^2)⁻¹ • (i.mode b).tensor) u x)) ∧
      ∀ j, liftTwo i.z.r i.z.t (model l t j i.z.i (zoom i.z.o i.z.r i.z.t p)) =
        expand l (i.raw u p) j

theorem readings (hl : 0 < l) (i : GluingChart d ε) : Readings l i := by
  intro u hu x hx t p s y
  have m : x ∈ modeBall := (ball_subset_ball (by norm_num : (1:ℝ)/4 ≤ 1/2)) hx
  have pm := modeContraction_self m
  have hy : y ∈ s.region := s.mem_region pm
  have co : s.coord y = p := s.coord_point pm
  have act : s.active t.M := i.ctrl.active u hu
  have ori : t.M.OrientedMetric t.A t.seq := (i.family.period u hu).2.2.1
  have om (b v w) : s.read t.M (t.M.inAtlas (t.Q b)) (s.coord y) ![v,w] =
      t.Q b y ![s.basis hy v,s.basis hy w] := by
    rw [s.read_apply _ _ hy]
    let L := realFrame (t.M.atlas.frame y)
    change t.Q b y (L.symm ∘ ![L _,L _]) = _
    congr 1
    funext j
    fin_cases j <;> simp
  refine ⟨hy,co,?_,?_,?_,?_,?_⟩
  · intro j v w
    change l^2 * t.M.limitMetric t.A t.seq y (t.M.limitOperator t.A t.seq j y
      (l⁻¹ • s.basis hy v)) (l⁻¹ • s.basis hy w) = s.triple t.M t.A t.seq p j ![v,w]
    rw [map_smul,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    have h : l^2 * (l⁻¹ * (l⁻¹ * t.M.fundamentalPair t.A t.seq j y
      (s.basis hy v) (s.basis hy w))) =
      t.M.fundamentalPair t.A t.seq j y (s.basis hy v) (s.basis hy w) := by field_simp
    apply h.trans
    rw [t.sol.surface_form ori.positiveSign (t.M.atlas.frame y) (t.M.atlas.frame_active y),
      ←co,ModeSite.triple,←t.sol.zoom_fundamental (act hy.2) j]
    exact (s.read_apply t.M (fun z => t.M.limitTriple t.A t.seq (t.M.atlas.frame z) j) hy v w).symm
  · intro j k
    have pc : i.z.site.coord y ∈ ball (0:C2) (1/4) := co.symm ▸ modeContraction_inside m
    have h := i.metric_realized hu hy pc j k
    rw [show i.z.site.coord y = p from co] at h
    rw [h,physicalMetric_eval,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
    field_simp
    rfl
  · intro b v w
    rw [form_components]
    change _ = (l^2)⁻¹ * s.read t.M (t.M.inAtlas (t.Q b)) p ![v,w]
    rw [←co,om]
  · intro b j v w
    change t.M.globalModeTensor t.A t.seq (t.Q b) j y (l⁻¹ • _) (l⁻¹ • _) =
      tailEval j v w ((l^2)⁻¹ • s.tensorRead t.M t.A t.seq (t.Q b) p)
    rw [tensor_scale,inv_pow,map_smul,smul_eq_mul,←co,
      ModeSite.tensorRead_pair act t.sol _ hy]
  · intro j
    change liftTwo i.z.r i.z.t (l^2 • _) = l^2 • _
    rw [map_smul]
    rfl

end Length

end Ricci5.Kummer.Forms.IndependentMarking
