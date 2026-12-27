import Ricci5.KummerOrbitQuatPositive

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

abbrev RTangent (y : Resolved) := TangentSpace realModel y

def limitMetric (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (y : Resolved) : RTangent y →ₗ[ℝ] RTangent y →ₗ[ℝ] ℝ :=
  let F := M.atlas.frame y
  let L := (realFrame F).toLinearEquiv.toLinearMap
  (tripleMetric (M.limitTriple A u F)).compl₁₂ L L

def limitOperator (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (j : Fin 3) (y : Resolved) : Module.End ℝ (RTangent y) :=
  let F := M.atlas.frame y
  let L := (realFrame F).toLinearEquiv
  L.symm.toLinearMap.comp ((quatField (M.limitTriple A u F) j).comp L.toLinearMap)

def fundamentalPair (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (j : Fin 3) (y : Resolved) (v w : RTangent y) :=
  M.limitMetric A u y (M.limitOperator A u j y v) w

variable {M : IndependentMarking} {A : Mat} {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple}

theorem realFrame_transition {y : Resolved} (F G : SurfaceFrame y) (v : RTangent y) :
    realFrame G v = fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val (realFrame F v) := by
  rw [realFrame_change F G,((chart_change_hol F G).differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  rfl

theorem PointwiseSolution.surface_metric (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) (v w : RTangent y) :
    M.limitMetric A u y v w =
      tripleMetric (M.limitTriple A u F) (realFrame F v) (realFrame F w) := by
  let G := M.atlas.frame y
  change tripleMetric (M.limitTriple A u G) (realFrame G v) (realFrame G w) = _
  rw [realFrame_transition F G v,realFrame_transition F G w]
  exact (sol.metric_change F G hf (M.atlas.frame_active y) _ _).symm

theorem PointwiseSolution.surface_operator (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (j : Fin 3) (v : RTangent y) :
    realFrame F (M.limitOperator A u j y v) = quatField (M.limitTriple A u F) j (realFrame F v) := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  rw [realFrame_transition G F (M.limitOperator A u j y v),realFrame_transition G F v,
    (sol.unit F hf).quatField_eq]
  have e : realFrame G (M.limitOperator A u j y v) =
      quatField (M.limitTriple A u G) j (realFrame G v) := (realFrame G).apply_symm_apply _
  rw [e,(sol.unit G hg).quatField_eq]
  exact sol.quat_change G F hg hf j _

theorem PointwiseSolution.surface_form (sol : M.PointwiseSolution A a K q D H u)
    (pos : ∀ y, M.limitSign A u y = 1)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (j : Fin 3) (v w : RTangent y) :
    M.fundamentalPair A u j y v w =
      M.limitTriple A u F j ![realFrame F v,realFrame F w] := by
  have h := sol.unit F hf
  rw [fundamentalPair,sol.surface_metric F hf,sol.surface_operator F hf,h.quatField_eq,
    h.fundamental,sol.sign_frame F hf,pos,one_mul]

theorem real_bolt_frame (b : Tip) (s : Bool) (z v : ℂ) :
    realFrame ((ChartIndex.cap b s).atParam (boltParameter z))
      (mfderiv 𝓘(ℝ,ℂ) realModel (exceptionalLine b s) z v) = boltInc v := by
  let i := ChartIndex.cap b s
  let F := i.atParam (boltParameter z)
  let : Nonempty i.domain := ⟨boltParameter z⟩
  have he : F.chart ∘ exceptionalLine b s = boltInc := by
    funext a
    exact i.chart_param (boltParameter a)
  have hi : exceptionalLine b s = F.chart.symm ∘ boltInc := by
    funext a
    exact (i.chart_symm_param (boltParameter a)).symm
  have hs : boltInc z ∈ F.chart.target := i.chart_target.symm ▸ (boltParameter z).property
  have hd : MDifferentiableAt 𝓘(ℝ,ℂ) realModel (exceptionalLine b s) z := by
    rw [hi]
    exact ((realChart_symm_smooth F).contMDiffAt
      (F.chart.open_target.mem_nhds hs)).mdifferentiableAt (by simp) |>.comp z
        boltInc.differentiableAt.mdifferentiableAt
  have d := mfderiv_comp (I:=𝓘(ℝ,ℂ)) (I':=realModel) (I'':=complexCoordinatesModel) z
    (((realChart_smooth F).contMDiffAt (F.chart.open_source.mem_nhds F.in_source)).mdifferentiableAt
      (by simp)) hd
  rw [he,mfderiv_eq_fderiv,boltInc.fderiv] at d
  exact congrArg (fun l : ℂ →L[ℝ] C2 => l v) d.symm

def fundamentalDensity (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (j : Fin 3) (b : Tip) (s : Bool) (z : ℂ) :=
  let L := mfderiv 𝓘(ℝ,ℂ) realModel (exceptionalLine b s) z
  M.fundamentalPair A u j (exceptionalLine b s z) (L (1:ℂ)) (L Complex.I)

theorem PointwiseSolution.fundamental_density (sol : M.PointwiseSolution A a K q D H u)
    (pos : ∀ y, M.limitSign A u y = 1) (j : Fin 3) (b : Tip) (s : Bool) :
    M.fundamentalDensity A u j b s = M.limitDensity A u j b s := by
  funext z
  let F := (ChartIndex.cap b s).atParam (boltParameter z)
  have act : exceptionalLine b s z ∈ F.index.active M.atlas.S := mem_univ _
  let L := mfderiv 𝓘(ℝ,ℂ) realModel (exceptionalLine b s) z
  refine (sol.surface_form pos F act j (L (1:ℂ)) (L Complex.I)).trans ?_
  exact congrArg₂ (fun x y => M.limitTriple A u F j ![x,y])
    (real_bolt_frame b s z 1) (real_bolt_frame b s z Complex.I)

structure OrientedMetric (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) : Prop where
  positiveSign : ∀ y, M.limitSign A u y = 1
  positive : ∀ y (v : RTangent y), v ≠ 0 → 0 < M.limitMetric A u y v v
  symmetric : ∀ y v w, M.limitMetric A u y v w = M.limitMetric A u y w v
  square : ∀ y j v, M.limitOperator A u j y (M.limitOperator A u j y v) = -v
  quaternion : ∀ y v, M.limitOperator A u 0 y (M.limitOperator A u 1 y v) =
    M.limitOperator A u 2 y v ∧ M.limitOperator A u 1 y (M.limitOperator A u 0 y v) =
    -M.limitOperator A u 2 y v
  isometry : ∀ y j v w, M.limitMetric A u y (M.limitOperator A u j y v)
    (M.limitOperator A u j y w) = M.limitMetric A u y v w
  forms : ∀ {y : Resolved} (F : SurfaceFrame y), y ∈ F.index.active M.atlas.S →
    ∀ j v w, M.fundamentalPair A u j y v w = M.limitTriple A u F j ![realFrame F v,realFrame F w]

theorem PointwiseSolution.oriented_metric (sol : M.PointwiseSolution A a K q D H u)
    (pos : ∀ y, M.limitSign A u y = 1) : M.OrientedMetric A u := by
  refine ⟨pos,?_,?_,?_,?_,?_,fun F hf => sol.surface_form pos F hf⟩
  · intro y v hv
    let F := M.atlas.frame y
    have hf := M.atlas.frame_active y
    rw [sol.surface_metric F hf]
    exact (sol.unit F hf).positive ((map_ne_zero_iff _ (realFrame F).injective).mpr hv)
  · intro y v w
    exact (sol.unit _ (M.atlas.frame_active y)).symmetric
      (realFrame (M.atlas.frame y) v) (realFrame (M.atlas.frame y) w)
  · intro y j v
    let F := M.atlas.frame y
    have hf := M.atlas.frame_active y
    have h := sol.unit F hf
    apply (realFrame F).injective
    rw [sol.surface_operator F hf,sol.surface_operator F hf,h.quatField_eq,h.quat_sq,map_neg]
  · intro y v
    let F := M.atlas.frame y
    have hf := M.atlas.frame_active y
    have h := sol.unit F hf
    constructor
    · apply (realFrame F).injective
      rw [sol.surface_operator F hf,sol.surface_operator F hf,sol.surface_operator F hf,h.quatField_eq]
      exact (h.quat_mul _).1
    · apply (realFrame F).injective
      rw [map_neg,sol.surface_operator F hf,sol.surface_operator F hf,sol.surface_operator F hf,
        h.quatField_eq]
      exact (h.quat_mul _).2
  · intro y j v w
    let F := M.atlas.frame y
    have hf := M.atlas.frame_active y
    have h := sol.unit F hf
    rw [sol.surface_metric F hf,sol.surface_metric F hf,sol.surface_operator F hf,
      sol.surface_operator F hf,h.quatField_eq,h.isometry]

open scoped Matrix.Norms.Operator
/-- The periods are computed using the real manifold derivatives of the two
exceptional parametrizations and the fundamental forms of the tangent metric. -/
theorem prescribed_oriented_metric {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H : ℝ, 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        (M u).Realizes (relativePeriod a p v) s ∧ (M u).densityClose ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (preimageShift a p) u ∧
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun z => normalizer a (p + preimageShift a p z)) u ∧
        q < 1/16 ∧
        ∃ T : SmoothPotentialTriple → SmoothPotentialTriple,
          let seq := fun n : ℕ => T^[n] originTriple
          (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
          (∀ n, (M u).WeightedEnergyBall a K (seq n)) ∧
          (M u).OrbitPatches seq ∧ (M u).CapOrbitJets seq a (1/64) H ∧
          (M u).PointwiseSolution A a K q (4*(L*R^60)) H seq ∧
          (M u).ClassicalTriple A seq ∧ (M u).ParallelAtlas A seq ∧
          (M u).OrientedMetric A seq ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_parallel_triple hc hC
  obtain ⟨ρ,ρp,fit⟩ := orientation_threshold (C+1) K
  obtain ⟨ε,_,ep,_,sh⟩ := PeriodChart.shifts (C:=C) (by norm_num : (0:ℝ) < 1)
  refine ⟨min d (1/2),min r (min ρ (min ε 1)),K,L,H,hp,by positivity,by positivity,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rr,rc⟩ := lt_min_iff.mp hR.2
  obtain ⟨rρ,re⟩ := lt_min_iff.mp rc
  have he := (pow_le_of_le_one hR.1.le (lt_min_iff.mp re).2.le
    (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp re).1
  obtain ⟨s,M,P,atlas,info⟩ := fam R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,cl,par,per⟩ :=
    info u (ball_subset_ball (min_le_left _ _) hu)
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  have hv := (sh _ ⟨pow_pos hR.1 8,he⟩ p np u (ball_subset_ball (min_le_right _ _) hu)).1
  have small := (norm_add_le p _).trans (add_le_add np (mem_ball_zero_iff.mp hv).le)
  have sign := fit R ⟨hR.1,rρ⟩ _ small (M u) h det stay sol
  refine ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,cl,par,sol.oriented_metric sign,?_⟩
  intro b side j
  rw [sol.fundamental_density sign j b side]
  exact per b side j

end Ricci5.Kummer.Forms.IndependentMarking
