import Ricci5.KummerOrbitBoltDomination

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

section
variable {M : IndependentMarking} {A : Mat} {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple}

theorem PointwiseSolution.natural (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F G : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (hg : y ∈ G.index.active M.atlas.S) (j : Fin 3) (v w : C2) :
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    M.limitTriple A u F j ![v,w] = M.limitTriple A u G j ![T v,T w] := by
  intro T
  simp only [limitTriple,ContinuousAlternatingMap.add_apply]
  refine congrArg₂ (· + ·) ((M.marked_regular (e:=axis (A j)) rfl).natural F G hf hg v w) ?_
  rw [orbitLimit_change F G (sol.convergence F)]
  change orbitLimit u G j (T ∘ ![v,w]) = _
  rw [show T ∘ ![v,w] = ![T v,T w] by funext k; fin_cases k <;> rfl]

theorem PointwiseSolution.gram (sol : M.PointwiseSolution A a K q D H u)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S) (i j : Fin 3) :
    framePair F (M.limitTriple A u F i) (M.limitTriple A u F j) = (1:Mat) i j := by
  let G := M.atlas.frame y
  have hg := M.atlas.frame_active y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have e := cross_transform (T:=T) (sol.natural F G hf hg i) (sol.natural F G hf hg j)
  refine Eq.trans ?_ (show framePair G (M.limitTriple A u G i) (M.limitTriple A u G j) =
    (1:Mat) i j from (sol.equation y i j).1)
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [e,area_jacobian F G]
  unfold T
  ring

def localTriple (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (i : ChartIndex) (o : C2) (r t : ℝ) (j : Fin 3) (x : C2) : Two :=
  liftTwo r t (M.markedTest (axis (A j)) i (zoom o r t x)) + patchLimit i o r t u x j

theorem localTriple_regular {i : ChartIndex} {o : C2} {r t E : ℝ}
    (reg : ClassicalPatch i o r t E u) (M : IndependentMarking) (A : Mat) (j : Fin 3) :
    ContDiffOn ℝ 3 (M.localTriple A u i o r t j) (ball (0:C2) (1/2)) ∧
    ∀ x ∈ ball (0:C2) (1/2), extDeriv (M.localTriple A u i o r t j) x = 0 := by
  let B := M.markedTest (axis (A j)) i
  let F := fun x => liftTwo r t (B (zoom o r t x))
  have bs : ContDiff ℝ ∞ B := (M.smooth_closed _ _).1
  have bc : extDeriv B = 0 := (M.smooth_closed _ _).2
  have fs : ContDiff ℝ ∞ F := (liftTwo r t).contDiff.comp (bs.comp (zoom_smooth _ _ _))
  have rs : ContDiffOn ℝ 3 (rowField (patchLimit i o r t u) j) (ball (0:C2) (1/2)) :=
    contDiffOn_pi.mp reg.1 j
  refine ⟨(fs.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffOn.add rs,?_⟩
  intro x hx
  have fc : extDeriv F x = 0 := by
    have e := extDeriv_pullback (bs.differentiable (by simp) (zoom o r t x))
      (zoom_smooth o r t).contDiffAt (by simp)
    simp_rw [zoom_deriv] at e
    change extDeriv ((r*t)⁻¹ • (fun z => (B (zoom o r t z)).compContinuousLinearMap
      (stretchMap r t))) x = 0
    rw [extDeriv_smul,e,bc]
    simp;right;ext z;rfl
  change extDeriv (F + rowField (patchLimit i o r t u) j) x = 0
  rw [extDeriv_add (fs.differentiable (by simp) _)
    ((rs.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)),fc,reg.2.1 x hx j,add_zero]

theorem PointwiseSolution.local_gram (sol : M.PointwiseSolution A a K q D H u)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {x : C2} (hx : x ∈ M.zoomDomain i o r t) (j k : Fin 3) :
    formPfCross (M.localTriple A u i o r t j x) (M.localTriple A u i o r t k x) /
      (2 * Complex.normSq i.areaCoefficient) = (1:Mat) j k := by
  let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
  let F := i.atParam p
  have act : i.param p ∈ i.active M.atlas.S := by
    rw [←i.chart_symm_param p];exact hx.2
  have eq (l) : M.localTriple A u i o r t l x = liftTwo r t (M.limitTriple A u F l) := by
    rw [localTriple,(patchLimit_frame sol.convergence i o r t x p.property).2 l,limitTriple,map_add]
    rfl
  rw [eq,eq,cross_liftTwo hr ht]
  exact sol.gram F act j k

end

/-- A closed C³ triple on the active atlas with normalized wedge Gram matrix.
The coordinates at each point are fixed for the whole sequence. -/
def ClassicalTriple (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) : Prop :=
  ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ),
    i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
    let B := M.localTriple A u i o r t
    (∀ j, ContDiffOn ℝ 3 (B j) (ball (0:C2) (1/2))) ∧
    ∀ x ∈ ball (0:C2) (1/2), (∀ j, extDeriv (B j) x = 0) ∧
      ∀ j k, formPfCross (B j x) (B k x) / (2 * Complex.normSq i.areaCoefficient) = (1:Mat) j k

theorem PointwiseSolution.classical {M : IndependentMarking} {A : Mat} {a K q D H : ℝ}
    {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u) :
    M.ClassicalTriple A u := by
  intro y
  obtain ⟨i,inst,o,r,t,E,eq,hr,ht,dom,reg⟩ := sol.regular y
  refine ⟨i,inst,o,r,t,eq,hr,ht,dom,fun j => (localTriple_regular reg M A j).1,?_⟩
  intro x hx
  exact ⟨fun j => (localTriple_regular reg M A j).2 x hx,
    sol.local_gram i o hr ht (dom (closedBall_subset_closedBall
      (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)))⟩

open scoped Matrix.Norms.Operator
/-- The periods are the integrals of the corrected limit on both exceptional
charts. Analytic parameter dependence here is asserted only for the input
shift and the normalizer. -/
theorem prescribed_classical_triple {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          (M u).ClassicalTriple A seq ∧
          ∀ b side i, Integrable ((M u).limitDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).limitDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_pointwise_family hc hC
  obtain ⟨ε,_,ep,_,sh⟩ := PeriodChart.shifts (C:=C) (by norm_num : (0:ℝ) < 1)
  obtain ⟨ρ,ρp,close⟩ := uniform_densityClose (2*(C+1))
  refine ⟨min d (1/2),min r (min ρ (min ε 1)),K,L,H,hp,by positivity,by positivity,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rr,rc⟩ := lt_min_iff.mp hR.2
  obtain ⟨rρ,re⟩ := lt_min_iff.mp rc
  have he := (pow_le_of_le_one hR.1.le (lt_min_iff.mp re).2.le
    (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp re).1
  obtain ⟨s,M,P,atlas,info⟩ := fam R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,hn,periods,q,T,eq,stay,patches,cap,sol⟩ :=
    info u (ball_subset_ball (min_le_left _ _) hu)
  have np : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  have ap := pow_pos hR.1 8
  obtain ⟨hv,sv,sa,_⟩ := sh _ ⟨ap,he⟩ p np u (ball_subset_ball (min_le_right _ _) hu)
  have det : (M u).densityClose := by
    refine close R ⟨hR.1,rρ⟩ _ _ s (M u) h ?_
    intro b
    exact (mag_sup _).2.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((norm_le_pi_norm p b).trans np)
        ((norm_le_pi_norm _ b).trans (mem_ball_zero_iff.mp hv).le))) (by norm_num))
  refine ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,sol.classical,?_⟩
  intro b side i
  obtain ⟨integ,e⟩ := limit_period h det ap stay sol.convergence
    (normalizer (R^8) (p+preimageShift (R^8) p u)) b side i
  exact ⟨integ,e.trans (periods b side i)⟩

end Ricci5.Kummer.Forms.IndependentMarking
