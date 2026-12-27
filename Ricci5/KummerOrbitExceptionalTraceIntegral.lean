import Ricci5.KummerOrbitExceptionalProjectedPair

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

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {g : GaugeMetric}
  {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

def inAtlas (M : IndependentMarking) (V : GlobalModeForm) (y : Resolved) : Two :=
  (V y).compContinuousLinearMap (realFrame (M.atlas.frame y)).symm.toContinuousLinearMap

def globalModeEnd (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (V : GlobalModeForm) (j : Fin 3) (y : Resolved) : Module.End ℝ (RTangent y) :=
  let G := M.atlas.frame y
  (realFrame G).symm.toLinearEquiv.conj (modeEnd (M.limitTriple A u G) (M.inAtlas V y) j)

theorem GlobalRepresentative.in_frame {Y : Resolved → Two} {V : GlobalModeForm}
    (e : GlobalRepresentative M Y V) : M.inAtlas V =ᵐ[flatMeasure] Y := by
  filter_upwards [e.1] with y hy
  rw [inAtlas,hy,modeRealization]
  ext z
  let L := realFrame (M.atlas.frame y)
  change Y y (L ∘ (L.symm ∘ z)) = Y y z
  congr 1
  funext i
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]

theorem PointwiseSolution.global_lower (sol : M.PointwiseSolution A a K q D H u)
    (ori : M.OrientedMetric A u) (V : GlobalModeForm) (j : Fin 3) (y : Resolved)
    (v w : RTangent y) :
    M.limitMetric A u y (M.globalModeEnd A u V j y v) w = M.globalModeTensor A u V j y v w := by
  let G := M.atlas.frame y
  let L := realFrame G
  let B := M.limitTriple A u G
  have e : L (M.globalModeEnd A u V j y v) = modeEnd B (M.inAtlas V y) j (L v) :=
    L.apply_symm_apply _
  change tripleMetric B (L (M.globalModeEnd A u V j y v)) (L w) = V y ![M.limitOperator A u j y v,w]
  rw [e]
  have h := sol.unit G (M.atlas.frame_active y)
  change modePair B (M.inAtlas V y) j (L v) (L w) = _
  rw [modePair_eval h (ori.positiveSign y)]
  change V y (L.symm ∘ ![quatField B j (L v),L w]) = _
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact L.symm_apply_apply w

def modeTrace (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (V W : GlobalModeForm) (j k : Fin 3) (y : Resolved) :=
  LinearMap.trace ℝ (RTangent y) (M.globalModeEnd A u V j y * M.globalModeEnd A u W k y)

theorem GlobalModeData.trace_ae (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (b c : Tip) (j k : Fin 3) :
    M.modeTrace A u (Q b) (Q c) j k =ᵐ[flatMeasure] fun y =>
      ((1:Mat) j k * (-4)) *
      M.modePairing (M.projectedField A u b (X b)) (M.projectedField A u c (X c)) y := by
  filter_upwards [(d.projected b).in_frame,(d.projected c).in_frame] with y eb ec
  let G := M.atlas.frame y
  let B := M.limitTriple A u G
  let L := (realFrame G).symm.toLinearEquiv
  let V := M.projectedField A u b (X b) y
  let W := M.projectedField A u c (X c) y
  have h := sol.unit G (M.atlas.frame_active y)
  have nb : WedgeNormal B V := normalPart_orth h _
  have nc : WedgeNormal B W := normalPart_orth h _
  have z (R S : Module.End ℝ C2) :
      LinearMap.trace ℝ (RTangent y) (L.conj R * L.conj S) = LinearMap.trace ℝ C2 (R*S) := by
    change LinearMap.trace ℝ _ ((L.conj R).comp (L.conj S)) = _
    rw [←LinearEquiv.conj_comp,LinearMap.trace_conj']
    rfl
  have eq := (div_eq_iff (area_nonzero G.index)).mp (sol.gram G (M.atlas.frame_active y) 0 0)
  rw [cross_diagonal,Matrix.one_apply_eq,one_mul] at eq
  have gf : formPf (B 0) = Complex.normSq G.index.areaCoefficient := by unfold B;linarith
  unfold modeTrace globalModeEnd
  rw [eb,ec]
  change LinearMap.trace ℝ _ (L.conj (modeEnd B V j) * L.conj (modeEnd B W k)) =
    _ * (formPfCross V W / (2 * Complex.normSq G.index.areaCoefficient))
  rw [z,mode_trace_gram h nb nc,gf]
  ring

theorem GlobalModeData.trace_integral (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (b c : Tip) (j k : Fin 3) :
    Integrable (M.modeTrace A u (Q b) (Q c) j k) flatMeasure ∧
    (∫ y, M.modeTrace A u (Q b) (Q c) j k y ∂flatMeasure) =
      (1:Mat) j k * (-4) * (M.seedIntersection b c - M.seedMoment A u c ⬝ᵥ M.seedMoment A u b) := by
  have e := d.trace_ae sol b c j k
  obtain ⟨it,z⟩ := d.projected_integral sol h det b c
  exact ⟨(it.const_mul _).congr e.symm,by rw [integral_congr_ae e,integral_const_mul,z]⟩

theorem representsPair.transfer {Y Z : Resolved → Two} {V W : GlobalModeForm} {r : ℝ}
    (i : M.representsPair Y Z r) (v : GlobalRepresentative M Y V) (w : GlobalRepresentative M Z W) :
    M.representsPair (M.inAtlas V) (M.inAtlas W) r := by
  have eq : M.modePairing (M.inAtlas V) (M.inAtlas W) =ᵐ[flatMeasure] M.modePairing Y Z := by
    filter_upwards [v.in_frame,w.in_frame] with y e f
    rw [modePairing,e,f];rfl
  exact ⟨i.1.congr eq.symm,(integral_congr_ae eq).trans i.2⟩

structure ModeIntegrals (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (P Q : Tip → GlobalModeForm) : Prop where
  lower : ∀ b j y v w, M.limitMetric A u y (M.globalModeEnd A u (Q b) j y v) w =
    M.globalModeTensor A u (Q b) j y v w
  full : ∀ b c, M.representsPair (M.inAtlas (P b)) (M.inAtlas (P c)) (M.seedIntersection b c)
  projected : ∀ b c, M.representsPair (M.inAtlas (Q b)) (M.inAtlas (Q c))
    (M.seedIntersection b c - M.seedMoment A u c ⬝ᵥ M.seedMoment A u b)
  trace : ∀ b c j k, Integrable (M.modeTrace A u (Q b) (Q c) j k) flatMeasure ∧
    (∫ y, M.modeTrace A u (Q b) (Q c) j k y ∂flatMeasure) =
      (1:Mat) j k * (-4) * (M.seedIntersection b c - M.seedMoment A u c ⬝ᵥ M.seedMoment A u b)

theorem GlobalModeData.integrals (d : M.GlobalModeData A u g X P Q)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose)
    (ori : M.OrientedMetric A u) : M.ModeIntegrals A u P Q :=
  ⟨fun b => sol.global_lower ori (Q b),
    fun b c => (d.intersection sol h det b c).transfer (d.full b) (d.full c),
    fun b c => (d.projected_integral sol h det b c).transfer (d.projected b) (d.projected c),
    d.trace_integral sol h det⟩

open scoped Matrix.Norms.Operator
theorem prescribed_mode_integrals {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          (M u).OrientedMetric A seq ∧ (M u).RicciFlatAtlas A seq ∧
          (M u).WeakModes A seq (RealGeometry.smoothMetric P) ∧
          (M u).KernelModes A seq (RealGeometry.smoothMetric P) ∧
          (∃ X Pp Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X Pp Q ∧
            (M u).ModeIntegrals A seq Pp Q) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_global_modes hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,N,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,ker,⟨X,Pp,Q,dg⟩,per⟩ := info z hz
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,
    ker,⟨X,Pp,Q,dg,dg.integrals sol h det ori⟩,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
