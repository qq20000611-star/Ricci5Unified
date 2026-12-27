import Ricci5.KummerOrbitExceptionalHarmonicWindow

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

open QuatCalc
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {s : ModeSite} {X : Tip → Resolved → Two} {Γ : C2 → Connection}
  {F : Tip → C2 → Two} {y : Resolved} {P Q : GlobalModeForm}

theorem ModeSite.metric (active : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    (hy : y ∈ s.region) (hw : UnitWedge (s.triple M A u (s.coord y))) (v w : C2) :
    M.limitMetric A u y (s.basis hy v) (s.basis hy w) =
      patchMetric (s.triple M A u) (s.coord y) v w := by
  let G := M.atlas.frame y
  let T := ((s.basis hy).trans (realFrame G)).toContinuousLinearMap
  have e (i : Fin 3) (v w : C2) :
      s.triple M A u (s.coord y) i ![v,w] = M.limitTriple A u G i ![T v,T w] := by
    rw [ModeSite.triple,←sol.zoom_fundamental (active hy.2) i]
    exact s.read_apply M (fun z => M.limitTriple A u (M.atlas.frame z) i) hy v w
  exact (hw.pull (sol.unit G (M.atlas.frame_active y)) (D:=T) e v w).symm

theorem HarmonicWindow.split (h : HarmonicWindow M A u X s Γ F)
    (sol : M.PointwiseSolution A a K q D H u) (ori : M.OrientedMetric A u)
    (hy : y ∈ s.region) (b : Tip)
    (p : P y = s.atTangent (s.full M A u F b) hy) (q' : Q y = s.atTangent (F b) hy)
    (v w : RTangent y) :
    P y ![v,w] = Q y ![v,w] +
      ∑ j, M.seedMoment A u b j * M.fundamentalPair A u j y v w := by
  let L := (s.basis hy).symm
  have e (j) : M.fundamentalPair A u j y v w =
      s.triple M A u (s.coord y) j ![L v,L w] := by
    rw [sol.surface_form ori.positiveSign (M.atlas.frame y) (M.atlas.frame_active y),
      ModeSite.triple,←sol.zoom_fundamental (h.active hy.2) j]
    have z := s.read_apply M (fun z => M.limitTriple A u (M.atlas.frame z) j) hy (L v) (L w)
    simp only [L,ContinuousLinearEquiv.apply_symm_apply] at z
    exact z.symm
  rw [p,q']
  change s.full M A u F b (s.coord y) (L ∘ ![v,w]) = F b (s.coord y) (L ∘ ![v,w]) + _
  rw [show L ∘ ![v,w] = ![L v,L w] by funext i;fin_cases i <;> rfl]
  simp only [ModeSite.full,restoredForm,Pi.add_apply,tripleMap,LinearMap.coe_mk,
    AddHom.coe_mk,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,Fin.sum_univ_three,e]

structure GlobalModeData (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (g : GaugeMetric) (X : Tip → Resolved → Two) (P Q : Tip → GlobalModeForm) : Prop where
  weak : ∀ b, M.WeakRepresentative A u g b (X b)
  full : ∀ b, GlobalRepresentative M (M.representativeField b (X b)) (P b)
  projected : ∀ b, GlobalRepresentative M (M.projectedField A u b (X b)) (Q b)
  split : ∀ b y v w, P b y ![v,w] = Q b y ![v,w] +
    ∑ j, M.seedMoment A u b j * M.fundamentalPair A u j y v w
  symmetric : ∀ b j y v w,
    M.globalModeTensor A u (Q b) j y v w = M.globalModeTensor A u (Q b) j y w v
  atlas : ∀ y, ∃ s Γ F, y ∈ ModeSite.region s ∧ HarmonicWindow M A u X s Γ F ∧
    ∀ z, ∀ hz : z ∈ s.region,
      (∀ v w, M.limitMetric A u z (s.basis hz v) (s.basis hz w) =
        patchMetric (s.triple M A u) (s.coord z) v w) ∧
      ∀ b, P b z = s.atTangent (s.full M A u F b) hz ∧ Q b z = s.atTangent (F b) hz ∧
        ∀ j v w, M.globalModeTensor A u (Q b) j z (s.basis hz v) (s.basis hz w) =
          Mode.tensor (s.triple M A u) (F b) j (s.coord z) v w

theorem KernelModes.global_data {g : GaugeMetric} (h : M.KernelModes A u g)
    (sol : M.PointwiseSolution A a K q D H u) (ori : M.OrientedMetric A u) :
    ∃ X P Q, M.GlobalModeData A u g X P Q := by
  obtain ⟨X,rep,win⟩ := h.windows sol
  have full (b) : ∃ P, GlobalRepresentative M (M.representativeField b (X b)) P := by
    apply ExistsUnique.exists
    apply glue_mode_form
    intro y
    obtain ⟨s,Γ,F,hy,k⟩ := win y
    exact ⟨s,_,hy,k.lift b⟩
  have projected (b) : ∃ Q, GlobalRepresentative M (M.projectedField A u b (X b)) Q := by
    apply ExistsUnique.exists
    apply glue_mode_form
    intro y
    obtain ⟨s,Γ,F,hy,k⟩ := win y
    exact ⟨s,_,hy,k.projected b⟩
  choose P hp using full
  choose Q hq using projected
  refine ⟨X,P,Q,rep,hp,hq,?_,?_,?_⟩
  · intro b y
    obtain ⟨s,Γ,F,hy,k⟩ := win y
    exact k.split sol ori hy b ((hp b).2 _ _ (k.lift b) y hy)
      ((hq b).2 _ _ (k.projected b) y hy)
  · intro b j y v w
    obtain ⟨s,Γ,F,hy,k⟩ := win y
    obtain ⟨v,rfl⟩ := (s.basis hy).surjective v
    obtain ⟨w,rfl⟩ := (s.basis hy).surjective w
    have eq := ModeSite.tensor k.active sol hy (k.flat _ hy.2).data.patch.unit
      ((hq b).2 _ _ (k.projected b) y hy) j
    rw [eq,eq]
    exact (k.kernel b _ hy.2).2.symmetry j v w
  · intro y
    obtain ⟨s,Γ,F,hy,k⟩ := win y
    refine ⟨s,Γ,F,hy,k,fun z hz => ?_⟩
    have hw := (k.flat _ hz.2).data.patch.unit
    refine ⟨ModeSite.metric k.active sol hz hw,fun b => ?_⟩
    have e := (hq b).2 _ _ (k.projected b) z hz
    exact ⟨(hp b).2 _ _ (k.lift b) z hz,e,ModeSite.tensor k.active sol hz hw e⟩

open scoped Matrix.Norms.Operator
theorem prescribed_global_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          (∃ X Pp Q, (M u).GlobalModeData A seq (RealGeometry.smoothMetric P) X Pp Q) ∧
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_kernel_modes hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,N,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,ker,per⟩ := info z hz
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,
    ker,ker.global_data sol ori,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
