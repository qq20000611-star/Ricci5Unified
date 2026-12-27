import Ricci5.KummerOrbitQuatConnection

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

def normalizedStretch (r t : ℝ) := (Real.sqrt (r*t))⁻¹ • stretchMap r t

theorem stretch_pair {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (g : QuatCalc.Pairing) (x y : C2) :
    g (normalizedStretch r t x) (normalizedStretch r t y) =
      (r*t)⁻¹ * g (stretchMap r t x) (stretchMap r t y) := by
  simp only [normalizedStretch,_root_.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [←mul_assoc,←mul_inv,←sq,Real.sq_sqrt (mul_pos hr ht).le]

theorem stretch_form {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (U : Two) (x y : C2) :
    liftTwo r t U ![x,y] = U ![normalizedStretch r t x,normalizedStretch r t y] := by
  rw [liftTwo_eval]
  exact (stretch_pair hr ht (twoEvaluation U) x y).symm

theorem stretch_quat {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {B C : ChartTriple} (h : UnitWedge B) (k : UnitWedge C)
    (eq : ∀ j, B j = liftTwo r t (C j)) (j : Fin 3) (x : C2) :
    stretchMap r t (quatField B j x) = quatField C j (stretchMap r t x) := by
  have e i v w : B i ![v,w] = C i ![normalizedStretch r t v,normalizedStretch r t w] := by
    rw [eq,stretch_form hr ht]
  have q := h.quat_pull k (T:=normalizedStretch r t) e j x
  simp only [normalizedStretch,_root_.smul_apply,map_smul] at q
  rw [h.quatField_eq,k.quatField_eq]
  exact smul_right_injective C2 (inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hr ht)).ne') q

theorem PointwiseSolution.metric_dilation {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u)
    (i : ChartIndex) [Nonempty i.domain] (o : C2) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {x : C2} (hx : x ∈ M.zoomDomain i o r t) :
    let B := fun j => M.localTriple A u i o r t j x
    let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
    let C := M.limitTriple A u (i.atParam p)
    wedgeSign B = wedgeSign C ∧
    (∀ v w, tripleMetric B v w = (r*t)⁻¹ * tripleMetric C (stretchMap r t v) (stretchMap r t w)) ∧
    ∀ j v, stretchMap r t (quatField B j v) = quatField C j (stretchMap r t v) := by
  intro B p C
  have act : i.param p ∈ i.active M.atlas.S := by
    rw [←i.chart_symm_param p]; exact hx.2
  have h : UnitWedge B := unitWedge_of_gram i (sol.local_gram i o hr ht hx)
  have k : UnitWedge C := sol.unit (i.atParam p) act
  have eq (j) : B j = liftTwo r t (C j) := by
    unfold B C
    rw [localTriple,(patchLimit_frame sol.convergence i o r t x p.property).2 j,limitTriple,map_add]
    rfl
  have e j v w : B j ![v,w] = C j ![normalizedStretch r t v,normalizedStretch r t w] := by
    rw [eq,stretch_form hr ht]
  exact ⟨h.sign_pull k (D:=normalizedStretch r t) e,fun v w =>
    (h.pull k (D:=normalizedStretch r t) e v w).trans (stretch_pair hr ht _ v w),
    stretch_quat hr ht h k eq⟩


def ParallelAtlas (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) : Prop :=
  ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ)
      (Γ : C2 → QuatCalc.Connection),
    i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
    let B := fun z j => M.localTriple A u i o r t j z
    ∀ x ∈ ball (0:C2) (1/2), ParallelQuaternionPatch B Γ x ∧
      ∀ hx : x ∈ M.zoomDomain i o r t,
        let p : i.domain := ⟨zoom o r t x,i.chart_target ▸ hx.1⟩
        let C := M.limitTriple A u (i.atParam p)
        wedgeSign (B x) = wedgeSign C ∧
        (∀ v w, tripleMetric (B x) v w =
          (r*t)⁻¹ * tripleMetric C (stretchMap r t v) (stretchMap r t w)) ∧
        ∀ j v, stretchMap r t (quatField (B x) j v) = quatField C j (stretchMap r t v)

theorem PointwiseSolution.parallel_atlas {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u) :
    M.ParallelAtlas A u := by
  intro y
  obtain ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,info⟩ := sol.parallel_connection y
  exact ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,fun x hx => ⟨info x hx,sol.metric_dilation i o hr ht⟩⟩

open scoped Matrix.Norms.Operator
theorem prescribed_parallel_triple {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          ∀ b side i, Integrable ((M u).limitDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).limitDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_classical_triple hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,M,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,cl,per⟩ := info u hu
  exact ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,cl,sol.parallel_atlas,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
