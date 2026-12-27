import Ricci5.KummerOrbitModeKernel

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
open QuatCalc
namespace Mode
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric
open Ricci5.PeriodMoments.PeriodForm

variable {B : C2 → ChartTriple} {p x : C2}
variable {Γ : C2 → Connection} {W : C2 → Two}

def ClosedTwoAt (W : C2 → Two) (p : C2) := ContDiffAt ℝ 2 W p ∧ extDeriv W p = 0

theorem ClosedTwoAt.add {V : C2 → Two} (h : ClosedTwoAt W p) (k : ClosedTwoAt V p) :
    ClosedTwoAt (W+V) p := by
  refine ⟨h.1.add k.1,?_⟩
  rw [extDeriv_add (h.1.differentiableAt (by simp)) (k.1.differentiableAt (by simp)),
    h.2,k.2,add_zero]

theorem ClosedTwoAt.smul (h : ClosedTwoAt W p) (r : ℝ) :
    ClosedTwoAt (r • W) p := by
  refine ⟨h.1.const_smul r,?_⟩
  rw [extDeriv_smul,h.2,smul_zero]

theorem ClosedTwoAt.sub {V : C2 → Two} (h : ClosedTwoAt W p) (k : ClosedTwoAt V p) :
    ClosedTwoAt (W-V) p := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (k.smul (-1))

theorem closed_combination (h : ∀ j, ClosedTwoAt (fun z => B z j) p) (v : Period) :
    ClosedTwoAt (fun z => tripleMap (B z) v) p :=
  ((h 0).smul (v 0) |>.add ((h 1).smul (v 1))).add ((h 2).smul (v 2))

def projected (B : C2 → ChartTriple) (W : C2 → Two) (z : C2) := normalPart (B z) (W z)

theorem projected_closed (h : ∀ j, ClosedTwoAt (fun z => B z j) p) (r : ClosedTwoAt W p)
    {v : Period} (e : ∀ᶠ z in 𝓝 p, wedgeCoordinates (B z) (W z) = v) :
    ClosedTwoAt (projected B W) p := by
  have f : projected B W =ᶠ[𝓝 p] W - (fun z => tripleMap (B z) v) := by
    filter_upwards [e] with z hz
    rw [projected,normalPart,hz];rfl
  have t := r.sub (closed_combination h v)
  exact ⟨t.1.congr_of_eventuallyEq f,f.extDeriv_eq.trans t.2⟩

structure ChartData (B : C2 → ChartTriple) (Γ : C2 → Connection) (p : C2) : Prop where
  patch : ParallelQuaternionPatch B Γ p
  sign : wedgeSign (B p) = 1
  closed : ∀ j, ClosedTwoAt (fun z => B z j) p

theorem projected_input (h : ∀ᶠ z in 𝓝 p, ChartData B Γ z)
    (r : ∀ᶠ z in 𝓝 p, ClosedTwoAt W z)
    {v : Period} (e : ∀ᶠ z in 𝓝 p, wedgeCoordinates (B z) (W z) = v) :
    SecondInput B Γ (projected B W) p := by
  refine ⟨?_,(projected_closed h.self_of_nhds.closed r.self_of_nhds e).1⟩
  filter_upwards [h,r,e.eventually_nhds] with z hz rz ez
  have c := projected_closed hz.closed rz ez
  exact ⟨hz.patch,hz.sign,normalPart_orth hz.patch.unit _,c.1.differentiableAt (by simp),c.2⟩

structure KernelAt (B : C2 → ChartTriple) (Γ : C2 → Connection) (W : C2 → Two)
    (p : C2) : Prop where
  symmetry : ∀ j v w, tensor B W j p v w = tensor B W j p w v
  trace : ∀ j, LinearMap.trace ℝ C2 (modeEnd (B p) (W p) j) = 0
  lowered : ∀ j v w, tensor B W j p v w =
    patchMetric B p (modeEnd (B p) (W p) j v) w
  coclosed : ∀ x, patchMetric B p x x = 1 → ∀ v, divergence Γ (alt W) p (axes B p x) v = 0
  transverse : ∀ x, patchMetric B p x x = 1 → ∀ j v,
    divergence Γ (tensor B W j) p (axes B p x) v = 0
  harmonic : ∀ x, patchMetric B p x x = 1 → exteriorLap (hessianMatrix Γ (alt W) p (axes B p x)) = 0
  kernel : ∀ x, patchMetric B p x x = 1 → ∀ j, lichnerowicz B Γ (tensor B W j) p (axes B p x) = 0

theorem kernel_of_closed (h : SecondInput B Γ W p) : KernelAt B Γ W p := by
  have t := h.1.self_of_nhds
  exact ⟨t.symm,modeEnd_trace t.patch.unit t.normal,tensor_eq t.patch.unit t.sign W,
    fun _ hx => normal_coclosed h.1 hx,fun _ hx => mode_divergence h.1 hx,
    fun x _ => normal_harmonic h x, fun _ hx => tensor_kernel h hx⟩

structure RicciFlatAt (B : C2 → ChartTriple) (Γ : C2 → Connection) (p : C2) : Prop where
  data : ChartData B Γ p
  unit : ∃ x, patchMetric B p x x = 1
  gram : ∀ x, patchMetric B p x x = 1 → ∀ i j,
    patchMetric B p (axes B p x i) (axes B p x j) = (1:Mat4) i j
  span : ∀ x, patchMetric B p x x = 1 → Submodule.span ℝ (Set.range (axes B p x)) = ⊤
  ricci : ∀ x, patchMetric B p x x = 1 → FlatRicci (curvatureMatrix B Γ p (axes B p x))
  modes : ∀ H : Tip → C2 → Two, ∀ v : Tip → Period,
    (∀ b, ∀ᶠ z in 𝓝 p, ClosedTwoAt (H b) z ∧ wedgeCoordinates (B z) (H b z) = v b) →
    ∀ b, KernelAt B Γ (projected B (H b)) p

theorem ricciFlatAt (h : ∀ᶠ z in 𝓝 p, ChartData B Γ z) : RicciFlatAt B Γ p := by
  have s := h.self_of_nhds.patch.toQuaternionPatch
  refine ⟨h.self_of_nhds,unit_exists s,fun _ hx => axes_gram s hx,fun _ hx => axes_span s hx,
    fun x _ => curvature_ricci_flat (h.mono fun _ hz => hz.patch) x,?_⟩
  intro H v eq b
  exact kernel_of_closed (projected_input h ((eq b).mono fun _ e => e.1)
    ((eq b).mono fun _ e => e.2))

end Mode
def RicciFlatAtlas (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) : Prop :=
  ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → Connection),
    i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
    ∀ x ∈ ball (0:C2) (1/2), Mode.RicciFlatAt (fun z j => M.localTriple A u i o r t j z) Γ x

theorem PointwiseSolution.ricci_flat {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u)
    (ori : M.OrientedMetric A u) : M.RicciFlatAtlas A u := by
  intro y
  obtain ⟨i,inst,o,r,t,e,hr,ht,dom,reg,eq⟩ := sol.classical y
  let B := fun z j => M.localTriple A u i o r t j z
  let U := ball (0:C2) (1/2)
  have c (x) (hx : x ∈ U) (j) : ContDiffAt ℝ 3 (fun z => B z j) x :=
    (reg j).contDiffAt (isOpen_ball.mem_nhds hx)
  have patch (x) (hx : x ∈ U) : QuaternionPatch B x :=
    quaternionPatch_of_closed (c x hx) (unitWedge_of_gram i (eq x hx).2) (eq x hx).1
  have around (x) (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, QuaternionPatch B z :=
    (isOpen_ball.eventually_mem hx).mono patch
  choose! Γ lc par using fun x hx => patch_parallel (c x hx) (around x hx)
  have data (x) (hx : x ∈ U) : Mode.ChartData B Γ x := by
    have dx := dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx))
    have sign : wedgeSign (B x) = 1 := (sol.sign_scaled i o hr ht dx).trans (ori.positiveSign _)
    refine ⟨?_,sign,fun j => ⟨(c x hx j).of_le (by norm_num),(eq x hx).1 j⟩⟩
    exact ⟨patch x hx,lc x hx,connection_regular ((isOpen_ball.eventually_mem hx).mono fun z hz =>
      ⟨patch z hz,lc z hz⟩),fun j => funext fun v => funext fun w =>
      patch_nijenhuis (c x hx) (around x hx) j v w,par x hx,
      fun j _ hy => covariant_quat (patch x hx) j (par x hx j) hy⟩
  exact ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,
    fun _ hx => Mode.ricciFlatAt ((isOpen_ball.eventually_mem hx).mono data)⟩

open scoped Matrix.Norms.Operator
theorem prescribed_ricci_flat {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_oriented_metric hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,M,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,cl,par,ori,per⟩ := info u hu
  exact ⟨h,det,hn,sv,sa,q,T,eq,stay,patches,cap,sol,cl,par,ori,sol.ricci_flat ori,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
