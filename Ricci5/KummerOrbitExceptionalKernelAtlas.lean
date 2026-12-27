import Ricci5.KummerOrbitExceptionalLimitJets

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
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}
open QuatCalc
open scoped Matrix.Norms.Operator

def KernelModes (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (g : GaugeMetric) : Prop :=
  ∃ X : Tip → Resolved → Two, (∀ b, M.WeakRepresentative A u g b (X b)) ∧
    ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → Connection),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧ closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      let Ω := fun b => M.zoomField i o r t (M.projectedField A u b (X b))
      let B := fun z j => M.localTriple A u i o r t j z
      ContDiffOn ℝ 5 B (ball (0:C2) (1/2)) ∧
      (∀ b, InteriorOrder 5 0 (1/2) (Ω b)) ∧
      ∃ F : Tip → C2 → Two, ContinuousModeSystem (ball (0:C2) (1/2)) B Γ Ω F ∧
        (∀ b, ContDiffOn ℝ 2 (F b) (ball (0:C2) (1/2))) ∧
        ∀ b, ∀ x ∈ ball (0:C2) (1/2), Mode.ClosedTwoAt (F b) x ∧ Mode.KernelAt B Γ (F b) x

theorem PointwiseSolution.kernel_modes (sol : M.PointwiseSolution A a K q D H u)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s) (det : M.densityClose)
    (ori : M.OrientedMetric A u) {g : GaugeMetric} (weak : M.WeakModes A u g)
    (patches : M.OrbitPatches u) :
    M.KernelModes A u g := by
  obtain ⟨X,rep,_⟩ := weak
  refine ⟨X,rep,?_⟩
  intro y
  obtain ⟨i,inst,o,r,t,E,e,hr,ht,dom,win⟩ := patches y
  have cl := classical_patch sol.convergence i o dom win
  let B := fun z j => M.localTriple A u i o r t j z
  let U := ball (0:C2) (1/2)
  have reg : ContDiffOn ℝ 5 B U := contDiffOn_pi.mpr (localTriple_five dom win cl A)
  have c (x) (hx : x ∈ U) (j) : ContDiffAt ℝ 3 (fun z => B z j) x :=
    ((contDiffOn_pi.mp reg j).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by norm_num)
  have closed (x) (hx : x ∈ U) (j) : extDeriv (fun z => B z j) x = 0 :=
    (localTriple_regular cl M A j).2 x hx
  have patch (x) (hx : x ∈ U) : QuaternionPatch B x :=
    quaternionPatch_of_closed (c x hx) (unitWedge_of_gram i
      (sol.local_gram i o hr ht (dom (closedBall_subset_closedBall
        (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx))))) (closed x hx)
  have around (x) (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, QuaternionPatch B z :=
    (isOpen_ball.eventually_mem hx).mono patch
  choose! Γ lc par using fun x hx => patch_parallel (c x hx) (around x hx)
  have data (x) (hx : x ∈ U) : Mode.ChartData B Γ x := by
    have dx := dom (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx))
    have sign : wedgeSign (B x) = 1 := (sol.sign_scaled i o hr ht dx).trans (ori.positiveSign _)
    refine ⟨?_,sign,fun j => ⟨(c x hx j).of_le (by norm_num),closed x hx j⟩⟩
    exact ⟨patch x hx,lc x hx,connection_regular ((isOpen_ball.eventually_mem hx).mono fun z hz =>
      ⟨patch z hz,lc z hz⟩),fun j => funext fun v => funext fun w =>
      patch_nijenhuis (c x hx) (around x hx) j v w,par x hx,
      fun j _ hy => covariant_quat (patch x hx) j (par x hx j) hy⟩
  let Ω := fun b => M.zoomField i o r t (M.projectedField A u b (X b))
  have high (x) (hx : x ∈ U) : ContDiffAt ℝ 5 (fun z => capSymbol (B z)) x :=
    (capSymbol_regular.of_le (by simp)).contDiffAt.comp x (reg.contDiffAt (isOpen_ball.mem_nhds hx))
  have sys (S : Set C2) (hk : IsCompact S) (sub : S ⊆ U) : WeakModeSystem S B Γ Ω := by
    have active : S ⊆ M.zoomDomain i o r t := sub.trans
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom))
    refine ⟨hk,fun x hx => Mode.ricciFlatAt ((isOpen_ball.eventually_mem (sub hx)).mono data),
      fun x hx => (high x (sub hx)).of_le (by norm_num),
      fun x hx => capSymbol_negative (patch x (sub hx)).unit,
      fun b => (rep b).local_projected sol h det hr ht hk active
        (fun x hx => (data x (sub hx)).closed),?_⟩
    intro b x hx
    unfold Ω
    rw [sol.zoom_projected hr ht (active hx),capSymbol_zero_iff]
    exact normalPart_orth (patch x (sub hx)).unit _
  have ord (b) : InteriorOrder 5 0 (1/2) (Ω b) := by
    intro d hd L
    obtain ⟨ρ,dρ,ρh⟩ := exists_between hd.2
    have inc := closedBall_subset_ball (x:=(0:C2)) ρh
    have sy := sys _ (isCompact_closedBall _ _) inc
    have src : RowSource 5 (closedBall 0 ρ) (fun z => capSymbol (B z)) (Ω b) := by
      intro j
      have cz : HasCompactSupport (0 : C2 → ℝ) := by
        apply HasCompactSupport.intro (isCompact_empty (X:=C2))
        intros; rfl
      refine ⟨0,chartOrder_smooth contDiff_const cz 5,cz,?_⟩
      intro x hx
      dsimp only
      rw [sy.homogeneous b x hx]
      rfl
    exact forced_order 4 (sy.closed b) sy.regular sy.elliptic
      (fun x hx => high x (inc hx)) src d ⟨hd.1,dρ⟩ L
  choose F sm ae using fun b => InteriorOrder.representative (n:=2) (ord b)
  have system := continuous_mode_system isOpen_ball sys (fun b => (ae b).symm)
    (fun b => (sm b).continuousOn)
  refine ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,reg,ord,F,system,sm,?_⟩
  intro b x hx
  obtain ⟨ρ,dρ,ρh⟩ := exists_between (mem_ball.mp hx)
  have inc := closedBall_subset_ball (x:=(0:C2)) ρh
  have s := system.system _ (isCompact_closedBall _ _) inc
  have inside : x ∈ interior (closedBall (0:C2) ρ) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (isOpen_ball.mem_nhds (mem_ball.mpr dρ)) ball_subset_closedBall)
  have regF (z) (hz : z ∈ closedBall (0:C2) ρ) :=
    (sm b).contDiffAt (isOpen_ball.mem_nhds (inc hz))
  exact ⟨(s.closed b).2.classical s.compact regF inside,s.kernel b Filter.EventuallyEq.rfl regF inside⟩

theorem prescribed_kernel_modes {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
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
          ∀ b side i, Integrable ((M u).fundamentalDensity A seq i b side) ∧
            (∫ z : ℂ, (M u).fundamentalDensity A seq i b side z) = relativePeriod a p u b i := by
  obtain ⟨d,r,K,L,H,hp,hd,rp,hk,hl,fam⟩ := prescribed_weak_modes hc hC
  refine ⟨d,r,K,L,H,hp,hd,rp,hk,hl,?_⟩
  intro R hR p band
  obtain ⟨s,N,P,atlas,info⟩ := fam R hR p band
  refine ⟨s,N,P,atlas,?_⟩
  intro z hz
  obtain ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,per⟩ := info z hz
  exact ⟨h,det,hn,sv,sa,sq,T,eq,stay,patches,cap,sol,cl,par,ori,ric,weak,
    sol.kernel_modes h det ori weak patches,per⟩

end Ricci5.Kummer.Forms.IndependentMarking
