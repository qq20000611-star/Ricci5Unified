import Ricci5.KummerOrbitJointComparison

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
local instance instEHChartTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

structure EHChart {c C : ℝ} (a : ModeConstants c C) (ε : ℝ) where
  g : GluingChart a ε
  b : Tip
  side : Bool
  cap : g.z.i = .cap b side
  size : 2 * radiusAt g.z.a g.z.y ^ 2 < relativeFloor c * g.z.a

variable {c C ε : ℝ} {a : ModeConstants c C} {u : Labels}

def EHChart.model (i : EHChart a ε) (u : Labels) (hu : u ∈ a.ball) :=
  i.g.z.reframe (i.g.atlas.trans (i.g.s u).atlas.symm) (i.g.s u).realises (i.g.s u).det
    (i.g.s u).normed (by rw [i.g.za];exact i.g.family.band u hu)

theorem EHChart.in_core (i : EHChart a ε) (hu : u ∈ a.ball) :
    (i.model u hu).InCore i.b i.side :=
  (i.model u hu).in_core_of_small i.cap ((i.g.s u).shell i.b) i.size

def EHChart.alpha (i : EHChart a ε) := i.g.z.site.alphaRead i.g.s i.b
def EHChart.omega (i : EHChart a ε) := i.g.z.site.omega i.g.s i.b
def EHChart.error (i : EHChart a ε) := i.alpha - i.omega
def EHChart.amount (i : EHChart a ε) := i.g.square

theorem EHChart.alpha_eq (i : EHChart a ε) (hu : u ∈ a.ball) :
    EqOn (i.alpha u) ((i.model u hu).coreForm i.b) modeBall := by
  intro x hx
  rw [alpha,ModeSite.alphaRead,i.g.z.site.cap_comparison ((i.g.s u).shell i.b) (c:=i.b)
    (j:=i.side) i.cap hx,ite_eq_left rfl]
  change _ = zoomTest ((i.g.s u).M.comparisonTest i.b) i.g.z.i i.g.z.o i.g.z.r i.g.z.t x
  simp only [zoomTest,comparisonTest,i.cap,fixedTest,ite_true]
  rfl

theorem EHChart.alpha_system (i : EHChart a ε) (hu : u ∈ a.ball) (x : C2) (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (i.alpha u) x ∧ extDeriv (i.alpha u) x = 0 ∧
      WedgeNormal (i.g.raw u x) (i.alpha u x) := by
  obtain ⟨reg,cl,eq⟩ := (i.in_core hu).reg x hx
  have e := (i.alpha_eq hu).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)
  refine ⟨reg.congr_of_eventuallyEq e,?_,?_⟩
  · rw [extDeriv,e.fderiv_eq (𝕜:=ℝ)]
    exact cl
  rw [e.self_of_nhds]
  exact eq

theorem EHChart.omega_system (i : EHChart a ε) (hu : u ∈ a.ball) :
    FlatSystem 0 modeBall (i.omega u) ∧ ∀ x ∈ modeBall, WedgeNormal (i.g.frame u x) (i.omega u x) := by
  obtain ⟨h,k⟩ := i.g.ctrl.joint.normal i.g.ctrl.active i.b u hu
  exact ⟨h,fun x hx => (capSymbol_zero_iff _ _).mp (k x hx)⟩

theorem EHChart.error_closed (i : EHChart a ε) (hu : u ∈ a.ball) :
    FlatSystem 0 modeBall (i.error u) := by
  intro x hx
  obtain ⟨p,h,_⟩ := i.alpha_system hu x hx
  obtain ⟨q,k,_⟩ := (i.omega_system hu).1 x hx
  have ps : Mode.ClosedTwoAt (i.alpha u) x := ⟨p.of_le (by simp),h⟩
  have qs : Mode.ClosedTwoAt (i.omega u) x := ⟨q.of_le (by simp),k⟩
  exact ⟨p.sub q,(ps.sub qs).2,fderiv_const_apply _⟩

theorem EHChart.error_regular (i : EHChart a ε) (hu : u ∈ a.ball) {x} (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (uncurry (fun t => i.error t ∘ modeContraction)) (u,x) := by
  have k := (i.g.comparison_regular i.cap hu (modeContraction_self hx)).comp
    (f:=fun t : Labels × C2 => (t.1,modeContraction t.2)) (u,x)
    (contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd))
  exact k.sub ((i.g.mode i.b).omega_regular u hu x hx)

theorem EHChart.model_formula (i : EHChart a ε) (hu : u ∈ a.ball) :
    let w := i.model u hu
    w.site = i.g.z.site ∧ w.FramedModel i.b ∧ w.bare = i.g.raw u ∧
      EqOn (i.alpha u) (w.coreForm i.b) modeBall :=
  ⟨rfl,(i.in_core hu).framed,rfl,i.alpha_eq hu⟩


theorem EHChart.error_mass (i : EHChart a ε) {l : List ModeIncrement}
    (grid : ModeGrid a.ball l u) :
    DiskMassBound (1/8) (modeDelta l i.error u)
      (2 / (1/64:ℝ)^4 * (a.O l.length + a.N l.length)^2) := by
  have k := (i.g.ctrl.comparison.disk_fields i.g.ctrl.reg isOpen_ball i.b).2.2.1
  have m := k.delta (i.g.z.cap_width i.cap) (by norm_num) isOpen_ball (convex_ball _ _)
    (show (1:ℝ)/8 < 1/4 by norm_num) grid
  have e : (fun x => modeDelta l (fun v => i.error v x) u) = modeDelta l i.error u :=
    funext fun x => (modeDelta_at_point i.error l u x).symm
  rw [← e]
  apply m.mono
  rw [←i.g.za]
  have p := i.g.z.ha
  have r := radius_lower p i.g.z.y
  have rp := p.trans_le r
  have n := add_nonneg (a.op l.length) (a.np l.length)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le r 2) n

theorem EHChart.omega_mass (i : EHChart a ε) {l : List ModeIncrement}
    (grid : ModeGrid a.ball l u) :
    DiskMassBound (1/8) (modeDelta l (fun v => i.amount • i.omega v) u) (a.W l.length) :=
  (i.g.ctrl.mass i.b).1.scale_mass a.wp
    (mul_nonneg i.g.square_pos.le (normalWeight_pos _ _).le)
    (i.g.z.weight_mode_le i.g.le_one i.b) grid

theorem EHChart.scaled_system (i : EHChart a ε) (hu : u ∈ a.ball) :
    FlatSystem 0 modeBall (i.amount • i.omega u) ∧
      ∀ x ∈ modeBall, WedgeNormal (i.g.frame u x) ((i.amount • i.omega u) x) := by
  obtain ⟨cl,normal⟩ := i.omega_system hu
  constructor
  · intro x hx
    obtain ⟨s,h,_⟩ := cl x hx
    have q : Mode.ClosedTwoAt (i.omega u) x := ⟨s.of_le (by simp),h⟩
    exact ⟨s.const_smul i.amount,(q.smul i.amount).2,fderiv_const_apply _⟩
  intro x hx
  apply (capSymbol_zero_iff _ _).mp
  rw [Pi.smul_apply,map_smul,(capSymbol_zero_iff _ _).mpr (normal x hx),smul_zero]

theorem EHChart.raw_region (a : ModeConstants c C) (ε : ℝ) (hc : 0 < c) :
    ∃ G : ℝ, ∀ (i : EHChart a ε) u, u ∈ a.ball → ∀ x ∈ modeBall,
      i.g.raw u x ∈ unitRegion G := by
  obtain ⟨G,_,bd⟩ := ScaleChart.raw_bounds (D:=shiftFactor c C) (relativeFloor_pos hc) 0
  exact ⟨G,fun i u hu x hx => (i.in_core hu).region hx
    (bd (i.model u hu) x hx [] (by simp [Short]) le_rfl)⟩

theorem EHChart.frame_full_region (i : EHChart a ε) (hu : u ∈ a.ball)
    {x} (hx : x ∈ modeBall) : i.g.frame u x ∈ unitRegion (a.Q 0) := by
  let t := i.g.z.site
  apply gram_region t.i ((i.g.s u).sol.local_gram t.i t.o t.hr t.ht (i.g.ctrl.active u hu hx))
  have bd (j) : ‖i.g.frame u x j‖ ≤ a.Q 0 := by
    simpa only [GluingChart.frame,norm_iteratedFDeriv_zero] using (i.g.ctrl.frame u hu x hx 0).1 j
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (bd 0))).mpr bd

end Ricci5.Kummer.Forms.IndependentMarking
