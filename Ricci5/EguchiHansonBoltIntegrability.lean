import Ricci5.EguchiHansonBoltDerivatives

/-! Integrability of all four Euler partials for the cutoff flux.
Compact support is provided by the cutoff in the original radius. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm
variable {a S : ℝ}

open Ricci5.Kummer.Radial

variable {V W : VField} {Z : ℕ → VField}

def cutLift (a : ℝ) (n : ℕ) (W : VField) (z : Space4) :=
  cut2 n (normalR a (z 0)) • W z

theorem cutLift_diff (a : ℝ) (n : ℕ) (h : ∀ k, ContDiff ℝ 1 (fun z => W z k)) (k : Fin 4) :
    ContDiff ℝ 1 (fun z => cutLift a n W z k) := by
  have d : ContDiff ℝ 1 cutoff := cutoff_smooth.of_le
    (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤))
  simp only [cutLift,Pi.smul_apply,smul_eq_mul]
  apply ContDiff.mul _ (h k)
  unfold cut2 normalR
  fun_prop

theorem cutLift_agrees (hf : ∀ n x, Z n x=cut2 n (x 0) • V x) (n : ℕ) (e : AgreesOnBox a V W) :
    AgreesOnBox a (Z n) (cutLift a n W) := by
  intro y m
  rw [hf,e y m,cutLift]
  change cut2 n y.1 • W (normalPoint a y)=cut2 n (normalR a (normalS a y.1)) • W (normalPoint a y)
  rw [normalR_S m.1.le]

theorem cut_grad_far (a : ℝ) (hf : ∀ n x, Z n x=cut2 n (x 0) • V x) (n : ℕ) (p : Fin 4) {y : EulerShell}
    (hy : 2*(n+1:ℝ)<y.1) : boxGrad a (Z n) p y=0 := by
  have m : (coords y)∈{z : Space4 | 2*(n+1:ℝ)<z 0} := hy
  have e : (fun z => densitized a (Z n) z p)=ᶠ[𝓝 (coords y)] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds m] with z hz
    have r : cut2 n (z 0)=0 := by
      rw [cut2,cutoff_outer ((le_div_iff₀ (by positivity)).mpr (le_of_lt hz))]
      norm_num
    simp only [densitized,hf,r,zero_smul,Matrix.mulVec_zero,Pi.zero_apply]
  rw [boxGrad,partial_germ_eq e,partialDeriv_const]

theorem cut_grad_mem (ha : 0<a) (hf : ∀ n x, Z n x=cut2 n (x 0) • V x)
    (h : ∀ n, ∀ y∈regularBox a, VD (Z n) (coords y))
    (e : AgreesOnBox a V W) (d : ∀ k, ContDiff ℝ 1 (fun z => W z k))
    (n : ℕ) (p : Fin 4) : IntegrableOn (boxGrad a (Z n) p) (regularBox a) := by
  let S : ℝ := 2*(n+1:ℝ)+1
  have s : 0<S := by unfold S; positivity
  have ht : 2*(n+1:ℝ)<normalR a S := by
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
    unfold normalR S
    nlinarith
  let Wn := cutLift a n W
  let f := fun z => smoothFlux a Wn z p
  have c : ContDiff ℝ 1 f := smoothFlux_diff ha (cutLift_diff a n d) p
  have g : Continuous (partialDeriv f p) :=
    (c.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have i : IntegrableOn (boxGrad a (Z n) p) (boltLayer a S) := by
    refine layer_bound (L:=partialDeriv f p) s (g.comp coords_cont).continuousOn ?_
    intro y m
    have my : y∈regularBox a := ⟨m.1.1,m.2⟩
    exact scaled_derivative ha my (h n y my) (cutLift_agrees hf n e)
      (cutLift_diff a n d) p
  have ms : MeasurableSet (boltLayer a S) := (isOpen_Ioo.prod
    (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))).measurableSet
  refine ((integrable_indicator_iff ms).mpr i).integrableOn.congr_fun ?_ (open_box a).measurableSet
  intro y my
  by_cases ly : y.1<normalR a S
  · exact indicator_of_mem (show y∈boltLayer a S from ⟨⟨my.1,ly⟩,my.2⟩) _
  · have z : y∉boltLayer a S := fun m => ly m.1.2
    rw [indicator_of_notMem z,cut_grad_far a hf n p (ht.trans_le (le_of_not_gt ly))]

end Ricci5.EguchiHanson.AngularForms.FrameJet
