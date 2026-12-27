import Ricci5.KummerOrbitModeHessian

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
variable {L : Field}
def gammaRate (Γ : C2 → Connection) (p a b c : C2) :=
  fderiv ℝ (fun z => Γ z b c) p a

def riemann (Γ : C2 → Connection) (p a b c : C2) :=
  gammaRate Γ p a b c - gammaRate Γ p b a c +
    Γ p a (Γ p b c) - Γ p b (Γ p a c)

def Twice (L : Field) (p : C2) :=
  ∀ v w, ContDiffAt ℝ 2 (fun z => L z v w) p

theorem Twice.reg (h : Twice L p) : RegularAt L p :=
  fun v w => (h v w).differentiableAt (by norm_num)

theorem gamma_diff (h : ParallelQuaternionPatch B Γ p) (v w : C2) :
    DifferentiableAt ℝ (fun z => Γ z v w) p :=
  ((h.regularConnection.clm_apply (contDiffAt_const (c:=v))).clm_apply
    (contDiffAt_const (c:=w))).differentiableAt (by norm_num)

theorem gamma_symm (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z) (a b c : C2) :
    gammaRate Γ p a b c = gammaRate Γ p a c b := by
  have e : (fun z => Γ z b c) =ᶠ[𝓝 p] fun z => Γ z c b :=
    h.mono fun _ hz => hz.levi.torsion b c
  rw [gammaRate,gammaRate,e.fderiv_eq]

theorem bianchi (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z) (a b c : C2) :
    riemann Γ p a b c + riemann Γ p b c a + riemann Γ p c a b = 0 := by
  have t := h.self_of_nhds.levi.torsion
  unfold riemann
  rw [gamma_symm h a b c,gamma_symm h b c a,gamma_symm h c a b,t b c,t a c,t a b]
  abel

theorem moving_diff (h : RegularAt L p) {v : C2 → C2}
    (d : DifferentiableAt ℝ v p) (w : C2) : DifferentiableAt ℝ (fun z => L z (v z) w) p := by
  let l := fun z => ((L z).flip w).toContinuousLinearMap
  have hl : DifferentiableAt ℝ l p := dual_reg (fun b => h b w)
  exact hl.clm_apply d

theorem nabla_expand (h : ParallelQuaternionPatch B Γ p) (r : Twice L p) (a b c d : C2) :
    fderiv ℝ (fun z => nabla Γ L z b c d) p a =
      fderiv ℝ (fderiv ℝ (fun z => L z c d)) p a b -
      (QuatCalc.rate L p a (Γ p b c) d + L p (gammaRate Γ p a b c) d) -
      (QuatCalc.rate L p a c (Γ p b d) + L p c (gammaRate Γ p a b d)) := by
  have t := ((r c d).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have e := DFunLike.congr_fun (t.hasFDerivAt.clm_apply (hasFDerivAt_const b p)).fderiv a
  have f : RegularAt (fun z => (L z).flip) p := fun v w => r.reg w v
  have d1 := moving_diff r.reg (gamma_diff h b c) d
  have d2 := moving_diff f (gamma_diff h b d) c
  have t1 : DifferentiableAt ℝ (fun z => QuatCalc.rate L z b c d) p :=
    t.clm_apply (differentiableAt_const b)
  have mr : fderiv ℝ (fun z => L z c (Γ z b d)) p a =
      QuatCalc.rate L p a c (Γ p b d) + L p c (gammaRate Γ p a b d) :=
    moving_rate f (gamma_diff h b d) a c
  change DifferentiableAt ℝ (fun z => L z c (Γ z b d)) p at d2
  unfold nabla
  rw [fderiv_fun_sub (t1.fun_sub d1) d2,fderiv_fun_sub t1 d1,
    _root_.sub_apply,_root_.sub_apply,moving_rate r.reg (gamma_diff h b c),mr]
  unfold gammaRate QuatCalc.rate
  rw [e]
  simp

theorem second_commutator (h : ParallelQuaternionPatch B Γ p) (r : Twice L p) (a b c d : C2) :
    second Γ L p a b c d - second Γ L p b a c d =
      -(L p (riemann Γ p a b c) d + L p c (riemann Γ p a b d)) := by
  rw [second,second,nabla_expand h r,nabla_expand h r,h.levi.torsion b a,
    ((r c d).isSymmSndFDerivAt (by norm_num)).eq a b]
  simp only [nabla,riemann,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply]
  ring

theorem metric_twice (h : QuaternionPatch B p) : Twice (patchMetric B) p :=
  fun v w => (h.regular v w).of_le (by norm_num)

theorem fundamental_twice (h : QuaternionPatch B p) (j : Fin 3) :
    Twice (twist (patchOp B j) (patchMetric B)) p := by
  intro v w
  exact ((h.flat_regular.clm_apply (h.operators j v)).clm_apply
    (contDiffAt_const (c:=w))).of_le (by norm_num)

theorem metric_parallel (h : ParallelQuaternionPatch B Γ p) (a b c : C2) :
    nabla Γ (patchMetric B) p a b c = 0 := by
  rw [nabla,h.levi.compatible];ring

theorem parallel_curvature (h : ParallelQuaternionPatch B Γ p) (r : Twice L p)
    (par : ∀ᶠ z in 𝓝 p, ∀ a b c, nabla Γ L z a b c = 0) (a b c d : C2) :
    L p (riemann Γ p a b c) d + L p c (riemann Γ p a b d) = 0 := by
  have sec (x y) : second Γ L p x y c d = 0 := by
    have e : (fun z => nabla Γ L z y c d) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
      par.mono fun _ hz => hz y c d
    simp only [second,e.fderiv_eq,fderiv_const_apply,_root_.zero_apply,par.self_of_nhds,sub_zero]
  have e := second_commutator h r a b c d
  rw [sec,sec,sub_self] at e
  exact neg_eq_zero.mp e.symm

def block (B : C2 → ChartTriple) (Γ : C2 → Connection) (p a b v w : C2) :=
  patchMetric B p (riemann Γ p a b w) v

theorem block_skew (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z) (a b v w : C2) :
    block B Γ p a b v w = -block B Γ p a b w v := by
  have s := h.self_of_nhds
  have e := parallel_curvature s (metric_twice s.toQuaternionPatch)
    (h.mono fun _ hz => metric_parallel hz) a b w v
  unfold block
  exact eq_neg_of_add_eq_zero_left (by
    rw [show patchMetric B p (riemann Γ p a b v) w = patchMetric B p w (riemann Γ p a b v)
      from s.symmetric _ _];exact e)

theorem block_rotate (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z)
    (a b : C2) (j : Fin 3) (v w : C2) :
    block B Γ p a b (patchOp B j p v) w = block B Γ p a b (patchOp B j p w) v := by
  have s := h.self_of_nhds
  have par : ∀ᶠ z in 𝓝 p, ∀ x y z', nabla Γ (twist (patchOp B j) (patchMetric B)) z x y z' = 0 := by
    filter_upwards [h] with q hq
    intro x y z
    rw [nabla_twist (I:=patchOp B j) (metric_twice hq.toQuaternionPatch).reg
      (fun v => (hq.operators j v).differentiableAt (by simp)) (hq.parallel j),metric_parallel hq]
  have e := parallel_curvature s (fundamental_twice s.toQuaternionPatch j) par a b v w
  let R := riemann Γ p a b
  let I := patchOp B j p
  let g := patchMetric B p
  change g (I (R v)) w + g (I v) (R w) = 0 at e
  have sk : g (I (R v)) w = -g (I w) (R v) := by
    unfold g I
    rw [s.fund,s.fund]
    exact twoEvaluation_skew _ _ _
  change g (R w) (I v) = g (R v) (I w)
  have sy (x y) : g x y = g y x := s.symmetric _ _
  rw [sy (R w),sy (R v)]
  linarith only [e,sk]

def curvatureMatrix (B : C2 → ChartTriple) (Γ : C2 → Connection) (p : C2)
    (E : Fin 4 → C2) : Curv := fun i j k l => block B Γ p (E k) (E l) (E i) (E j)

theorem block_negative (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z) (x a b : C2) :
    ∃ u, entries (axes B p x) (block B Γ p a b) = quaternionMatrix u :=
  negative_entries h.self_of_nhds.toQuaternionPatch x _ (block_skew h a b)
    (fun _ _ => map_neg _ _) (block_rotate h a b)

theorem curvature_symmetry {R : Curv}
    (s : ∀ i j k l, R i j k l = -R j i k l)
    (t : ∀ i j k l, R i j k l = -R i j l k)
    (b : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0) : pairSymm R := by
  intro i j k l
  have a := b j i k l
  have d := b k l i j
  have e := b l k i j
  rw [s j i,t j k l,s j l] at a
  rw [s k i,t i k j,s k j,t j k l] at d
  rw [s l k,s l i,t l j k] at e
  linarith only [a,d,e,b i j k l]

theorem curvature_identities (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z)
    (E : Fin 4 → C2) :
    let R := curvatureMatrix B Γ p E
    pairSymm R ∧ (∀ i j k l, R j i k l = -R i j k l) ∧ ∀ i, closed (R i) := by
  intro R
  have s (i j k l) : R i j k l = -R j i k l := block_skew h _ _ _ _
  have t (i j k l) : R i j k l = -R i j l k := by
    have e (a b c) : riemann Γ p a b c = -riemann Γ p b a c := by unfold riemann;abel
    unfold R curvatureMatrix block
    rw [e,map_neg,LinearMap.neg_apply]
  have b (i j k l) : R i j k l + R i k l j + R i l j k = 0 := by
    unfold R curvatureMatrix block
    rw [←LinearMap.add_apply,←map_add,←LinearMap.add_apply,←map_add,
      bianchi h,map_zero,LinearMap.zero_apply]
  refine ⟨curvature_symmetry s t b,fun _ _ _ _ => s _ _ _ _,?_⟩
  intro i j k l
  have e := b i j l k
  rw [t i l k j,t i k j l] at e
  linarith only [e]

theorem curvature_negative (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z)
    (x : C2) (i j : Fin 4) :
    ∃ u, curvatureMatrix B Γ p (axes B p x) i j = quaternionMatrix u := by
  let E := axes B p x
  obtain ⟨u,e⟩ := block_negative h x (E i) (E j)
  refine ⟨u,?_⟩
  rw [←e]
  funext k l
  exact (curvature_identities h E).1 i j k l

theorem curvature_ricci_flat (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z)
    (x : C2) : FlatRicci (curvatureMatrix B Γ p (axes B p x)) := by
  obtain ⟨s,t,b⟩ := curvature_identities h (axes B p x)
  refine ⟨s,t,?_⟩
  intro i j
  simp_rw [t i _ _ j]
  rw [Finset.sum_neg_distrib,closed_coclosed (b i) (curvature_negative h x i) j,neg_zero]

theorem curvature_commutes (h : ∀ᶠ z in 𝓝 p, ParallelQuaternionPatch B Γ z)
    (x : C2) (m : Fin 3) (i j : Fin 4) :
    let R := curvatureMatrix B Γ p (axes B p x)
    R i j * generator m = generator m * R i j := by
  intro R
  obtain ⟨u,e⟩ := curvature_negative h x i j
  unfold R
  rw [e]
  exact right_commutes _ _

end Mode
end Ricci5.Kummer.Forms.IndependentMarking
