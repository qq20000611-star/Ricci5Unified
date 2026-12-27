import Ricci5.KummerOrbitRoughMultiplier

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

set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def RoughRows (n : ℕ) (S : Set C2) (P : C2 → CoupledRows) :=
  ∀ (Y : ChartTriple) (j : Fin 3 × Fin 3), ∃ f, ChartOrder n f ∧ HasCompactSupport f ∧
    EqOn f (fun x => P x Y j.1 j.2) S

section
variable {ι : Type} [Fintype ι] {n : ℕ} {i : Fin 4} {a f g : ι → C2 → ℝ}

theorem rough_differentiate_rows (hf : ∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k))
    (dg : ∀ k, ChartWeakDerivative (f k) (tangentBasis i) (g k))
    (ha : ∀ k, ContDiff ℝ 3 (a k) ∧ HasCompactSupport (a k) ∧ ChartOrder (n+1) (a k))
    (h : ChartOrder (n+1) (fun x => ∑ k, a k x * f k x)) :
    ChartOrder n (fun x => ∑ k, a k x * g k x) := by
  let v := tangentBasis i
  have d := ChartWeakDerivative.sum (f:=fun k => a k * f k)
    (g:=fun k => chartProductDir (a k) (f k) (g k) v)
    (fun k => ((ha k).1.continuous.memLp_top_of_hasCompactSupport
      (ha k).2.1 windowHaar).mul (hf k).1.mem)
    (fun k => (dg k).mul_c1 (hf k).1.mem (hf k).2
      ((ha k).1.of_le (by norm_num)) (ha k).2.1)
  have hd := h.derivative (i:=i) d
  have low (k) : ChartOrder n (jetKernelDir (a k) v * f k) :=
    (hf k).1.mul_two ((ha k).2.2.derivative (i:=i)
      (chart_weak_cOne ((ha k).1.of_le (by norm_num)) (ha k).2.1 v)) (hf k).2
      ((ha k).2.1.fderiv_apply ℝ v) (((ha k).1.fderiv_right (m:=2) (by norm_num)).clm_apply contDiff_const)
  have z := hd.add ((chartOrder_sum low).scale (-1))
  apply z.congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,chartProductDir,jetKernelDir,Finset.sum_add_distrib]
  ring

end
section
variable {ι : Type} [Fintype ι] {n : ℕ} {i : Fin 4} {f g : ι → C2 → ℝ}
  {U : C2 → ChartTriple} {P : C2 → CoupledRows} {S T : Set C2}

theorem TripleSource.rough_step (b : ι → ChartTriple) (src : TripleSource (n+1) T P U)
    (reg : ∀ x ∈ T, ContDiffAt ℝ 3 P x) (high : RoughRows (n+1) T P)
    (hf : ∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k))
    (dg : ∀ k, ChartWeakDerivative (f k) (tangentBasis i) (g k))
    (eq : EqOn (assembleTriple b f) U S) (st : S ⊆ T)
    {χ : C2 → ℝ} (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (sup : tsupport χ ⊆ S) {V : Set C2} (one : ∀ x ∈ V, χ x = 1) :
    TripleSource n V P (assembleTriple b g) := by
  intro j
  obtain ⟨u,hu,_,eu⟩ := src j
  let a (k : ι) := χ * (fun x => P x (b k) j.1 j.2)
  have ha (k) : ContDiff ℝ 3 (a k) ∧ HasCompactSupport (a k) := by
    refine ⟨contDiff_iff_contDiffAt.mpr ?_,cp.mul_right⟩
    intro x
    by_cases hx : x ∈ S
    · exact (sm.contDiffAt.of_le (by simp)).mul
        (((ContinuousLinearMap.proj j.2 : Period →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj j.1 : (Fin 3 → Period) →L[ℝ] Period)).contDiff.contDiffAt.comp x
          ((reg x (st hx)).clm_apply (contDiffAt_const (c:=b k))))
    · have inc : tsupport (a k) ⊆ S := tsupport_mul_subset_left.trans sup
      exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@inc x) hx))
  have expand (q : ι → C2 → ℝ) (x) :
      ∑ k, a k x * q k x = χ x * P x (assembleTriple b q x) j.1 j.2 := by
    simp only [assembleTriple,a,Pi.mul_apply,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hf' : ChartOrder (n+1) (fun x => ∑ k, a k x * f k x) := by
    apply (hu.mul_smooth sm cp).congr_ae
    filter_upwards with x
    rw [expand,Pi.mul_apply]
    by_cases hx : x ∈ S
    · rw [eq hx,eu (st hx)]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@sup x) hx),zero_mul,zero_mul]
  have ext (k) : ChartOrder (n+1) (a k) := by
    obtain ⟨w,hw,_,ew⟩ := high (b k) j
    apply (hw.mul_smooth sm cp).congr_ae
    filter_upwards with x
    simp only [a,Pi.mul_apply]
    by_cases hx : x ∈ S
    · rw [ew (st hx)]
    · rw [image_eq_zero_of_notMem_tsupport (mt (@sup x) hx),zero_mul,zero_mul]
  refine ⟨_,rough_differentiate_rows hf dg (fun k => ⟨(ha k).1,(ha k).2,ext k⟩) hf',?_,?_⟩
  · apply HasCompactSupport.intro cp.isCompact
    intro x hx
    rw [expand,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  · intro x hx
    dsimp only
    rw [expand,one x hx,one_mul]


end

variable {o : C2} {ρ : ℝ} {P : C2 → CoupledRows} {U : C2 → ChartTriple}

theorem rough_order (n : ℕ) (hw : ∀ j, WeakPatch (closedBall o ρ) (fun x => U x j))
    (reg : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 3 P x)
    (ell : ∀ x ∈ closedBall o ρ, coupledNegative (P x))
    (high : RoughRows (n+1) (closedBall o ρ) P)
    (src : TripleSource (n+1) (closedBall o ρ) P U) :
    TripleOrder (n+1) o ρ U := by
  induction n generalizing ρ U with
  | zero => exact tripleOrder_iff.mpr (triple_order_one hw (fun x hx => (reg x hx).of_le (by norm_num)) ell src)
  | succ n ih =>
    have low : RoughRows (n+1) (closedBall o ρ) P := by
      intro Y j
      obtain ⟨f,hf,cf,ef⟩ := high Y j
      exact ⟨f,hf.previous,cf,ef⟩
    have prev : TripleSource (n+1) (closedBall o ρ) P U := by
      intro j
      obtain ⟨u,hu,e⟩ := src j
      exact ⟨u,hu.previous,e⟩
    have old := ih hw reg ell low prev
    intro r hr L
    obtain ⟨R,rR,Rρ⟩ := exists_between hr.2
    obtain ⟨s,rs,sR⟩ := exists_between rR
    obtain ⟨t,Rt,tρ⟩ := exists_between Rρ
    have inc : closedBall o R ⊆ closedBall o t := closedBall_subset_closedBall Rt.le
    have sub : closedBall o t ⊆ closedBall o ρ := closedBall_subset_closedBall tρ.le
    let _ := two_finite
    let b := Module.finBasis ℝ ChartTriple
    obtain ⟨f,hf,eq⟩ := old.components ⟨hr.1.trans (rR.trans Rt),tρ⟩ b
    let χ : ContDiffBump o := ⟨r,s,hr.1,rs⟩
    let η : ContDiffBump o := ⟨R,t,hr.1.trans rR,Rt⟩
    have sc : tsupport (χ : C2 → ℝ) ⊆ closedBall o s := χ.tsupport_eq.subset
    have se : tsupport (η : C2 → ℝ) ⊆ closedBall o t := η.tsupport_eq.subset
    have cc : HasCompactSupport (χ : C2 → ℝ) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sc
    have ce : HasCompactSupport (η : C2 → ℝ) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) se
    refine ⟨(χ : C2 → ℝ)*(fun x => L (assembleTriple b f x)),?_,cc.mul_right,?_⟩
    · apply cutoff_order_step (assembleTriple_order b (fun k => (hf k).1) L) χ.contDiff cc
      intro i
      have ex (k) : ∃ g, ChartWeakDerivative (f k) (tangentBasis i) g := by
        have h := (hf k).1
        rw [ChartOrder] at h
        obtain ⟨g,d,_⟩ := h.2 i
        exact ⟨g,d⟩
      choose g dg using ex
      obtain ⟨d,m⟩ := assembleTriple_derivative b (fun k => (hf k).1.mem) dg
      have patch (j : Fin 3) : WeakPatch (closedBall o R) (fun x => assembleTriple b g x j) := by
        have dj : FieldDerivative (fun x => assembleTriple b f x j) (tangentBasis i)
            (fun x => assembleTriple b g x j) := fun L => d (L.comp (ContinuousLinearMap.proj j))
        exact dj.patch (memLp_pi_iff.mp m j) (isCompact_closedBall o R) (inc.trans sub)
          (fun _ hx => congrFun (eq (inc hx)) j) (hw j).2
      have source := src.rough_step b reg high hf dg eq sub η.contDiff ce se
        (V:=closedBall o R) (fun _ hx => η.one_of_mem_closedBall hx)
      have rest : RoughRows (n+1) (closedBall o R) P := by
        intro Y j
        obtain ⟨f,hf,cf,ef⟩ := low Y j
        exact ⟨f,hf,cf,ef.mono (inc.trans sub)⟩
      have gain := ih patch (fun x hx => reg x (sub (inc hx)))
        (fun x hx => ell x (sub (inc hx))) rest source
      obtain ⟨h,hh,_,eh⟩ := gain s ⟨hr.1.trans rs,sR⟩ L
      exact ⟨_,h,d L,hh,eh.mono sc⟩
    · intro x hx
      dsimp only [Pi.mul_apply]
      rw [χ.one_of_mem_closedBall hx,one_mul,eq (inc (closedBall_subset_closedBall rR.le hx))]

end Ricci5.Kummer.Forms.IndependentMarking
