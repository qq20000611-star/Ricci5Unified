import Ricci5.KummerOrbitCoupledGain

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

def TripleOrder (n : ℕ) (o : C2) (ρ : ℝ) (U : C2 → ChartTriple) :=
  ∀ r ∈ Ioo (0:ℝ) ρ, ∀ L : ChartTriple →L[ℝ] ℝ,
    ∃ f : C2 → ℝ, ChartOrder n f ∧ HasCompactSupport f ∧
      EqOn f (fun x => L (U x)) (closedBall o r)

theorem tripleOrder_iff {n : ℕ} {o : C2} {ρ : ℝ} {U : C2 → ChartTriple} :
    TripleOrder n o ρ U ↔ ∀ j, InteriorOrder n o ρ (fun x => U x j) := by
  constructor
  · intro h j r hr L
    exact h r hr (L.comp (ContinuousLinearMap.proj j))
  intro h r hr L
  choose f e using fun j => h j r hr (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => Two) j))
  refine ⟨fun x => ∑ j, f j x,chartOrder_sum (fun j => (e j).1),?_,?_⟩
  · simp only [Fin.sum_univ_three]
    exact (((e 0).2.1.add (e 1).2.1).add (e 2).2.1)
  · intro x hx
    exact (Finset.sum_congr rfl (fun j _ => (e j).2.2 hx)).trans (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin 3 => Two) L (U x))

def TripleDerivative (F : C2 → ChartTriple) (v : C2) (W : C2 → ChartTriple) : Prop :=
  ∀ L : ChartTriple →L[ℝ] ℝ, ChartWeakDerivative (fun x => L (F x)) v (fun x => L (W x))

variable {n : ℕ} {v : C2}

variable {ι : Type} [Fintype ι] {f g : ι → C2 → ℝ}

def assembleTriple (b : ι → ChartTriple) (f : ι → C2 → ℝ) (x : C2) : ChartTriple :=
  ∑ k, f k x • b k

theorem assembleTriple_derivative (b : ι → ChartTriple) (hf : ∀ k, MemLp (f k) 2 windowHaar)
    (dg : ∀ k, ChartWeakDerivative (f k) v (g k)) :
    TripleDerivative (assembleTriple b f) v (assembleTriple b g) ∧
    MemLp (assembleTriple b g) 2 windowHaar := by
  constructor
  · intro L
    simp only [assembleTriple,map_sum,map_smul,smul_eq_mul,mul_comm _ (L _)]
    exact ChartWeakDerivative.sum (fun k => (hf k).const_mul (L (b k)))
      (fun k => (dg k).scale (L (b k)))
  · refine memLp_finsetSum Finset.univ (f:=fun k x => g k x • b k) ?_
    intro k _
    let A := ContinuousLinearMap.toSpanSingleton ℝ (b k)
    exact A.lipschitzWith.comp_memLp (map_zero A) (dg k).1

theorem assembleTriple_order (b : ι → ChartTriple) (hf : ∀ k, ChartOrder n (f k))
    (L : ChartTriple →L[ℝ] ℝ) : ChartOrder n (fun x => L (assembleTriple b f x)) := by
  simp only [assembleTriple,map_sum,map_smul,smul_eq_mul,mul_comm _ (L _)]
  exact chartOrder_sum fun k => (hf k).scale (L (b k))

theorem TripleOrder.components {o : C2} {r ρ : ℝ} {U : C2 → ChartTriple}
    (h : TripleOrder n o ρ U) (hr : r ∈ Ioo (0:ℝ) ρ) (b : Module.Basis ι ℝ ChartTriple) :
    ∃ f : ι → C2 → ℝ, (∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k)) ∧
      EqOn (assembleTriple b f) U (closedBall o r) := by
  let _ := two_finite
  choose f e using fun k => h r hr (b.coord k).toContinuousLinearMap
  refine ⟨f,fun k => ⟨(e k).1,(e k).2.1⟩,fun x hx => ?_⟩
  exact (Finset.sum_congr rfl (fun k _ => congrArg (fun t : ℝ => t • b k)
    ((e k).2.2 hx))).trans (b.sum_repr (U x))


section
variable {ι : Type} [Fintype ι] {n : ℕ} {i : Fin 4} {f g : ι → C2 → ℝ}
  {U : C2 → ChartTriple} {P : C2 → CoupledRows} {S T : Set C2}

theorem TripleSource.step (b : ι → ChartTriple) (src : TripleSource (n+1) T P U)
    (reg : ∀ x ∈ T, ContDiffAt ℝ (n+1 : ℕ) P x)
    (hf : ∀ k, ChartOrder n (f k) ∧ HasCompactSupport (f k))
    (dg : ∀ k, ChartWeakDerivative (f k) (tangentBasis i) (g k))
    (eq : EqOn (assembleTriple b f) U S) (st : S ⊆ T)
    {χ : C2 → ℝ} (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (sup : tsupport χ ⊆ S) {V : Set C2} (one : ∀ x ∈ V, χ x = 1) :
    TripleSource n V P (assembleTriple b g) := by
  intro j
  obtain ⟨u,hu,_,eu⟩ := src j
  let a (k : ι) := χ * (fun x => P x (b k) j.1 j.2)
  have ha (k) : ContDiff ℝ (n+1 : ℕ) (a k) ∧ HasCompactSupport (a k) := by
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
  refine ⟨_,differentiate_rows hf dg ha hf',?_,?_⟩
  · apply HasCompactSupport.intro cp.isCompact
    intro x hx
    rw [expand,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  · intro x hx
    dsimp only
    rw [expand,one x hx,one_mul]


end

variable {o : C2} {ρ : ℝ} {P : C2 → CoupledRows} {U : C2 → ChartTriple}

theorem triple_order (n : ℕ) (hw : ∀ j, WeakPatch (closedBall o ρ) (fun x => U x j))
    (reg : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 2 P x)
    (ell : ∀ x ∈ closedBall o ρ, coupledNegative (P x))
    (high : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ (n+1 : ℕ) P x)
    (src : TripleSource (n+1) (closedBall o ρ) P U) :
    TripleOrder (n+1) o ρ U := by
  induction n generalizing ρ U with
  | zero => exact tripleOrder_iff.mpr (triple_order_one hw reg ell src)
  | succ n ih =>
    have low (x) (hx : x ∈ closedBall o ρ) : ContDiffAt ℝ (n+1 : ℕ) P x :=
      (high x hx).of_le (by norm_cast;omega)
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
      have source := src.step b high hf dg eq sub η.contDiff ce se
        (V:=closedBall o R) (fun _ hx => η.one_of_mem_closedBall hx)
      have gain := ih patch (fun x hx => reg x (sub (inc hx)))
        (fun x hx => ell x (sub (inc hx))) (fun x hx => low x (sub (inc hx))) source
      obtain ⟨h,hh,_,eh⟩ := gain s ⟨hr.1.trans rs,sR⟩ L
      exact ⟨_,h,d L,hh,eh.mono sc⟩
    · intro x hx
      dsimp only [Pi.mul_apply]
      rw [χ.one_of_mem_closedBall hx,one_mul,eq (inc (closedBall_subset_closedBall rR.le hx))]

end Ricci5.Kummer.Forms.IndependentMarking
