import Ricci5.ParabolicOrderOneSlab
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A joint evolution of finitely many components with the same elliptic
principal part and an arbitrary full matrix of order-one interactions. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Finset Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {ι V H : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
abbrev EnergyProduct (ι V : Type*) := PiLp 2 (fun _ : ι => V)

def blockDiag (ι : Type*) [Fintype ι] (L : V →L[ℝ] H) : EnergyProduct ι V →L[ℝ] EnergyProduct ι H :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : ι => L.comp (PiLp.proj 2 (fun _ : ι => V) i)))

@[simp] theorem blockDiag_apply (L : V →L[ℝ] H) (x : EnergyProduct ι V) (i : ι) :
    blockDiag ι L x i=L (x i) := rfl

def blockTerms (Z : ι → ι → V →L[ℝ] H) : EnergyProduct ι V →L[ℝ] EnergyProduct ι H :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : ι => ∑ j, (Z i j).comp (PiLp.proj 2 (fun _ : ι => V) j)))

theorem blockTerms_apply (Z : ι → ι → V →L[ℝ] H) (x : EnergyProduct ι V) (i : ι) :
    blockTerms Z x i=∑ j, Z i j (x j) := by
  change (∑ j, (Z i j).comp (PiLp.proj 2 (fun _ : ι => V) j)) x=_
  simp

theorem blockDiag_norm (L : V →L[ℝ] H) : ‖blockDiag ι L‖≤‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_pow,blockDiag_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (L.le_opNorm _)

theorem blockTerms_continuousOn {s : Set ℝ} (Z : ι → ι → ℝ → V →L[ℝ] H)
    (hz : ∀ i j, ContinuousOn (Z i j) s) : ContinuousOn (fun t => blockTerms (fun i j => Z i j t)) s := by
  classical
  let S (i : ι) := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => H)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.single ℝ (fun _ : ι => H) i)
  let P (j : ι) : EnergyProduct ι V →L[ℝ] V := PiLp.proj 2 (fun _ : ι => V) j
  have form (t : ℝ) : blockTerms (fun i j => Z i j t)=∑ i, ∑ j, (S i).comp ((Z i j t).comp (P j)) := by
    ext x k
    rw [blockTerms_apply]
    change _=(∑ i, ∑ j, (S i).comp ((Z i j t).comp (P j))) x k
    simp [S,P,WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply]
  simp_rw [form]
  apply continuousOn_finsetSum Finset.univ
  intro i _
  apply continuousOn_finsetSum Finset.univ
  intro j _
  exact (continuousOn_const.clm_comp ((hz i j).clm_comp continuousOn_const))

variable [CompleteSpace V] [CompleteSpace H] {T : ℝ}

theorem finite_order_one_full_slab (ht : 0<T) (J : V →L[ℝ] H) (A : ℝ → V →L[ℝ] V)
    (meas : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T)) (C : ℝ≥0)
    (ab : ∀ᵐ t ∂timeMeasure T, ‖A t‖≤(C:ℝ)) {c b : ℝ} (hc : 0<c) (hb : 0≤b)
    (ell : ∀ᵐ t ∂timeMeasure T, ∀ x, c*‖x‖^2≤⟪A t x,x⟫_ℝ+b*‖J x‖^2)
    (Z : ι → ι → ℝ → V →L[ℝ] H) (hz : ∀ i j, ContinuousOn (Z i j) (Icc 0 T)) :
    let I := blockDiag ι J
    ∃ K : ℝ, 0≤K ∧ ∀ (f : timeL2 (EnergyProduct ι V) T) (u₀ : EnergyProduct ι H),
      ∃ u : timeL2 (EnergyProduct ι V) T,
        ‖u‖≤Real.exp ((b+K^2/(2*c))*T)*((‖f‖+‖u₀‖)*max (c/2)⁻¹ 2) ∧
        ∀ φ : terminalTests (EnergyProduct ι V) T,
          (∫ t, (∑ i, ⟪(u t) i,A t (φ.val t i)⟫_ℝ)+
            (∑ i, ⟪J ((u t) i),∑ j, Z i j t (φ.val t j)⟫_ℝ) ∂timeMeasure T) -
          (∫ t, ⟪I (u t),I (deriv φ.val t)⟫_ℝ ∂timeMeasure T) =
            (∫ t, ⟪f t,φ.val t⟫_ℝ ∂timeMeasure T)+⟪u₀,I (φ.val 0)⟫_ℝ := by
  intro I
  have am (x : EnergyProduct ι V) : AEStronglyMeasurable (fun t => blockDiag ι (A t) x) (timeMeasure T) := by
    classical
    let S (i : ι) := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => V)).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.single ℝ (fun _ : ι => V) i)
    have tot (t : ℝ) : blockDiag ι (A t) x=∑ i, S i (A t (x i)) := by
      ext k
      simp [S,WithLp.ofLp_sum,Finset.sum_apply,Pi.single_apply]
    simp_rw [tot]
    have fn : (fun t => ∑ i, S i (A t (x i)))=(∑ i, fun t => S i (A t (x i))) := by
      funext t
      rw [Finset.sum_apply]
    rw [fn]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (S i).continuous.comp_aestronglyMeasurable (meas (x i))
  have ag : ∀ᵐ t ∂timeMeasure T, ∀ x : EnergyProduct ι V,
      c*‖x‖^2≤⟪blockDiag ι (A t) x,x⟫_ℝ+b*‖I x‖^2 := by
    filter_upwards [ell] with t hp
    intro x
    rw [PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hp (x i)
  obtain ⟨K,kp,_,solve⟩ := full_slab_order_one ht I (fun t => blockDiag ι (A t)) am C
    (ab.mono fun t hl => (blockDiag_norm (ι:=ι) (A t)).trans hl) hc hb ag _ (blockTerms_continuousOn Z hz)
  refine ⟨K,kp,fun f u₀ => ?_⟩
  obtain ⟨u,nu,weak⟩ := solve f u₀
  refine ⟨u,nu,fun φ => ?_⟩
  have e (t : ℝ) : ⟪u t,blockDiag ι (A t) (φ.val t)⟫_ℝ+
      ⟪I (u t),blockTerms (fun i j => Z i j t) (φ.val t)⟫_ℝ =
      (∑ i, ⟪(u t) i,A t (φ.val t i)⟫_ℝ)+(∑ i, ⟪J ((u t) i),∑ j, Z i j t (φ.val t j)⟫_ℝ) := by
    simp only [PiLp.inner_apply,blockDiag_apply,I,blockTerms_apply]
  simpa only [e] using weak φ

end Ricci5.Parabolic
