import Ricci5.EguchiHansonFibreConstant

/-! The integral of the wedge square factors as the period on the bolt
times the integral over a fibre disk. The trace at infinity is zero. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

structure Traces (b : Family) : Prop where
  outer : ∀ i, ∀ x∈box, b 1 i x=0
  horizontal : ∀ i : Fin 3, i≠2 → ∀ x∈box, b 0 i x=0
  base : ∀ t∈polar, ∀ p∈az, ∀ q∈az, b 0 2 (t,p,q)=b 0 2 (t,p,0)

def period (b : Family) := ∫ t in polar, ∫ p in az, b 0 2 (t,p,0)
def disk (u : Family) := avg u 2 0 0

variable {u b : Family}

theorem Traces.ends (e : Traces b) : HorizontalEnds b :=
  fun i hi x hx => (e.outer i x hx).trans (e.horizontal i hi x hx).symm

theorem Traces.outer_zero (e : Traces b) (u : Family) :
    (∫ s in unitSegment, pairing u b s 1)=0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s _
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  simp [dot,e.outer _ x hx]

theorem Cylinder.inner_flux (h : Cylinder u b) (e : Traces b) :
    (∫ s in unitSegment, pairing u b s 0)=disk u*period b := by
  let f := fun s => dot (u s) (b 0)
  have cf : ContinuousOn (uncurry f) strip := by
    have c (i) := (h.joint i).mul ((h.tangent.at_slice (s:=0) ⟨le_rfl,zero_le_one⟩ i).comp
      continuous_snd.continuousOn (fun _ m => m.2))
    exact ((c 0).add (c 1)).add (c 2)
  have flip : Integrable (uncurry f) ((volume.restrict unitSegment).prod (volume.restrict box)) := by
    rw [Measure.prod_restrict]
    exact cf.integrableOn_compact (isCompact_Icc.prod compact_box)
  have c : ContinuousOn (fun x => ∫ s in unitSegment, f s x) box := by
    apply parameter_integral (f:=fun x s => f s x) compact_box isCompact_Icc
    exact cf.comp continuous_swap.continuousOn (fun _ m => ⟨m.2,m.1⟩)
  change (∫ s in unitSegment, ∫ x in box, f s x)=_
  rw [integral_integral_swap (f:=f) flip]
  change integral (fun x => ∫ s in unitSegment, f s x)=_
  rw [eq_integral c,period,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  dsimp only
  have cfg : Integrable (fun z : ℝ × ℝ => u z.1 2 (t,p,z.2))
      ((volume.restrict unitSegment).prod (volume.restrict az)) := by
    rw [Measure.prod_restrict]
    exact (h.joint.fibre_cont ht hp 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have value : (∫ q in az, ∫ s in unitSegment, u s 2 (t,p,q))=disk u := by
    apply Eq.trans _ (h.avg_constant e.ends ht hp)
    unfold avg
    rw [Measure.volume_eq_prod,←Measure.prod_restrict]
    exact (integral_prod_symm _ cfg).symm
  rw [←value,←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro q hq
  dsimp only
  rw [←integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  have m : (t,p,q)∈box := ⟨ht,hp,hq⟩
  simp [f,dot,e.horizontal 0 (by decide) _ m,e.horizontal 1 (by decide) _ m,e.base t ht p hp q hq]

theorem Cylinder.wedge_square (h : Cylinder u b) (e : Traces b) :
    2*(∫ s in unitSegment, pairing u b s s)=disk u*period b := by
  rw [h.energy,h.inner_flux e,e.outer_zero,add_zero]

end Ricci5.EguchiHanson.Link
