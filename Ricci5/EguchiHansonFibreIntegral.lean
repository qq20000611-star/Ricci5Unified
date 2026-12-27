import Ricci5.EguchiHansonLinkPairing

/-! Integrate the closure equations on a (radial parameter, fibre angle)
rectangle. The radial end faces have horizontal traces, and the fibre
faces match by periodicity. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

abbrev fibre := unitSegment ×ˢ az

def avg (u : Family) (i : Fin 3) (t p : ℝ) :=
  ∫ z in fibre, u z.1 i (t,p,z.2)

def HorizontalEnds (b : Family) :=
  ∀ i : Fin 3, i≠2 → ∀ x∈box, b 1 i x=b 0 i x

variable {u b : Family} {t p : ℝ}

theorem Joint.fibre_cont (h : Joint u) (ht : t∈polar) (hp : p∈az) (i : Fin 3) :
    ContinuousOn (fun z : ℝ × ℝ => u z.1 i (t,p,z.2)) fibre :=
  (h i).comp (continuous_fst.prodMk (continuous_const.prodMk
    (continuous_const.prodMk continuous_snd))).continuousOn (fun _ m => ⟨m.1,ht,hp,m.2⟩)

theorem Cylinder.avg_dz (h : Cylinder u b) (ht : t∈polar) (hp : p∈az) (i : Fin 3) :
    avg (fun s j => dz (u s j)) i t p=0 := by
  have c := h.z.fibre_cont ht hp i
  unfold avg
  rw [Measure.volume_eq_prod, setIntegral_prod _ (c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro s hs
  have r := h.smooth s hs
  exact line (g:=fun q => u s i (t,p,q)) (by positivity)
    (fun q hq => r.z i (t,p,q) ⟨ht,hp,hq⟩)
    ((r.cz i).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ hq => ⟨ht,hp,hq⟩)) (r.seamZ i t ht p hp)

theorem Cylinder.avg_exterior (h : Cylinder u b) (endpoints : HorizontalEnds b)
    (ht : t∈polar) (hp : p∈az) (i : Fin 3) (hi : i≠2) :
    avg (fun s => exterior (u s)) i t p=0 := by
  have c := h.de.fibre_cont ht hp i
  have integ : Integrable (fun z : ℝ × ℝ => exterior (u z.1) i (t,p,z.2))
      ((volume.restrict unitSegment).prod (volume.restrict az)) := by
    rw [Measure.prod_restrict]
    exact c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold avg
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_symm _ integ]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q hq
  have m : (t,p,q)∈box := ⟨ht,hp,hq⟩
  have cont := (h.tangent i).comp (continuous_id.prodMk continuous_const).continuousOn
    (s:=unitSegment) (fun _ hs => ⟨hs,m⟩)
  have der := (h.de i).comp (continuous_id.prodMk continuous_const).continuousOn
    (s:=unitSegment) (fun _ hs => ⟨hs,m⟩)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cont
      (h.closed i (t,p,q) m) (der.intervalIntegrable_of_Icc zero_le_one)]
  exact sub_eq_zero.mpr (endpoints i hi _ m)

theorem Cylinder.avg_dx (h : Cylinder u b) (endpoints : HorizontalEnds b)
    (ht : t∈polar) (hp : p∈az) : avg (fun s j => dx (u s j)) 2 t p=0 := by
  have e := h.avg_exterior endpoints ht hp 1 (by decide)
  have a := (h.z.fibre_cont ht hp 0).integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  have d := (h.x.fibre_cont ht hp 2).integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  change (∫ z in fibre, dz (u z.1 0) (t,p,z.2)-dx (u z.1 2) (t,p,z.2))=0 at e
  rw [integral_sub a d] at e
  exact (sub_eq_zero.mp e).symm.trans (h.avg_dz ht hp 0)

theorem Cylinder.avg_dy (h : Cylinder u b) (endpoints : HorizontalEnds b)
    (ht : t∈polar) (hp : p∈az) : avg (fun s j => dy (u s j)) 2 t p=0 := by
  have e := h.avg_exterior endpoints ht hp 0 (by decide)
  have a := (h.y.fibre_cont ht hp 2).integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  have d := (h.z.fibre_cont ht hp 1).integrableOn_compact (μ:=volume) (isCompact_Icc.prod isCompact_Icc)
  change (∫ z in fibre, dy (u z.1 2) (t,p,z.2)-dz (u z.1 1) (t,p,z.2))=0 at e
  rw [integral_sub a d] at e
  exact (sub_eq_zero.mp e).trans (h.avg_dz ht hp 1)

end Ricci5.EguchiHanson.Link
