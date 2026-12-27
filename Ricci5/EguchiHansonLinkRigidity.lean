import Ricci5.EguchiHansonBoltFlux

/-! A zero bolt period forces every point of a definite closed form on
the compactified cylinder to vanish. Degeneracy at the faces is allowed. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

abbrev inside := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) Real.pi ×ˢ Ioo (0:ℝ) (2*Real.pi) ×ˢ Ioo (0:ℝ) (2*Real.pi)

theorem interior_strip : interior strip=inside := by
  simp only [strip,unitSegment,box,polar,az,interior_prod_eq,interior_Icc,inside]

theorem inside_strip : inside⊆strip := interior_strip ▸ (interior_subset : interior strip⊆strip)

theorem dense_inside : closure inside=strip := by
  simp only [inside,closure_prod_eq,closure_Ioo zero_ne_one,closure_Ioo Real.pi_pos.ne,
    closure_Ioo (show (0:ℝ)≠2*Real.pi by positivity),strip,unitSegment,box,polar,az]

theorem extend {f g : ℝ × Angle → ℝ} (cf : ContinuousOn f strip) (cg : ContinuousOn g strip)
    (e : EqOn f g inside) : EqOn f g strip :=
  e.of_subset_closure cf cg inside_strip dense_inside.symm.subset

variable {u b : Family}

def Definite (u b : Family) := ∀ x∈inside,
  0≤dot (u x.1) (b x.1) x.2 ∧
    (dot (u x.1) (b x.1) x.2=0 → ∀ i, u x.1 i x.2=0 ∧ b x.1 i x.2=0)

theorem Cylinder.rigid (h : Cylinder u b) (e : Traces b) (pos : Definite u b)
    (zero : period b=0) :
    ∀ s∈unitSegment, ∀ x∈box, ∀ i, u s i x=0 ∧ b s i x=0 := by
  let E := fun y : ℝ × Angle => dot (u y.1) (b y.1) y.2
  have ce : ContinuousOn E strip := (((h.joint 0).mul (h.tangent 0)).add
    ((h.joint 1).mul (h.tangent 1))).add ((h.joint 2).mul (h.tangent 2))
  have nonneg (x) (hx : x∈strip) : 0≤E x := by
    have ext : EqOn (fun y => max 0 (E y)) E strip :=
      extend (continuous_max.comp_continuousOn (continuousOn_const.prodMk ce)) ce (fun y m => max_eq_right (pos y m).1)
    exact (le_max_left (0:ℝ) (E x)).trans_eq (ext hx)
  have ie := ce.integrableOn_compact (μ:=volume) (isCompact_Icc.prod compact_box)
  have empty : (∫ y in strip, E y)=0 := by
    rw [Measure.volume_eq_prod,setIntegral_prod E ie]
    change (∫ s in unitSegment, pairing u b s s)=0
    have he := h.wedge_square e
    rw [zero,mul_zero] at he
    linarith
  have ae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem (μ:=volume) (isCompact_Icc.prod compact_box).measurableSet).mono nonneg) ie).mp empty
  have all := Measure.eqOn_of_ae_eq ae ce continuousOn_const
    (by rw [interior_strip,dense_inside] : strip⊆closure (interior strip))
  intro s hs y hy i
  have point (x) (hx : x∈inside) : u x.1 i x.2=0 ∧ b x.1 i x.2=0 :=
    (pos x hx).2 (all (inside_strip hx)) i
  have eu := extend (h.joint i) (continuousOn_const (c:=(0:ℝ))) (fun x hx => (point x hx).1)
  have eb := extend (h.tangent i) (continuousOn_const (c:=(0:ℝ))) (fun x hx => (point x hx).2)
  exact ⟨eu (show (s,y)∈strip from ⟨hs,hy⟩),eb (show (s,y)∈strip from ⟨hs,hy⟩)⟩

end Ricci5.EguchiHanson.Link
