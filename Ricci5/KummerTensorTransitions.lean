import Ricci5.KummerComplexAtlas
import Ricci5.KummerFlatGerms

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Tensor transformations on the actual analytic atlas. In particular the
two-dimensional determinant of the sign on the flat cover is positive one. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer
open CanonicalForm CapMetric

namespace ChartIndex

def areaForm : ChartIndex → C2 → C2 → ℂ
  | window _ => area
  | cap _ s => chartForm s

def flatEnergyAt : ChartIndex → C2 → C2 → ℝ
  | window _ => fun _ => flatNorm
  | cap _ _ => fun p => energy (radiusSq p) 1 p

theorem read_tensors (i : ChartIndex) (p : i.domain) (h : i.flat p∈regular) :
    (∀ v w, area (fderiv ℂ (i.regularCoordinates p h).read p.val v)
      (fderiv ℂ (i.regularCoordinates p h).read p.val w)=i.areaForm v w) ∧
    (∀ v, flatNorm (fderiv ℂ (i.regularCoordinates p h).read p.val v)=i.flatEnergyAt p v) := by
  cases i with
  | window t =>
    have e : fderiv ℂ ((window t).regularCoordinates p h).read p.val=ContinuousLinearMap.id ℂ C2 := by
      change fderiv ℂ (fun x : C2 => id x-p.val) p.val=_
      rw [fderiv_sub_const,fderiv_id]
    simp only [e]; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | cap b s =>
    have e : fderiv ℂ ((cap b s).regularCoordinates p h).read p.val=fderiv ℂ (capLift s p.val.2) p.val :=
      fderiv_sub_const _
    rw [e]
    exact capLift_pullbacks s ((regular_iff_normal_ne_zero b s p).mp h)

theorem write_tensors (i : ChartIndex) (p : i.domain) (h : i.flat p∈regular) :
    (∀ v w, i.areaForm (fderiv ℂ (i.regularCoordinates p h).write 0 v)
      (fderiv ℂ (i.regularCoordinates p h).write 0 w)=area v w) ∧
    (∀ v, i.flatEnergyAt p (fderiv ℂ (i.regularCoordinates p h).write 0 v)=flatNorm v) := by
  cases i with
  | window t =>
    have e : fderiv ℂ ((window t).regularCoordinates p h).write 0=ContinuousLinearMap.id ℂ C2 := by
      change fderiv ℂ (fun x : C2 => p.val+id x) 0=_
      rw [fderiv_const_add,fderiv_id]
    simp only [e]; exact ⟨fun _ _ => rfl,fun _ => rfl⟩
  | cap b s =>
    let u := capLift s p.val.2 p.val
    have hk := (regular_iff_normal_ne_zero b s p).mp h
    have hu : lead s u≠0 := by
      change lead s (flatPair s p.val.1 (localRoot p.val.2 p.val.2))≠0
      rw [lead_flatPair,localRoot_center hk]; exact root_ne_zero hk
    have e : fderiv ℂ ((cap b s).regularCoordinates p h).write 0=fderiv ℂ (encodeFlat s) u := by
      change fderiv ℂ (fun d => encodeFlat s (u+d)) 0=_
      rw [fderiv_comp_add_left,add_zero]
    rw [e]
    obtain ⟨hr,ha,he⟩ := encode_pullbacks s hu
    have hc : encodeFlat s u=p.val := encode_capLift_center s hk
    rw [hc] at hr he
    rw [←hr] at he
    exact ⟨ha,he⟩

end ChartIndex

theorem signed_zero (s : Bool) : signedIncrement s 0=0 := by cases s <;> simp [signedIncrement]

theorem signed_derivative (s : Bool) (x v : ComplexPlane) :
    fderiv ℂ (signedIncrement s) x v=signedIncrement s v := by
  cases s
  · exact congrArg (fun l : C2 →L[ℂ] C2 => l v) (fderiv_id (𝕜:=ℂ) (x:=x))
  · change fderiv ℂ (-(ContinuousLinearMap.id ℂ C2) : C2 →L[ℂ] C2) x v=_
    rw [ContinuousLinearMap.fderiv]; rfl

theorem signed_tensors (s : Bool) (v w : C2) :
    area (signedIncrement s v) (signedIncrement s w)=area v w ∧ flatNorm (signedIncrement s v)=flatNorm v := by
  cases s <;> simp [signedIncrement,area,flatNorm]

theorem regular_transition_derivative (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (he : i.param p=j.param q) (hi : i.flat p∈regular) (hj : j.flat q∈regular) :
    ∃ s, ∀ v : C2, fderiv ℂ (j.chart ∘ i.chart.symm) p.val v =
      fderiv ℂ (j.regularCoordinates q hj).write 0
        (signedIncrement s (fderiv ℂ (i.regularCoordinates p hi).read p.val v)) := by
  let a := i.regularCoordinates p hi
  let b := j.regularCoordinates q hj
  obtain ⟨s,_,hh⟩ := regular_chart_formula i j p q he hi hj
  have eq := hh.fderiv_eq (𝕜:=ℂ)
  change _=fderiv ℂ (b.write ∘ (signedIncrement s ∘ a.read)) p.val at eq
  have hd := a.read_analytic.differentiableAt (by simp)
  have hs := (signedIncrement_analytic s).differentiable (by simp) (a.read p.val)
  have hz : (signedIncrement s ∘ a.read) p=0 := by rw [comp_apply,a.read_center,signed_zero]
  have hb : DifferentiableAt ℂ b.write ((signedIncrement s ∘ a.read) p) := by
    rw [hz]; exact b.write_analytic.differentiableAt (by simp)
  rw [fderiv_comp p.val hb (hs.comp _ hd),fderiv_comp p.val hs hd,hz] at eq
  refine ⟨s,fun v => ?_⟩
  rw [eq]
  change fderiv ℂ b.write 0 (fderiv ℂ (signedIncrement s) _ (fderiv ℂ a.read p.val v))=_
  rw [signed_derivative]

theorem regular_tensors_change (i j : ChartIndex) [Nonempty i.domain] [Nonempty j.domain]
    (p : i.domain) (q : j.domain) (he : i.param p=j.param q) (hi : i.flat p∈regular) :
    (∀ v w, j.areaForm (fderiv ℂ (j.chart ∘ i.chart.symm) p.val v)
      (fderiv ℂ (j.chart ∘ i.chart.symm) p.val w)=i.areaForm v w) ∧
    (∀ v, j.flatEnergyAt q (fderiv ℂ (j.chart ∘ i.chart.symm) p.val v)=i.flatEnergyAt p v) := by
  have hj : j.flat q∈regular := by rwa [←j.blowdown_param,←he,i.blowdown_param]
  obtain ⟨s,hs⟩ := regular_transition_derivative i j p q he hi hj
  constructor
  · intro v w
    rw [hs,hs,(j.write_tensors q hj).1,(signed_tensors s _ _).1,(i.read_tensors p hi).1]
  · intro v
    rw [hs,(j.write_tensors q hj).2,(signed_tensors s _ 0).2,(i.read_tensors p hi).2]

end Ricci5.Kummer
