import Ricci5.EguchiHansonLinkStokes
import Ricci5.EguchiHansonLinkParameters

/-! The closedness equation ∂ₛβ=d₃u yields the transfer identity on
a cylinder. Neither a cohomology class nor a primitive is assumed. -/
noncomputable section
open Set MeasureTheory Function
namespace Ricci5.EguchiHanson.Link

abbrev Family := ℝ → Form
abbrev strip := unitSegment ×ˢ box

def Joint (u : Family) := ∀ i, ContinuousOn (fun x : ℝ × Angle => u x.1 i x.2) strip

structure Cylinder (u b : Family) : Prop where
  smooth : ∀ s∈unitSegment, Regular (u s)
  joint : Joint u
  tangent : Joint b
  x : Joint (fun s i => dx (u s i))
  y : Joint (fun s i => dy (u s i))
  z : Joint (fun s i => dz (u s i))
  closed : ∀ i, ∀ y∈box, ∀ s∈Ioo (0:ℝ) 1, HasDerivAt (fun t => b t i y) (exterior (u s) i y) s

def pairing (u b : Family) (s t : ℝ) := integral (dot (u s) (b t))

variable {u b : Family}

theorem Joint.at_slice (h : Joint u) {s : ℝ} (hs : s∈unitSegment) (i) :
    ContinuousOn (u s i) box :=
  (h i).comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hs,hy⟩)

theorem Cylinder.de (h : Cylinder u b) : Joint (fun t => exterior (u t)) := by
  intro i
  fin_cases i
  · exact (h.y 2).sub (h.z 1)
  · exact (h.z 0).sub (h.x 2)
  · exact (h.x 1).sub (h.y 0)

theorem cont_pairing (hu : Joint u) (hb : Joint b) :
    ContinuousOn (uncurry (pairing u b)) (unitSegment ×ˢ unitSegment) := by
  let S := (unitSegment ×ˢ unitSegment) ×ˢ box
  have cf (i) : ContinuousOn (fun x : (ℝ × ℝ) × Angle => u x.1.1 i x.2*b x.1.2 i x.2) S :=
    ((hu i).comp ((continuous_fst.fst).prodMk continuous_snd).continuousOn
      (fun _ hx => ⟨hx.1.1,hx.2⟩)).mul
    ((hb i).comp ((continuous_fst.snd).prodMk continuous_snd).continuousOn
      (fun _ hx => ⟨hx.1.2,hx.2⟩))
  exact parameter_integral (μ:=volume) (f:=fun st : ℝ × ℝ => dot (u st.1) (b st.2))
    (isCompact_Icc.prod isCompact_Icc) compact_box (((cf 0).add (cf 1)).add (cf 2))

theorem joint_pair (v : Form) (hv : ∀ i, ContinuousOn (v i) box) (hb : Joint b) :
    ContinuousOn (uncurry (fun t => dot v (b t))) strip := by
  have c (i) := ((hv i).comp continuous_snd.continuousOn
    (s:=strip) (fun _ h => h.2)).mul (hb i)
  exact ((c 0).add (c 1)).add (c 2)

theorem Cylinder.pair_deriv (h : Cylinder u b) (s : ℝ) (hs : s∈unitSegment)
    (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (pairing u b s) (pairing u (fun q => exterior (u q)) s t) t := by
  apply parameter_derivative (μ:=volume) compact_box (joint_pair _ (h.joint.at_slice hs) h.tangent)
    (joint_pair _ (h.joint.at_slice hs) h.de) _ ht
  intro y hy r hr
  have d (i) := (h.closed i y hy r hr).const_mul (u s i y)
  exact ((d 0).add (d 1)).add (d 2)

theorem Cylinder.energy (h : Cylinder u b) :
    2*(∫ s in unitSegment, pairing u b s s)=
      (∫ s in unitSegment, pairing u b s 0)+(∫ s in unitSegment, pairing u b s 1) :=
  transfer (cont_pairing h.joint h.tangent) (cont_pairing h.joint h.de)
    (fun s hs t ht => stokes (h.smooth s hs) (h.smooth t ht)) h.pair_deriv

end Ricci5.EguchiHanson.Link
