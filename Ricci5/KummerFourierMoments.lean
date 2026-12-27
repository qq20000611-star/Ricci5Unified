import Ricci5.KummerFourierWave

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem moment_of_synth {ι : Type*} {s : Finset ι} {w : ι → Wave} (hs : SeriesOK s w)
    (r : Bool) {f g : Tor → ℝ} (a : ι → ℝ) (e : ∀ y, f y = synth s w r a y)
    (c : ∀ i, a i = coeff (w i) r g) : torMoment s w r f g := by
  classical
  intro i hi
  have h (y) : synth s w r (Pi.single i 1) y = trig (w i) r y := by
    rw [synth,Finset.sum_eq_single_of_mem i hi]
    · simp
    intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  have z := diagonal s w hs r (Pi.single i 1) a
  simp only [h] at z
  rw [funext e,z,Finset.sum_eq_single_of_mem i hi,Pi.single_eq_same,one_mul,c,coeff,
    mul_div_cancel₀ _ (weight_pos _).ne']
  intro j _ ne
  simp [Pi.single_eq_of_ne ne]

variable {u : Form} (hu : ClosedLink u) {ι : Type*} (v : ι → Wave)

def expansion (hu : ClosedLink u) (v : ι → Wave) (i : ι) := projectWave hu (v i)

theorem project_ok {s : Finset ι} (hs : SeriesOK s v) :
    SeriesOK s (expansion hu v) := hs

theorem project_derivative {s : Finset ι} (hs : SeriesOK s v) :
    derivativeProjection s (expansion hu v) u := by
  intro x hx j
  have hi : x ∈ polar := Ioo_subset_Icc_self hx
  let w := expansion hu v
  have ok := project_ok hu v hs
  fin_cases j
  · exact moment_of_synth ok false _ (rowX s w x) (fun i => (spectrum_rows hu.toRegular (v i) hi).1)
  · exact moment_of_synth ok true _ (rowY s w x hi)
      (fun i => (spectrum_rows hu.toRegular (v i) hi).2.1)
  · exact moment_of_synth ok true _ (rowLast s w x hi)
      (fun i => (spectrum_rows hu.toRegular (v i) hi).2.2)

theorem project_values {s : Finset ι} (hs : SeriesOK s v)
    {x : ℝ} (hx : x ∈ polar) (j : Fin 3) :
    torMoment s v (decide (j ≠ 0)) (fun y => form s (expansion hu v) j (x,y))
      (fun y => u j (x,y)) := by
  let w := expansion hu v
  fin_cases j
  · exact moment_of_synth hs false (fun i => (w i).b.A x) (fun _ => rfl) (fun i => rfl)
  · exact moment_of_synth hs true (fun i => (w i).b.P x) (fun _ => rfl)
      (fun i => lifted_eq hu.toRegular (v i) 1 hx)
  · exact moment_of_synth hs true (fun i => (w i).b.C x) (fun _ => rfl)
      (fun i => lifted_eq hu.toRegular (v i) 2 hx)

theorem project_self {s : Finset ι} (hs : SeriesOK s v)
    {x : ℝ} (hx : x ∈ polar) (j : Fin 3) :
    let p := form s (expansion hu v)
    (∫ y in square, p j (x,y) * u j (x,y)) = ∫ y in square, p j (x,y) * p j (x,y) := by
  intro p
  let w := expansion hu v
  have test := synth_test s v (tor_cont (form_cont s w j) hx) (tor_cont (hu.cont j) hx)
    (project_values hu v hs hx j)
  fin_cases j
  · exact test (fun i => (w i).b.A x)
  · exact test (fun i => (w i).b.P x)
  · exact test (fun i => (w i).b.C x)

end Ricci5.EguchiHanson.Link.Mode
