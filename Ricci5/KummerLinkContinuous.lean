import Ricci5.KummerLinkSlice

/-! Continuity of the finite expansion, its actual exterior derivative and the numerator of its energy on the closed rectangle. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode


variable {ι : Type*} (s : Finset ι) (w : ι → Wave)

theorem cont_synth (r : Bool) (a : ℝ → ι → ℝ)
    (ha : ∀ i, ContinuousOn (fun x => a x i) polar) :
    ContinuousOn (fun z : Angle => synth s w r (a z.1) z.2) box := by
  apply continuousOn_finsetSum
  intro i _
  exact ((ha i).comp continuous_fst.continuousOn (fun _ h => h.1)).mul
    ((trig_cont (w i) r).comp continuous_snd).continuousOn

theorem form_cont (i : Fin 3) : ContinuousOn (form s w i) box := by
  fin_cases i
  · exact cont_synth s w false (fun x j => (w j).b.A x) (fun j => (w j).b.ca)
  · exact cont_synth s w true (fun x j => (w j).b.P x) (fun j => (w j).b.cp)
  · exact cont_synth s w true (fun x j => (w j).b.C x) (fun j => (w j).b.cc)

theorem exterior_cont (i : Fin 3) : ContinuousOn (exterior (form s w) i) box := by
  fin_cases i
  · refine (cont_synth s w false (fun x j => first (w j).b (w j).m (w j).n x)
      (fun j => (continuousOn_const.mul (w j).b.cc).sub
        (continuousOn_const.mul (w j).b.cp))).congr ?_
    exact fun z _ => rowX s w z.1 z.2
  · refine (cont_synth s w true (fun x j => second (w j) x)
      (fun j => (continuousOn_const.mul (w j).b.ca).sub (w j).b.cv)).congr ?_
    exact fun z hz => rowY s w z.1 hz.1 z.2
  · refine (cont_synth s w true (fun x j => lastRow (w j) x)
      (fun j => (w j).b.cu.add (continuousOn_const.mul (w j).b.ca))).congr ?_
    exact fun z hz => rowLast s w z.1 hz.1 z.2

def numerator (u : Form) (z : Angle) :=
  exterior u 0 z ^ 2 + sin z.1 ^ 2 * exterior u 1 z ^ 2 +
    (exterior u 2 z + cos z.1 * exterior u 1 z)^2

theorem numerator_cont : ContinuousOn (numerator (form s w)) box := by
  have h := exterior_cont s w
  exact (((h 0).pow 2).add (((continuous_sin.comp continuous_fst).continuousOn.pow 2).mul
    ((h 1).pow 2))).add (((h 2).add
      ((continuous_cos.comp continuous_fst).continuousOn.mul (h 1))).pow 2)

theorem density_pos (u : Form) (x : ℝ) (hx : x ∈ polar) (y : Tor) :
    0 ≤ density u (x,y) := by
  exact div_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)


end Ricci5.EguchiHanson.Link.Mode
