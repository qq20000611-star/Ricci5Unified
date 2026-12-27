import Ricci5.KummerRoundEnvelope

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Energy contraction under finite torus projection, without a common bound for derivatives of partial sums. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1500000


theorem tor_int {f : Tor → ℝ} (h : ContinuousOn f square) : IntegrableOn f square :=
  h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem tor_cont {f : Angle → ℝ} (h : ContinuousOn f box) {x : ℝ} (hx : x ∈ polar) :
    ContinuousOn (fun y : Tor => f (x,y)) square :=
  h.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx,hy⟩)

theorem tor_pair {f g : Tor → ℝ} (hf : ContinuousOn f square) (hg : ContinuousOn g square) :
    IntegrableOn (fun y => f y * g y) square := tor_int (hf.mul hg)

theorem tor_sq {f : Tor → ℝ} (hf : ContinuousOn f square) :
    IntegrableOn (fun y => f y ^ 2) square := tor_int (hf.pow 2)

theorem square_projection {f g : Tor → ℝ} (hf : ContinuousOn f square)
    (hg : ContinuousOn g square) (eq : (∫ y in square, f y * g y) = ∫ y in square, f y * f y) :
    (∫ y in square, f y ^ 2) ≤ ∫ y in square, g y ^ 2 := by
  have h := integral_mono (tor_pair hf hg |>.const_mul (2:ℝ))
    ((tor_sq hf).fun_add (tor_sq hg)) (by
      intro y
      change 2 * (f y * g y) ≤ f y ^ 2 + g y ^ 2
      nlinarith only [sq_nonneg (f y - g y)])
  rw [integral_const_mul,eq,integral_add (tor_sq hf) (tor_sq hg)] at h
  simp only [←sq] at h
  linarith only [h]

variable {ι : Type*} (s : Finset ι) (w : ι → Wave)

def torMoment (r : Bool) (f g : Tor → ℝ) : Prop :=
  ∀ i ∈ s, (∫ y in square, trig (w i) r y * g y) = ∫ y in square, trig (w i) r y * f y

theorem synth_test {r : Bool} {f g : Tor → ℝ} (hf : ContinuousOn f square)
    (hg : ContinuousOn g square) (h : torMoment s w r f g) (a : ι → ℝ) :
    (∫ y in square, synth s w r a y * g y) = ∫ y in square, synth s w r a y * f y := by
  have e (v : Tor → ℝ) (hv : ContinuousOn v square) :
      (∫ y in square, synth s w r a y * v y) =
      ∑ i ∈ s, a i * ∫ y in square, trig (w i) r y * v y := by
    simp only [synth,Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum _ (fun i _ =>
      (tor_pair (trig_cont (w i) r).continuousOn hv).const_mul (a i))]
    simp only [integral_const_mul]
  rw [e g hg,e f hf]
  exact Finset.sum_congr rfl (fun i hi => congrArg (a i * ·) (h i hi))

theorem combine_test {r : Bool} {f g F G : Tor → ℝ}
    (hf : ContinuousOn f square) (hg : ContinuousOn g square)
    (hF : ContinuousOn F square) (hG : ContinuousOn G square)
    (h : torMoment s w r f g) (k : torMoment s w r F G) (c : ℝ) :
    torMoment s w r (fun y => f y + c * F y) (fun y => g y + c * G y) := by
  intro i hi
  have ht := (trig_cont (w i) r).continuousOn (s:=square)
  have e (a b : Tor → ℝ) (ha : ContinuousOn a square) (hb : ContinuousOn b square) :
      (∫ y in square, trig (w i) r y * (a y + c * b y)) =
      (∫ y in square, trig (w i) r y * a y) + c * ∫ y in square, trig (w i) r y * b y := by
    simp only [mul_add,mul_left_comm _ c]
    rw [integral_add (tor_pair ht ha) ((tor_pair ht hb).const_mul c),integral_const_mul]
  rw [e g G hg hG,e f F hf hF,h i hi,k i hi]

def derivativeProjection (u : Form) : Prop :=
  ∀ x ∈ Ioo (0:ℝ) π, ∀ j : Fin 3,
    torMoment s w (decide (j ≠ 0)) (fun y => exterior (form s w) j (x,y))
      (fun y => exterior u j (x,y))

theorem proj_square {r : Bool} {f g : Tor → ℝ} (hf : ContinuousOn f square)
    (hg : ContinuousOn g square) (h : torMoment s w r f g) (a : ι → ℝ)
    (e : ∀ y, f y = synth s w r a y) :
    (∫ y in square, f y ^ 2) ≤ ∫ y in square, g y ^ 2 := by
  apply square_projection hf hg
  simpa only [←funext e] using synth_test s w hf hg h a

def verticalRow (u : Form) (x : ℝ) (y : Tor) :=
  exterior u 2 (x,y) + cos x * exterior u 1 (x,y)

theorem tor_energy {u : Form} (h : ∀ j, ContinuousOn (exterior u j) box)
    {x : ℝ} (hx : x ∈ polar) :
    (∫ y in square, density u (x,y)) =
      ((∫ y in square, exterior u 0 (x,y)^2) + sin x ^ 2 * (∫ y in square, exterior u 1 (x,y)^2)
        + (∫ y in square, verticalRow u x y ^ 2)) / sin x := by
  have hi (j) := tor_sq (tor_cont (h j) hx)
  have hz : ContinuousOn (verticalRow u x) square :=
    (tor_cont (h 2) hx).add (continuousOn_const.mul (tor_cont (h 1) hx))
  simp only [density,← show ∀ y, verticalRow u x y = exterior u 2 (x,y) + cos x * exterior u 1 (x,y) from fun _ => rfl]
  rw [integral_div,integral_add ((hi 0).fun_add ((hi 1).const_mul _)) (tor_sq hz),
    integral_add (hi 0) ((hi 1).const_mul _),integral_const_mul]

theorem proj_energy {u : Form} (reg : Regular u) (proj : derivativeProjection s w u)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) :
    (∫ y in square, density (form s w) (x,y)) ≤ ∫ y in square, density u (x,y) := by
  have hi : x ∈ polar := Ioo_subset_Icc_self hx
  have f (j) := tor_cont (exterior_cont s w j) hi
  have g (j) := tor_cont (reg.cext j) hi
  have h := proj x hx
  have z := combine_test s w (r:=true) (f 2) (g 2) (f 1) (g 1) (h 2) (h 1) (cos x)
  rw [tor_energy (exterior_cont s w) hi,tor_energy reg.cext hi]
  refine div_le_div_of_nonneg_right (add_le_add (add_le_add ?_ ?_) ?_)
    (sin_nonneg_of_nonneg_of_le_pi hi.1 hi.2)
  · exact proj_square s w (f 0) (g 0) (h 0) _ (rowX s w x)
  · exact mul_le_mul_of_nonneg_left (proj_square s w (f 1) (g 1) (h 1) _ (rowY s w x hi))
      (sq_nonneg _)
  · exact proj_square s w ((f 2).add (continuousOn_const.mul (f 1)))
      ((g 2).add (continuousOn_const.mul (g 1))) z _ (rowZ s w x hi)


end Ricci5.EguchiHanson.Link.Mode
