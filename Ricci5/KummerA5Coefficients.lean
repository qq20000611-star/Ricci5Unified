import Ricci5.KummerA5Operator

/-! # Continuity and uniqueness of all initial and terminal Fourier coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {b : Pattern}

def initCoeffs (v : Y p b) : Coeff p :=
  fun i => adjustment p b v.src i * multiplier p (b.freq i) p.t₀

theorem J_read (v : Y p b) (i : Slot) : EqOn (adjusted p b v.src i) ((J p b v).raw i) p.strip :=
  v.datum.solves.regular.read _

theorem initial_formula (v : Y p b) :
    synth p b (initCoeffs v) = fun x => (J p b v).raw .v (p.t₀,x) := by
  have e := fourier_trace p b (adjustment p b v.src) p.t₀
  refine e.symm.trans (funext fun x => ?_)
  rw [←J_read v .v (show (p.t₀,x) ∈ p.strip from p.first)]
  simp [adjusted,tuned,duhamel,flow_init,bundle,homogeneous]

def initLinear (p : Params) (b : Pattern) : Y p b →ₗ[ℝ] Coeff p where
  toFun := initCoeffs
  map_add' v w := by
    apply synth_injective p b
    rw [map_add,initial_formula,initial_formula,initial_formula,map_add]; rfl
  map_smul' c v := by
    apply synth_injective p b
    rw [map_smul,initial_formula,initial_formula,map_smul]; rfl

def initialMap (p : Params) (b : Pattern) : Y p b →L[ℝ] Coeff p :=
  ContinuousLinearMap.ofSeqClosedGraph (g:=initLinear p b) (by
    intro u f y h l
    apply synth_injective p b
    change synth p b y = synth p b (initCoeffs f)
    rw [initial_formula]
    have s := ((synth p b).continuous_of_finiteDimensional.tendsto y).comp l
    have t := Space.pointwise (((J p b).continuous.tendsto _).comp h)
    ext x
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp s x)
      ((t .v (p.t₀,x)).congr' (Eventually.of_forall fun n =>
        (congrFun (initial_formula (u n)) x).symm)))

def terminalMap (p : Params) (b : Pattern) : Y p b →L[ℝ] Coeff p :=
  (LinearMap.toContinuousLinearMap (show Coeff p →ₗ[ℝ] Coeff p from
    { toFun := fun v i => v i / multiplier p (b.freq i) p.t₀
      map_add' := fun _ _ => by ext; simp [add_div]
      map_smul' := fun _ _ => by ext; simp [mul_div_assoc] })).comp (initialMap p b)

theorem terminalMap_apply (v : Y p b) : terminalMap p b v = adjustment p b v.src := by
  ext i
  change initCoeffs v i / multiplier p (b.freq i) p.t₀ = _
  exact mul_div_cancel_right₀ _ (multiplier_pos _ _ _).ne'

def momentMap (p : Params) (b : Pattern) (c : ℝ) : Y p b →L[ℝ] Coeff p :=
  -((LinearMap.toContinuousLinearMap (table p b c)).comp (terminalMap p b))

theorem momentMap_apply {c : ℝ} (a : b.atEvent c) (v : Y p b) :
    momentMap p b c v = moments p c v.src := by
  ext i
  change -(table p b c (terminalMap p b v) i) = _
  rw [terminalMap_apply]
  exact neg_eq_of_add_eq_zero_left (v.datum.cancels a i (by omega))

theorem terminal_unique {c : ℝ} (a : b.atEvent c) (f : Y p b) (v : Coeff p) :
    Cancels p c f.src (fourier p b v) ↔ v = terminalMap p b f := by
  rw [terminalMap_apply]
  constructor
  · intro h
    apply (table_bijective p a).1
    ext i
    have l : i.val ≤ p.k := by omega
    exact add_left_cancel ((h i l).trans (f.datum.cancels a i l).symm)
  rintro rfl; exact f.datum.cancels a

end Ricci5.Kummer.Terminal
