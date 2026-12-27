import Ricci5.KummerSpatialJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The translated equation for the rough Laplacian. Only first spatial
derivatives of the rows and of the prescribed forcing enter the bound. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice Spatial

variable {o v : E} {u : E → E} {R s α B t J L r : ℝ} {m : MetricField}

theorem scalar_increment_box {f : E → ℝ} (h : DerivativeBound f o R α J)
    (hs : 0 < s) (le : s ≤ 1) (ha : 0 < α) (hv : ‖v‖ ≤ 1)
    (ht : |t| ≤ R-s) (ne : t ≠ 0) :
    Box (closedBall o s) s α (inc f v t) J := by
  obtain ⟨sup,osc⟩ := h.increment hv ht ne
  refine ⟨h.nonneg,fun x hx => by simpa only [Real.norm_eq_abs] using sup x hx,?_⟩
  intro x hx y hy
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one hs.le le ha.le)).trans ?_
  simpa only [dist_eq_norm,Real.norm_eq_abs] using osc x hx y hy

set_option synthInstance.maxSize 8192
local instance spatialJet1 : NormedAddCommGroup FullJet := inferInstance
local instance spatialJet2 : NormedSpace ℝ FullJet := inferInstance
local instance spatialJet3 : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance spatialJet4 : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 1800000 in
theorem OnBall.inc_forcing (h : OnBall u o R α B)
    (hs : 0 < s) (hR : R ≤ 1) (ha : 0 < α) (hb : α < 1)
    (reg : ∀ x ∈ closedBall o R, RegularAt m x) (j : I)
    (row : DerivativeBound (roughCLM m r j) o R α L)
    (rhs : DerivativeBound (fun x => r * roughOne m u x j) o R α J)
    (hv : ‖v‖ ≤ 1) (ht : |t| ≤ R-s) (ne : t ≠ 0) :
    Box (closedBall o s) s α (fun x => r * roughOne m (inc u v t) x j)
      (J + 2 * L * (2 * B)) := by
  have sub : s ≤ R := by linarith [abs_nonneg t]
  have inside := closedBall_subset_closedBall (x:=o) sub
  have hp := hs.trans_le sub
  have nn := (norm_nonneg _).trans (h.value o (mem_closedBall_self hp.le))
  have q := scalar_increment_box rhs hs (sub.trans hR) ha hv ht ne
  obtain ⟨a0,a1⟩ := row.increment hv ht ne
  obtain ⟨g0,g1⟩ := h.fullJet_holder_bound hp hR ha hb
  have prod := jet_product (Z:=FullJet) (a:=inc (roughCLM m r j) v t)
    (g:=fun x => fullJet u (x + t • v)) (M:=2*B) hs (sub.trans hR) ha
    (by positivity) row.nonneg a0 a1 (fun _ hx => g0 _ (shifted_mem hv ht hx))
    (fun _ hx _ hy => by
      simpa only [dist_add_right] using g1 _ (shifted_mem hv ht hx) _ (shifted_mem hv ht hy))
  apply (q.sub prod hs.le).of_eqOn
  intro x hx
  have h0 := inside hx
  have h1 := shifted_mem hv ht hx
  have b := h.inc_finite hv ht
  have e := row_increment (x:=x) (v:=v) (t:=t) (roughCLM m r j) (fullJet u)
    (fun z => r * roughOne m u z j)
    (roughCLM_apply (reg x h0) (h.reg x h0) r j)
    (roughCLM_apply (reg _ h1) (h.reg _ h1) r j)
  exact e.symm.trans ((congrArg (roughCLM m r j x)
    (fullJet_inc (v:=v) (t:=t) (h.reg x h0) (h.reg _ h1)).symm).trans
    (roughCLM_apply (reg x h0) (b.reg x hx) r j))

end Ricci5.Kummer.Schauder.SecondOrder
