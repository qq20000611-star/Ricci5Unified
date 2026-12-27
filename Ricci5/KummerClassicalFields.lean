import Ricci5.KummerCapFields
import Ricci5.KummerConeFields
import Ricci5.KummerOuterFields

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Local Hölder estimates on the right-hand sides in all three
rescalings. The only bounds on the forms are the physical source
tests. The neighbourhood and constant are common to the tail. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open HodgeAffine Annular

def SourceAt (p : R) (α : ℝ) (f : ℕ → E → E) : Prop :=
  ∃ s J : ℝ, 0 < s ∧ ∀ᶠ n in atTop, ∀ j,
    Box (closedBall p s) s α (entries (f n) j) J

variable {D : ℕ → Geometry} {ν α : ℝ} {f : ℕ → OneForm} {p : R}

/-- A fixed coordinate change and reconstruction transport one
admissible physical source test to a ball about the marked point. -/
theorem read_source_patch (ha : 0 ≤ α)
    (src : ∀ n, SourceCharts (D n).scale ν α (f n) 1)
    {h : ℝ} {c : ℕ → LocalPatch}
    (ok : ∀ᶠ n in atTop, Admissible (D n).scale h (c n))
    (hh : 0 < h) (h1 : h ≤ 1)
    (fixed : ∀ n, rowWeight (-(ν+1)) h (c n) = rowWeight (-(ν+1)) h (c 0))
    {T : E → E} (dt : ContDiff ℝ (⊤ : ℕ∞) T) (tz : T p = 0)
    {F : E → E} (df : ContDiff ℝ (⊤ : ℕ∞) F)
    {v : ℕ → E → E}
    (read : ∀ n, Admissible (D n).scale h (c n) → ∀ x, T x ∈ closedBall 0 h →
      v n x = F (patchForm (D n).scale (c n) (-(ν+2)) (f n) (T x))) :
    SourceAt p α v := by
  have near : ∀ᶠ x in 𝓝 p, T x ∈ closedBall 0 h :=
    (dt.continuous.tendsto p).eventually (by rw [tz]; exact closedBall_mem_nhds _ hh)
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp near
  have fit : MapsTo T (closedBall p s) (closedBall 0 h) := fun _ hx => sub hx
  let W := rowWeight (-(ν+1)) h (c 0)
  have pos : 0 < W := rowWeight_pos _ hh _
  obtain ⟨J,est⟩ := read_estimate (H:=1/(W*h^α)) (M:=1/W)
    ha hs (by positivity) (by positivity) fit dt df
  refine ⟨s,J,hs,?_⟩
  filter_upwards [ok] with n hn j
  have bound := est (patchForm (D n).scale (c n) (-(ν+2)) (f n)) (by
    intro k
    have rhs := src n _ h hh h1 hn k
    rw [fixed n] at rhs
    exact rhs)
  refine box_congr (bound j) ?_
  intro x hx
  simp only [entries,Function.comp_apply,read n hn x (fit hx)]

theorem cap_source_at (ha : 0 ≤ α) (src : ∀ n, SourceCharts (D n).scale ν α (f n) 1)
    (h : Shrinking D) (b : Tip) (i : Bool) (p : R) :
    SourceAt p α (fun n => realCap (D n).scale (-(ν+2)) (f n) b i) := by
  let z := coord.symm p
  have sm : ContDiff ℝ (⊤ : ℕ∞) coeff := contDiff_pi.mpr fun j => cone_component_smooth j
  have ok := admissible_core_tail (P:=fun n => (D n).scale) h.cap h.ratio b i z
  refine read_source_patch (p:=p) ha src ok
    (by solve_by_elim only [capTestRadius_pos z,one_pos])
    (by solve_by_elim only [capTestRadius_le_one z,le_rfl])
    (fun _ => rfl) ((centered_smooth_all z).comp coord.symm.contDiff)
    (centered_coordinates_zero z) (F:=coeff ∘ recoverCovector z)
    (sm.comp (recover_smooth_all z)) ?_
  intro n _ x _
  let a := capNormal (D n).scale.a (-(ν+2)) (f n) b i
  change coeff (a (coord.symm x)) = coeff (recoverCovector z
    (capVector z a (centeredCoordinates z (coord.symm x))))
  rw [cap_vector_value,locate_coordinates,recover_frame]

theorem cone_source_at (ha : 0 ≤ α) (src : ∀ n, SourceCharts (D n).scale ν α (f n) 1)
    (h : Shrinking D) (b : Tip) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n, 0 < r n)
    (ht : Tendsto (fun n => (D n).scale.a/r n) atTop (𝓝 0)) (hp : p ∈ punctured) :
    SourceAt p α (pull r (ν+2) (fun n => lifted (f n) b)) := by
  let q := coord.symm p
  have nq : q ≠ 0 := (map_ne_zero_iff coord.symm coord.symm.injective).mpr hp
  let c := Real.sqrt (flatNorm q)
  have hc : 0 < c := Real.sqrt_pos.mpr (flatNorm_positive nq)
  let z := c⁻¹ • q
  let i := side z
  have hl : lead i z ≠ 0 := side_valid (smul_ne_zero (inv_ne_zero hc.ne') nq)
  have unit : flatNorm z = 1 := normalized_shell_unit nq
  have rad : Tendsto (fun n => c*r n) atTop (𝓝 0) := by simpa using! hr.const_mul c
  have ratio : Tendsto (fun n => (D n).scale.a/(c*r n)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div_swap,zero_div] using! ht.div_const c
  obtain ⟨s,hs,h1,ok⟩ := admissible_shell_tail (P:=fun n => (D n).scale)
    h.cap rad (fun n => mul_pos hc (rp n)) ratio b i unit hl
  let T : E → E := fun x => c⁻¹ • (x-p)
  have dt : ContDiff ℝ (⊤ : ℕ∞) T := (contDiff_const (c:=c⁻¹)).smul (contDiff_id.sub contDiff_const)
  refine read_source_patch (p:=p) ha src ok hs h1 (fun _ => rfl) dt (by simp [T])
    (F:=fun v => (c^(ν+2))⁻¹ • v) ((contDiff_const (c:=(c^(ν+2))⁻¹)).smul contDiff_id) ?_
  exact fun n hn x hx => read_shell (p:=p) hc (rp n) hn x hx (ν+2) (f n)

theorem outer_source_at (ha : 0 ≤ α) (src : ∀ n, SourceCharts (D n).scale ν α (f n) 1)
    (h : Shrinking D) (hp : p ∈ Exterior.domain) :
    SourceAt p α (fun n => onCover (f n)) := by
  obtain ⟨r,hr,h1,ok⟩ := admissible_window_tail (P:=fun n => (D n).scale)
    (t:=wrap p) h.cut hp
  let T := fun x : E => x-p
  have dt : ContDiff ℝ (⊤ : ℕ∞) T := contDiff_id.sub contDiff_const
  refine read_source_patch (p:=p) ha src ok hr h1 (fun _ => rfl) dt (sub_self p)
    (F:=id) contDiff_id ?_
  intro n fit x hx
  obtain ⟨z,hz,_⟩ := fit _ hx
  have dom : complexCoordinates (x-p) ∈ windowDomain (wrap p) := hz ▸ z.property
  have atx : torusPoint (wrap p) (x-p) = wrap x := by rw [torusPoint,wrap_sub]; abel
  funext j
  change onCover (f n) x j = windowReal (wrap p) (f n) j (x-p)
  rw [windowReal_at_torusPoint _ _ _ _ dom,atx]
  rfl

end Physical
end Ricci5.Kummer.Concentration
