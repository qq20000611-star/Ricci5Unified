import Ricci5.KummerTranslatedWindows
import Ricci5.KummerCapDerivativeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A fixed flat window around every regular point of the limiting torus.
The radius and zero-order estimate may depend on the point and are shared
by all sufficiently late members of the physical sequence. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder ChartCompactness

private theorem window_cube {t : Torus} (ht : t∉range halfPeriod) :
    ∃ d s : ℝ, 0<d ∧ 0<s ∧ ∀ x∈closedBall (0:E) d,
      ∃ f : windowDomain t, f.val=complexCoordinates x ∧
        ∀ b : Tip, 2*s<denominator b (blowdown (windowParam t f)) := by
  have reg := regular_of_not_half ht
  let Q := fun x : E => quotientPoint (torusPoint t x)
  have hQ : Continuous Q := continuous_quotient_mk'.comp (torusPoint_continuous t)
  have dpos (b : Tip) : 0 < denominator b (Q 0) := by
    have nonneg : 0≤denominator b (quotientPoint t) := denomAt_nonneg _
    simpa only [Q,torusPoint_zero] using
      lt_of_le_of_ne nonneg (Ne.symm ((regular_iff _).mp reg b))
  have all : ∀ᶠ z : ℝ × E in 𝓝 (0,0), ∀ b : Tip, 2*z.1<denominator b (Q z.2) := by
    apply eventually_all.mpr
    intro b
    exact (isOpen_lt (continuous_const.mul continuous_fst)
      ((continuous_denominator b).comp (hQ.comp continuous_snd))).mem_nhds
        (by simpa using dpos b)
  obtain ⟨R,hR,near⟩ := Metric.mem_nhds_iff.mp all
  let d := min (R/2) ((regularRadius t/shapeBound)/2)
  have hd : 0<d := lt_min (half_pos hR) (half_pos (div_pos (radius_pos_of_regular reg) shape_pos))
  have hsmall : d<R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have fit : d<regularRadius t/shapeBound := (min_le_right _ _).trans_lt
    (half_lt_self (div_pos (radius_pos_of_regular reg) shape_pos))
  refine ⟨d,d,hd,hd,?_⟩
  intro x hx
  have hnorm := mem_closedBall_zero_iff.mp hx
  have dom : complexCoordinates x∈windowDomain t := by
    change ‖toBasis (Hopf.pair (Hopf.first x) (Hopf.second x))‖<regularRadius t
    rw [Hopf.pair_first_second]
    exact (basis_bound x).trans_lt ((lt_div_iff₀' shape_pos).mp (hnorm.trans_lt fit))
  let f : windowDomain t := ⟨complexCoordinates x,dom⟩
  have qeq : blowdown (windowParam t f) = Q x := by
    change quotientPoint (t+periods (complexCoordinates x))=_
    rw [periods_complexCoordinates]; rfl
  refine ⟨f,rfl,?_⟩
  intro b
  rw [qeq]
  apply near (a:=(d,x)) _ b
  change max (dist d 0) (dist x 0)<R
  simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_pos hd,max_lt_iff] using
    (show d<R ∧ ‖x‖<R from ⟨hsmall,hnorm.trans_lt hsmall⟩)

/-- A fixed window around a regular torus center eventually lies wholly
in the flat part of each degenerating physical background. -/
theorem regular_window_exterior {P : ℕ → BackgroundScale} (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    {t : Torus} (ht : t∉range halfPeriod) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ n in atTop, ∀ x∈closedBall (0:E) h,
      ∃ q : windowDomain t, q.val=complexCoordinates x ∧ windowParam t q∈exterior (P n).S := by
  obtain ⟨h,s,hh,hs,H⟩ := window_cube ht
  refine ⟨h,hh,?_⟩
  filter_upwards [hS.eventually_lt_const hs] with n hn x hx
  obtain ⟨q,hq,distances⟩ := H x hx
  exact ⟨q,hq,fun b hbad => (distances b).not_ge (hbad.2.trans (by linarith))⟩

theorem regular_window_value_bound {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) {t : Torus} (ht : t∉range halfPeriod) :
    ∃ d U : ℝ, 0<d ∧ 0≤U ∧ (∀ x∈closedBall (0:E) d, complexCoordinates x∈windowDomain t) ∧
      ∀ᶠ n in atTop, ∀ j x, x∈closedBall (0:E) d → |windowReal t (u n) j x|≤U := by
  obtain ⟨d,s,hd,hs,cube⟩ := window_cube ht
  obtain ⟨l,v,hl,_,upper⟩ := outer_fourth_bounds hs
  have cont : ContinuousOn (fun z : ℝ => M*z^(δ/2)) (Icc l v) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun z hz => Or.inl (hl.trans_le hz.1).ne'))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image cont
  refine ⟨d,Real.sqrt (max B 0),hd,Real.sqrt_nonneg _,fun x hx => ?_,?_⟩
  · obtain ⟨f,eq,_⟩ := cube x hx
    exact eq ▸ f.property
  filter_upwards [ha.eventually_lt_const one_pos,hS.eventually_lt_const hs] with n an sn j x hx
  obtain ⟨f,eq,H⟩ := cube x hx
  let y := windowParam t f
  have exteriorS : y∈exterior s := fun b h => (H b).not_ge h.2
  have active : y∈exterior (P n).S := fun b h =>
    (H b).not_ge (h.2.trans (mul_le_mul_of_nonneg_left sn.le (by norm_num)))
  have interval := upper (P n).ha.le an.le y exteriorS
  have energy := (bounded_iff _ _ _ _).mp (hb n) y
  have frame := dual_in_frame (P n) ((ChartIndex.window t).atParam f) active (u n y)
  have rep := representative_at (u n) (.window t) f
  have val : sumSquares (windowReal t (u n)) x = dualSquare (P n) y (u n y) := by
    rw [windowReal_square,←eq,rep]
    exact frame.symm
  have localbound : sumSquares (windowReal t (u n)) x≤max B 0 :=
    val.le.trans (energy.trans ((hB (mem_image_of_mem _ interval)).trans (le_max_left _ _)))
  have single : (windowReal t (u n) j x)^2 ≤ sumSquares (windowReal t (u n)) x :=
    Finset.single_le_sum (f:=fun k => (windowReal t (u n) k x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (Real.le_sqrt (abs_nonneg _) (le_max_right _ _)).mpr (by simpa using single.trans localbound)

/-- Local smoothness in an actual window and local Hölder control of its
four physical Hodge rows. Both are only required on a tail at each center. -/
def PhysicalWindowRows (P : ℕ → BackgroundScale) (δ α : ℝ) (u : ℕ → OneForm) : Prop :=
  ∀ t : Torus, t∉range halfPeriod → ∃ h J : ℝ, 0<h ∧ 0≤J ∧ ∀ᶠ n in atTop,
    (LocalPatch.window t).regularOn (P n) (u n) h ∧
    ∀ k, HolderOn ((LocalPatch.window t).rows (P n) δ (u n) k) (closedBall 0 h) α J

def VanishingWindowRows (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm) : Prop :=
  ∀ t : Torus, t∉range halfPeriod → ∀ k,
    Tendsto (fun n => (LocalPatch.window t).rows (P n) δ (u n) k 0) atTop (𝓝 0)

theorem PhysicalWindowRows.subseq {P : ℕ → BackgroundScale} {δ α : ℝ} {u : ℕ → OneForm}
    (H : PhysicalWindowRows P δ α u) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    PhysicalWindowRows (P ∘ φ) δ α (u ∘ φ) := by
  intro t ht
  obtain ⟨h,J,hh,hJ,tail⟩ := H t ht
  exact ⟨h,J,hh,hJ,hm.tendsto_atTop.eventually tail⟩

theorem VanishingWindowRows.subseq {P : ℕ → BackgroundScale} {δ : ℝ} {u : ℕ → OneForm}
    (H : VanishingWindowRows P δ u) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    VanishingWindowRows (P ∘ φ) δ (u ∘ φ) :=
  fun t ht k => (H t ht k).comp hm.tendsto_atTop

theorem regular_window_derivative_bounds {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1)
    (rows : PhysicalWindowRows P δ α u) {t : Torus} (ht : t∉range halfPeriod) :
    ∃ r A : ℝ, 0<r ∧ 0≤A ∧ (∀ x∈closedBall (0:E) r, complexCoordinates x∈windowDomain t) ∧
      ∀ᶠ n in atTop, (∀ j x, x∈closedBall (0:E) (r/2) → DifferentiableAt ℝ (windowReal t (u n) j) x) ∧
        ∀ j i, ScaledBounds (chartGrad (windowReal t (u n)) j i) (closedBall 0 (r/2)) r α A := by
  obtain ⟨d,U,hd,hU,dom,values⟩ := regular_window_value_bound ha hS hb ht
  obtain ⟨e,J,he,hJ,tail⟩ := rows t ht
  obtain ⟨C,hC,estimate⟩ := local_chart_hodge hα hα'
  let r := min d e/3
  have hr : 0<r := div_pos (lt_min hd he) (by norm_num)
  have rd : r*3≤d := by dsimp [r]; linarith [min_le_left d e]
  have re : r*3≤e := by dsimp [r]; linarith [min_le_right d e]
  have hsmall : r/2 ≤ r*3 := by linarith
  refine ⟨r,C*(U+r^(1+α)*J),hr,mul_nonneg hC.le (add_nonneg hU (mul_nonneg (Real.rpow_nonneg hr.le _) hJ)),
    fun x hx => dom x (closedBall_subset_closedBall (show r≤d by linarith) hx),?_⟩
  filter_upwards [values,tail] with n val data
  obtain ⟨⟨O,ho,inside,sm⟩,control⟩ := data
  have inO : closedBall (0:E) (r*3)⊆O := (closedBall_subset_closedBall re).trans inside
  have bound := estimate O (windowReal t (u n)) 0 hr hU hJ ho inO sm
    (fun j x hx => val j x (closedBall_subset_closedBall rd hx))
    (fun k x hx y hy => control k x (closedBall_subset_closedBall re hx) y (closedBall_subset_closedBall re hy))
  exact ⟨fun j x hx => ((sm j x (inO (closedBall_subset_closedBall hsmall hx))).contDiffAt
    (ho.mem_nhds (inO (closedBall_subset_closedBall hsmall hx)))).differentiableAt (by simp),bound⟩

end Ricci5.Kummer.Concentration
