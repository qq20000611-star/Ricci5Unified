import Ricci5.KummerForcingCompactness
import Ricci5.KummerCompactRowBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Physical cubes containing a given marked point, with derivative
control on an inner cube. The chart sequence is chosen from geometry
before testing it on any smooth sections. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder

def AtCoordinate (P : BackgroundScale) (y : Resolved) (x : E) : LocalPatch → Prop
  | .core b s p => ∃ f : affineDomain, chartParam b s f=y ∧ CapHodgeScale.linear P.a (CenteredCap.location p x)=f.val
  | .shell b s r z => ∃ f : affineDomain, chartParam b s f=y ∧ encodeFlat s (r • location z x)=f.val
  | .window t => ∃ q : windowDomain t, windowParam t q=y ∧ complexCoordinates x=q.val

def GradientBound (P : BackgroundScale) (δ α : ℝ) (u : OneForm) (c : LocalPatch) (h A : ℝ) : Prop :=
  ∀ j i, CubeBound (chartGrad (c.values P δ u) j i) (h/2) α A

theorem GradientBound.mono {P δ α u c h H A B} (bound : GradientBound P δ α u c H A) (size : h≤H)
    (constant : A≤B) : GradientBound P δ α u c h B := by
  intro j i
  have m := ((bound j i).mono constant)
  have sub := closedBall_subset_closedBall (x:=(0:E)) (div_le_div_of_nonneg_right size (by norm_num : (0:ℝ)≤2))
  exact ⟨fun x hx => m.1 x (sub hx),fun x hx y hy => m.2 x (sub hx) y (sub hy)⟩

private theorem remove_scale {f : E → ℝ} {h α A : ℝ} (hp : 0<h)
    (H : ScaledBounds f (closedBall 0 (h/2)) h α A) : CubeBound f (h/2) α (max (A/h) (A/h^(1+α))) := by
  have pr := Real.rpow_pos_of_pos hp (1+α)
  refine ⟨fun x hx => ((le_div_iff₀ hp).mpr (by simpa only [mul_comm h] using H.1 x hx)).trans (le_max_left _ _),?_⟩
  intro x hx y hy
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (A/h) (A/h^(1+α))) (Real.rpow_nonneg (norm_nonneg _) _))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ pr).mpr (by simpa only [mul_comm (h^(1+α))] using H.2 x hx y hy)

private theorem bounded_cube_tail {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ α h w : ℝ} {c : ℕ → LocalPatch}
    (hu : ∀ n, SmoothInCharts (u n)) (data : ∀ n, ForcingBound (P n) δ α (physicalForcing (P n) δ (u n)) 1)
    (hh : 0<h) (h1 : h≤1) (weight : ∀ n, rowWeight δ h (c n)=w)
    (ok : ∀ᶠ n in atTop, Admissible (P n) h (c n)) :
    ∀ᶠ n in atTop, (c n).regularOn (P n) (u n) h ∧ ∀ k,
      HolderOn ((c n).rows (P n) δ (u n) k) (closedBall 0 h) α (1/(w*h^α)) :=
  ok.mono fun n hn => ⟨(hu n).regular hn,fun k => by simpa only [weight,physicalForcing] using ((data n) _ _ hh h1 hn k).2⟩

def ChartSelection (P : ℕ → BackgroundScale) (y : ℕ → Resolved) (δ α M : ℝ) : Prop :=
  ∃ (c : ℕ → LocalPatch) (x : ℕ → E) (d : ℝ), 0<d ∧ d≤1 ∧ Tendsto x atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, Admissible (P n) d (c n) ∧ AtCoordinate (P n) (y n) (x n) (c n)) ∧
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (u : ℕ → OneForm), (∀ n, SmoothInCharts (u n)) →
      (∀ n, Bounded (P (φ n)) δ M (u n)) → (∀ n, ForcingBound (P (φ n)) δ α (physicalForcing (P (φ n)) δ (u n)) 1) →
      ∃ h A : ℝ, 0<h ∧ ∀ᶠ n in atTop, GradientBound (P (φ n)) δ α (u n) (c (φ n)) h A

theorem cap_chart_selection {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {δ α M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hα : 0<α) (hα' : α<1) (mark : CapMarks P y) : ChartSelection P y δ α M := by
  obtain ⟨b,s,z,p,conv,sites⟩ := mark
  refine ⟨fun _ => .core b s p,fun n => centeredCoordinates p (z n),capTestRadius p,
    capTestRadius_pos p,capTestRadius_le_one p,?_,?_,?_⟩
  · simpa only [Function.comp_def,centered_coordinates_zero] using ((centered_coordinates_continuous p).tendsto p).comp conv
  · filter_upwards [admissible_core_tail ha sep b s p] with n hn
    obtain ⟨f,point,coord,_⟩ := sites n
    exact ⟨hn,f,point,by rw [locate_coordinates]; exact coord⟩
  · intro φ hm u hu mass data
    have ah := ha.comp hm.tendsto_atTop
    have rel := sep.comp hm.tendsto_atTop
    have rows : PhysicalCapRows (P ∘ φ) δ α u b s := by
      intro q
      have hq := capTestRadius_pos q
      exact ⟨capTestRadius q,1/(1*(capTestRadius q)^α),hq,by positivity,
        bounded_cube_tail hu data hq (capTestRadius_le_one q) (w:=1) (fun _ => rfl)
          (admissible_core_tail (P:=P ∘ φ) ah rel b s q)⟩
    obtain ⟨h,A,hh,_,bd⟩ := cap_local_derivatives (P:=P ∘ φ) ah rel mass hα hα' b s p rows.normalized
    exact ⟨h,_,hh,bd.mono fun n v j i => remove_scale hh (v.2 j i)⟩

theorem shell_chart_selection {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {δ α M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hα : 0<α) (hα' : α<1) (mark : ConeMarks P y) :
    ChartSelection P y δ α M := by
  obtain ⟨b,s,r,z,p,hr,ratio,conv,unit,lead,sites⟩ := mark
  have rp n := (sites n).1
  obtain ⟨d,hd,h1,ok⟩ := admissible_shell_tail ha hr rp ratio b s unit lead
  let x (n : ℕ) := complexCoordinates.symm (z n-p)
  have at0 : complexCoordinates.symm (0:C2)=0 := by apply complexCoordinates.injective; rw [Homeomorph.apply_symm_apply]; rfl
  refine ⟨fun n => .shell b s (r n) p,x,d,hd,h1,?_,?_,?_⟩
  · simpa only [Function.comp_def,x,sub_self,at0] using (complexCoordinates.symm.continuous.tendsto (p-p)).comp (conv.sub_const p)
  · filter_upwards [ok] with n hn
    obtain ⟨_,_,_,f,point,coord⟩ := sites n
    have loc : location p (x n)=z n := by
      rw [shell_location]; change p+complexCoordinates (complexCoordinates.symm (z n-p))=z n
      rw [Homeomorph.apply_symm_apply,add_sub_cancel]
    exact ⟨hn,f,point,by rw [loc]; exact coord⟩
  · intro φ hm u hu mass data
    have rows : PhysicalShellRows (P ∘ φ) (r ∘ φ) δ α u b s p := by
      exact ⟨d,_,hd,by positivity,bounded_cube_tail hu data hd h1 (w:=1) (fun _ => rfl) (hm.tendsto_atTop.eventually ok)⟩
    have mid : p∈centers := by change 1/2≤flatNorm p ∧ flatNorm p≤2; rw [unit]; norm_num
    obtain ⟨h,A,hh,_,_,bd⟩ := shell_derivative_bounds (P:=P ∘ φ) (r:=r ∘ φ) (hr.comp hm.tendsto_atTop)
      (fun n => rp (φ n)) (ratio.comp hm.tendsto_atTop) mass b s mid lead hα hα' rows
    exact ⟨h,_,hh,bd.mono fun n v j i => remove_scale hh (v.2 j i)⟩

theorem window_chart_selection {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {δ α M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hα : 0<α) (hα' : α<1) (mark : FlatMarks P y) : ChartSelection P y δ α M := by
  obtain ⟨t,p,conv,reg,sites⟩ := mark
  obtain ⟨d,hd,h1,ok⟩ := admissible_window_tail hS reg
  let x (n : ℕ) := centered (t n-p)
  have diff : Tendsto (fun n => t n-p) atTop (𝓝 0) := by simpa using conv.sub_const p
  have orig : centered 0=0 := centered_origin_eq
  have xlim : Tendsto x atTop (𝓝 0) := by simpa only [x,Function.comp_def,orig] using (continuous_centered.tendsto 0).comp diff
  refine ⟨fun _ => .window p,x,d,hd,h1,xlim,?_,?_⟩
  · filter_upwards [ok,xlim.eventually (closedBall_mem_nhds 0 hd),diff.eventually
      (closedBall_mem_nhds 0 (by norm_num : (0:ℝ)<1/4))] with n hn hx ht
    obtain ⟨q,coord,_⟩ := hn (x n) hx
    have wrapX : wrap (x n)=t n-p := FlatHodge.wrap_centered_quarter (mem_closedBall_zero_iff.mp ht)
    have down : blowdown (windowParam p q)=blowdown (y n) := by
      change quotientPoint (p+periods q.val)=_
      rw [coord,periods_complexCoordinates,wrapX,add_sub_cancel,(sites n).1]
    exact ⟨hn,q,eq_of_regular_blowdown (window_regular p q) down,coord.symm⟩
  · intro φ hm u hu mass data
    have rows : PhysicalWindowRows (P ∘ φ) δ α u := by
      intro v hv
      obtain ⟨e,he,e1,good⟩ := admissible_window_tail (P:=P ∘ φ) (hS.comp hm.tendsto_atTop) hv
      have wp := rowWeight_pos δ he (.window v)
      exact ⟨e,_,he,one_div_nonneg.mpr (mul_pos wp (Real.rpow_pos_of_pos he α)).le,
        bounded_cube_tail hu data he e1 (fun _ => rfl) good⟩
    obtain ⟨h,A,hh,_,_,bd⟩ := regular_window_derivative_bounds (P:=P ∘ φ) (ha.comp hm.tendsto_atTop)
      (hS.comp hm.tendsto_atTop) mass hα hα' rows reg
    exact ⟨h,_,hh,bd.mono fun n v j i => remove_scale hh (v.2 j i)⟩

end Ricci5.Kummer.Concentration
