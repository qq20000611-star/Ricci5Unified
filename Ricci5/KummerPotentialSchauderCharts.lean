import Ricci5.KummerPotentialDifferentialBound
import Ricci5.KummerPotentialSeries
import Ricci5.KummerAllQuadraticScales

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Ordinary two-jet bounds for every smooth potential in a single
open chart at each point, at fixed background scale, with only the true
scalar forcing on the right. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight Forms

theorem chart_second_component {F : E → ℝ} {x : E} (sm : ContDiffAt ℝ (⊤:ℕ∞) F x) (j i : I) :
    LocalMetric.partialDeriv (LocalMetric.partialDeriv F j) i x=
      fderiv ℝ (fderiv ℝ F) x (Pi.single i 1) (Pi.single j 1) := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1 : E)
  have df := (sm.fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiableAt (by norm_num)
  have dv := ev.hasFDerivAt.comp x df.hasFDerivAt
  change fderiv ℝ (ev ∘ fderiv ℝ F) x (Pi.single i 1)=_
  rw [dv.fderiv]; rfl

theorem potential_schauder_holder_charts {α : ℝ} (hα : 0<α) (hu : α<1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ) (ok : Admissible P h c)
        (ne : Nonempty (patchIndex c).domain) (z : E) (K : ℝ),
        0<h ∧ h≤1 ∧ z∈closedBall (0:E) (h/4) ∧ @realizedChart _ P c h ok ne z=y ∧
        0≤K ∧ ∀ {f : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → ∀ {B : ℝ}, 0≤B →
          ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P f) B → ∀ x∈ball (0:E) (h/2),
          let v := f ∘ @realizedChart _ P c h ok ne
          ‖fderiv ℝ v x‖≤K*B ∧ ‖fderiv ℝ (fderiv ℝ v) x‖≤K*B ∧ ∀ y∈ball (0:E) (h/2),
            ‖fderiv ℝ (fderiv ℝ v) x-fderiv ℝ (fderiv ℝ v) y‖≤K*B*‖x-y‖^α := by
  let δ : ℝ := -(1/4)
  obtain ⟨ε,d,C₀,C₁,he,hd,h₀,h₁,charts⟩ := uniform_scalar_schauder (δ:=δ) (by norm_num [δ]) (by norm_num [δ]) hα hu
  obtain ⟨r,hr,data⟩ := eighth_radius_data he
  refine ⟨r,hr,?_⟩
  intro R hR P ha hs y
  obtain ⟨_,small,a1,aS,se,_⟩ := data R hR P ha hs
  obtain ⟨D,dp,first⟩ := physical_partial_from_mass a1 aS se δ
  obtain ⟨c,h,dh,h1,ok,⟨z,hz,atc⟩,est⟩ := charts P small y
  have hp := hd.trans_le dh
  have zh : z∈closedBall (0:E) h := closedBall_subset_closedBall (by linarith : h/4≤h) hz
  obtain ⟨p,_,_,_⟩ := physicalParameter ok zh
  letI : Nonempty (patchIndex c).domain := ⟨p⟩
  have gp := patchGain_pos ok δ
  let J := patchGain P δ c/2
  have jp : 0<J := half_pos gp
  let K := max (4*(D*C₀)) (16*(C₁/J))
  have kp : 0≤K := (show 0≤4*(D*C₀) by positivity).trans (le_max_left _ _)
  refine ⟨c,h,ok,inferInstance,z,K,hp,h1,hz,atCoordinate_unique (realized_point ok zh) atc,kp,?_⟩
  intro f hf B b0 bd x hx
  have cc : x∈closedBall (0:E) (h/2) := ball_subset_closedBall hx
  have xx : x∈ball (0:E) h := ball_subset_ball (by linarith : h/2≤h) hx
  have xc := ball_subset_closedBall xx
  let v := f ∘ realizedChart ok
  have sm := pulled_potential_smooth ok xc hf
  obtain ⟨massBd,gr⟩ := est hf b0 bd
  have val (j : I) : |LocalMetric.partialDeriv v j x|≤D*(C₀*B) :=
    first h1 ok hf (mul_nonneg h₀.le b0) massBd x xc j
  have rows (i j : I) : |fderiv ℝ (fderiv ℝ v) x (Pi.single i 1) (Pi.single j 1)|≤(C₁/J)*B := by
    have bd' := (gr j i).1 x cc
    rw [pulled_potential_hessian ok xx hf j i,abs_mul,abs_of_pos jp,chart_second_component sm] at bd'
    have q := (le_div_iff₀ jp).mpr (by simpa only [mul_comm J] using bd' :
      |fderiv ℝ (fderiv ℝ v) x (Pi.single i 1) (Pi.single j 1)| * J≤C₁*B)
    exact q.trans_eq (by ring)
  refine ⟨(chart_linear_norm _ (show 0≤D*(C₀*B) by positivity) val).trans ?_,
    (chart_bilinear_norm _ (show 0≤(C₁/J)*B by positivity) rows).trans ?_,?_⟩
  · exact (show 4*(D*(C₀*B))=(4*(D*C₀))*B by ring).trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) b0)
  · exact (show 16*((C₁/J)*B)=(16*(C₁/J))*B by ring).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) b0)

  · intro y hy
    have yy : y∈ball (0:E) h := ball_subset_ball (by linarith : h/2≤h) hy
    have sy := pulled_potential_smooth ok (ball_subset_closedBall yy) hf
    let d := ‖x-y‖^α
    have d0 : 0≤d := Real.rpow_nonneg (norm_nonneg _) _
    have osc (i j : I) : |((fderiv ℝ (fderiv ℝ v) x-fderiv ℝ (fderiv ℝ v) y)
        (Pi.single i 1)) (Pi.single j 1)|≤(C₁/J)*B*d := by
      have q := (gr j i).2 x cc y (ball_subset_closedBall hy)
      rw [pulled_potential_hessian ok xx hf,pulled_potential_hessian ok yy hf,
        ←mul_sub,abs_mul,abs_of_pos jp,chart_second_component sm,chart_second_component sy] at q
      simp only [ContinuousLinearMap.sub_apply]
      apply (le_div_iff₀ jp).mpr (by simpa only [mul_comm J] using q) |>.trans_eq
      ring
    have b := chart_bilinear_norm _ (show 0≤(C₁/J)*B*d by positivity) osc
    exact b.trans ((show 16*((C₁/J)*B*d)=(16*(C₁/J))*B*d by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) b0) d0))

theorem potential_schauder_charts {α : ℝ} (hα : 0<α) (hu : α<1) :
    ∃ r : ℝ, 0<r ∧ ∀ R∈Ioo (0:ℝ) r, ∀ P : BackgroundScale, P.a=R^8 → P.S=R^2 →
      ∀ y : Resolved, ∃ (c : LocalPatch) (h : ℝ) (ok : Admissible P h c)
        (ne : Nonempty (patchIndex c).domain) (z : E) (K : ℝ),
        0<h ∧ h≤1 ∧ z∈closedBall (0:E) (h/4) ∧ @realizedChart _ P c h ok ne z=y ∧
        0≤K ∧ ∀ {f : Resolved → ℝ}, ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f → ∀ {B : ℝ}, 0≤B →
          ScalarForcingBound P (-(1/4):ℝ) α (mongeLinear P f) B → ∀ x∈ball (0:E) (h/2),
          let v := f ∘ @realizedChart _ P c h ok ne
          ‖fderiv ℝ v x‖≤K*B ∧ ‖fderiv ℝ (fderiv ℝ v) x‖≤K*B := by
  obtain ⟨r,hr,cover⟩ := potential_schauder_holder_charts hα hu
  refine ⟨r,hr,?_⟩
  intro R hR P ha hs y
  obtain ⟨c,h,ok,ne,z,K,hp,h1,hz,hy,hK,H⟩ := cover R hR P ha hs y
  refine ⟨c,h,ok,ne,z,K,hp,h1,hz,hy,hK,?_⟩
  intro f hf B b0 bd x hx
  exact ⟨(H hf b0 bd x hx).1,(H hf b0 bd x hx).2.1⟩

end Ricci5.Kummer.Variational
