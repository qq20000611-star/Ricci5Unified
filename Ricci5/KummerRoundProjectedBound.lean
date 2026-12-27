import Ricci5.KummerRoundProjection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A finite derivative projection bounds the mixed pairing against the unprojected two-form. -/
noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1500000


variable {ι : Type*} (s : Finset ι) (w : ι → Wave) {u : Form}

theorem proj_pair (reg : Regular u) (proj : derivativeProjection s w u)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) π) :
    (∫ y in square, dot (form s w) (exterior u) (x,y)) =
      ∫ y in square, wedge (form s w) (x,y) := by
  have hi : x ∈ polar := Ioo_subset_Icc_self hx
  have f (j) := tor_cont (exterior_cont s w j) hi
  have g (j) := tor_cont (reg.cext j) hi
  have v (j) := tor_cont (form_cont s w j) hi
  have eq (j : Fin 3) :
      (∫ y in square, form s w j (x,y) * exterior u j (x,y)) =
      ∫ y in square, form s w j (x,y) * exterior (form s w) j (x,y) := by
    have h := synth_test s w (f j) (g j) (proj x hx j)
    fin_cases j
    · exact h (fun i => (w i).b.A x)
    · exact h (fun i => (w i).b.P x)
    · exact h (fun i => (w i).b.C x)
  have l (i) := tor_pair (v i) (g i)
  have r (i) := tor_pair (v i) (f i)
  unfold wedge dot
  rw [integral_add ((l 0).fun_add (l 1)) (l 2),integral_add (l 0) (l 1),
    integral_add ((r 0).fun_add (r 1)) (r 2),integral_add (r 0) (r 1),eq,eq,eq]

theorem tor_integral {f : Angle → ℝ} (hf : IntegrableOn f box) :
    IntegrableOn (fun x => ∫ y in square, f (x,y)) polar ∧
    integral f = ∫ x in polar, ∫ y in square, f (x,y) := by
  unfold integral
  rw [Measure.volume_eq_prod] at hf ⊢
  refine ⟨?_,setIntegral_prod f hf⟩
  unfold IntegrableOn at hf
  rw [←Measure.prod_restrict] at hf
  exact hf.integral_prod_left

theorem polar_interior : ∀ᵐ x ∂volume.restrict polar, x ∈ Ioo (0:ℝ) π := by
  rw [show volume.restrict polar = volume.restrict (Ioo (0:ℝ) π)
    from Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem mixed_bound (hs : SeriesOK s w) (reg : Regular u)
    (hi : IntegrableOn (density u) box) (proj : derivativeProjection s w u) :
    |integral (dot (form s w) (exterior u))| ≤ integral (density u) := by
  have l := tor_integral ((cont_dot (form_cont s w) reg.cext).integrableOn_compact compact_box)
  have r := tor_integral ((cont_dot (form_cont s w) (exterior_cont s w)).integrableOn_compact
    compact_box)
  have eq : integral (dot (form s w) (exterior u)) = integral (wedge (form s w)) := by
    rw [l.2,wedge,r.2]
    exact integral_congr_ae (polar_interior.mono (fun _ hx => proj_pair s w reg proj hx))
  rw [eq]
  apply (link_estimate s w hs).trans
  obtain ⟨fi,fe⟩ := tor_integral (density_int s w hs)
  obtain ⟨gi,ge⟩ := tor_integral hi
  rw [fe,ge]
  exact integral_mono_ae fi gi (polar_interior.mono (fun _ hx => proj_energy s w reg proj hx))

theorem mixed_limit {S : ℕ → Finset ι} {W : ℕ → ι → Wave}
    (reg : Regular u) (hi : IntegrableOn (density u) box)
    (hs : ∀ n, SeriesOK (S n) (W n)) (proj : ∀ n, derivativeProjection (S n) (W n) u)
    (conv : Tendsto (fun n => integral (dot (form (S n) (W n)) (exterior u))) atTop
      (𝓝 (integral (wedge u)))) :
    |integral (wedge u)| ≤ integral (density u) :=
  le_of_tendsto conv.abs (Eventually.of_forall fun n => mixed_bound _ _ (hs n) reg hi (proj n))


end Ricci5.EguchiHanson.Link.Mode
