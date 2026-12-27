import Ricci5.KummerChartCompactness
import Ricci5.KummerExteriorWirtinger

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passing the actual two complex Hodge rows to a rescaled limit on a fixed
affine chart, including a basepoint which moves with the sequence. -/
noncomputable section
open Filter Topology Function
namespace Ricci5.Kummer.ChartCompactness
open CanonicalForm Wirtinger

def wirtingerJet (b : Bool) (i j : Fin 2) (D : C2 →L[ℝ] C2) : ℂ :=
  (1/2)*(component (D (axis i)) j+sign b*component (D (Complex.I • axis i)) j)

def hodgeRows (A : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) : C2 :=
  (wirtingerJet false 0 1 D-wirtingerJet false 1 0 D,
   ∑ b, ∑ i, A i b*wirtingerJet true b i D)

theorem hodgeRows_continuous :
    Continuous (fun z : (Fin 2 → Fin 2 → ℂ) × (C2 →L[ℝ] C2) => hodgeRows z.1 z.2) := by
  have cj' (i : Fin 2) : Continuous (fun v : C2 => component v i) := by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have jet (b : Bool) (i j : Fin 2) : Continuous (wirtingerJet b i j) := by
    exact continuous_const.mul (((cj' j).comp (ContinuousLinearMap.apply ℝ C2 (axis i)).continuous).add
      (continuous_const.mul ((cj' j).comp (ContinuousLinearMap.apply ℝ C2 (Complex.I • axis i)).continuous)))
  have coeff (i b : Fin 2) : Continuous (fun z : (Fin 2 → Fin 2 → ℂ) × (C2 →L[ℝ] C2) => z.1 i b) := by fun_prop
  apply Continuous.prodMk
  · exact ((jet false 0 1).comp continuous_snd).sub ((jet false 1 0).comp continuous_snd)
  · exact continuous_finset_sum _ fun b _ => continuous_finset_sum _ fun i _ =>
      (coeff i b).mul ((jet true b i).comp continuous_snd)

def coordinates (w : Vec) (x : C2) : C2 := ((w 0).val x,(w 1).val x)

theorem hodgeRows_smooth (H : Mat) (w : Vec) (p : C2) :
    hodgeRows (fun i b => (H i b).val p) (fderiv ℝ (coordinates w) p)=
      ((curl w).val p,(Wirtinger.gauge H w).val p) := by
  have hd : fderiv ℝ (coordinates w) p=(fderiv ℝ (w 0).val p).prod (fderiv ℝ (w 1).val p) :=
    ((diff (w 0) p).hasFDerivAt.prodMk (diff (w 1) p).hasFDerivAt).fderiv
  have e (b : Bool) (i j : Fin 2) :
      wirtingerJet b i j (fderiv ℝ (coordinates w) p)=(W b (axis i) (w j)).val p := by
    rw [hd]; fin_cases j <;> rfl
  simp only [hodgeRows,e,curl,Wirtinger.gauge,Fin.sum_univ_two,add_apply,mul_apply,sub_apply]

private theorem binary_limit {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] (F : X × Y → Z) (hF : Continuous F)
    {u : ℕ → X} {v : ℕ → Y} {x : X} {y : Y} {z : Z}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (hz : Tendsto (fun n => F (u n,v n)) atTop (𝓝 z)) : F (x,y)=z := by
  have he := (hF.tendsto (x,y)).comp (hu.prodMk_nhds hv)
  exact tendsto_nhds_unique he hz

theorem hodgeRows_limit {A : ℕ → Fin 2 → Fin 2 → ℂ} {H : Fin 2 → Fin 2 → ℂ}
    {D : ℕ → (C2 →L[ℝ] C2)} {d : C2 →L[ℝ] C2}
    (hA : Tendsto A atTop (𝓝 H)) (hd : Tendsto D atTop (𝓝 d))
    (hr : Tendsto (fun n => hodgeRows (A n) (D n)) atTop (𝓝 0)) : hodgeRows H d=0 := by
  exact binary_limit (fun z : (Fin 2 → Fin 2 → ℂ) × (C2 →L[ℝ] C2) => hodgeRows z.1 z.2)
    hodgeRows_continuous (u:=A) (v:=D) (x:=H) (y:=d) (z:=0) hA hd hr

/-- Local equicontinuity and pointwise bounds on the coefficients
and their first derivatives give a nonzero C¹ solution of the two limit
rows whenever the residual tends to zero and the marked values stay large. -/
theorem extract_hodge_chart (u : ℕ → C(C2,C2)) (D : ℕ → C(C2,C2 →L[ℝ] C2))
    (hd : ∀ n x, HasFDerivAt (u n) (D n x) x)
    {α : ℝ} (hα : 0<α) (bu : LocalHolderBounds u α) (bD : LocalHolderBounds D α)
    {A : ℕ → C2 → Fin 2 → Fin 2 → ℂ} {H : C2 → Fin 2 → Fin 2 → ℂ}
    (hA : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (H x)))
    (hr : ∀ x, Tendsto (fun n => hodgeRows (A n x) (D n x)) atTop (𝓝 0))
    {x : ℕ → C2} {p : C2} (hx : Tendsto x atTop (𝓝 p))
    {s : ℕ → ℝ} {s₀ c : ℝ} (hs : Tendsto s atTop (𝓝 s₀)) (hc : 0<c)
    (hn : ∀ᶠ n in atTop, c≤s n*‖u n (x n)‖) :
    ∃ (v : C(C2,C2)) (d : C(C2,C2 →L[ℝ] C2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 v) ∧ Tendsto (D ∘ φ) atTop (𝓝 d) ∧ v p≠0 ∧
      ∀ y, HasFDerivAt v (d y) y ∧ hodgeRows (H y) (d y)=0 := by
  obtain ⟨v,d,φ,hm,hv,hd',hvd⟩ := extract_first_derivatives u D hd (bu.equicont hα) (bD.equicont hα) bu.pointBound bD.pointBound
  have ht : Tendsto φ atTop atTop := hm.tendsto_atTop
  have hn' : v p≠0 := marked_nonzero (u:=u ∘ φ) (x:=x ∘ φ) (s:=s ∘ φ) hv
    (hx.comp ht) (hs.comp ht) hc (ht.eventually hn)
  refine ⟨v,d,φ,hm,hv,hd',hn',?_⟩
  intro y
  have hdy : Tendsto (fun n => D (φ n) y) atTop (𝓝 (d y)) :=
    (continuous_eval_const y).continuousAt.tendsto.comp hd'
  exact ⟨hvd y,hodgeRows_limit ((hA y).comp ht) hdy ((hr y).comp ht)⟩

end Ricci5.Kummer.ChartCompactness
