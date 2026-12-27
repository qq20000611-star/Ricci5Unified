import Ricci5.KummerConeSelection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Extraction on entire model domains from one physical weighted bound
and local equicontinuity on tails. The two cap charts share one subsequence. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular ChartCompactness

theorem cap_fields {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M : ℝ} (b : Tip)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n))
    (eqc : ∀ s, TailEquicontinuous (fun n => capNormal (P n).a δ (u n) b s)) :
    ∃ (φ : ℕ → ℕ) (w : Bool → C2 → C2), StrictMono φ ∧
      (∀ s, ConvergesAround (fun n => capNormal (P (φ n)).a δ (u (φ n)) b s) (w s)) ∧ HodgeOverlap.Agree w ∧
      ∀ s z, HodgeOverlap.affineDualSquare 1 z (w s z)≤M*(1+fibreSquare z)^(δ/2) := by
  let f s n:=capNormal (P n).a δ (u n) b s
  obtain ⟨ψ,v₀,hm,h₀,_,_⟩:=extract_on_tails (f false) (cap_point_bound ha sep hb b false) (eqc false)
  obtain ⟨ξ,v₁,hξ,h₁,_,_⟩:=extract_on_tails (f true ∘ ψ)
    (fun x => (cap_point_bound ha sep hb b true x).imp fun R h => hm.tendsto_atTop.eventually h) ((eqc true).subseq hm)
  let w : Bool → C2 → C2 := fun s => if s then v₁ else v₀
  let φ:=ψ ∘ ξ
  have mono : StrictMono φ := hm.comp hξ
  have H (s : Bool) : ConvergesAround (fun n => capNormal (P (φ n)).a δ (u (φ n)) b s) (w s) := by
    cases s
    · exact h₀.subseq hξ
    · exact h₁
  have pt:=fun s z => (H s).pointwise z
  exact ⟨φ,w,mono,H,cap_limit_agrees (b:=fun _ => b) (ha.comp mono.tendsto_atTop) pt,
    cap_limit_weight (P:=P ∘ φ) (u:=u ∘ φ) (b:=fun _ => b) (ha.comp mono.tendsto_atTop)
      (sep.comp mono.tendsto_atTop) (fun n => hb _) pt⟩

def extendPunctured (w : PuncturedLift → C2) (z : C2) := if h : z≠0 then w ⟨z,h⟩ else 0

theorem cone_field {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M : ℝ} (b : Tip)
    (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n,0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (eqc : TailEquicontinuous (fun n => puncturedCoeffs (r n) δ (u n) b)) :
    ∃ (φ : ℕ → ℕ) (w : PuncturedLift → C2), StrictMono φ ∧
      ConvergesAround (fun n => puncturedCoeffs (r (φ n)) δ (u (φ n)) b) w ∧
      (∀ s z, lead s z≠0 → Tendsto (fun n => coneNormal (r (φ n)) δ (u (φ n)) b s z) atTop (𝓝 (extendPunctured w z))) ∧
      ∀ z : PuncturedLift, flatNorm (w z)≤M*(flatNorm z.val)^δ := by
  letI : Nonempty PuncturedLift:=⟨⟨(1,0),by simp⟩⟩
  obtain ⟨φ,w,hm,H,_,_⟩:=extract_on_tails _ (fun z : PuncturedLift => cone_point_bound hr rp ha hb b (sideOf z) z.val (sideOf_valid z)) eqc
  have pt (s : Bool) (z : C2) (hl : lead s z≠0) : Tendsto (fun n => coneNormal (r (φ n)) δ (u (φ n)) b s z)
      atTop (𝓝 (extendPunctured w z)) := by
    have nz : z≠0 := by rintro rfl; cases s <;> exact hl rfl
    let p : PuncturedLift:=⟨z,nz⟩
    have eqn:=punctured_eq_eventually (P:=P ∘ φ) (hr.comp hm.tendsto_atTop) (fun n => rp (φ n)) δ (u ∘ φ) b
      (z:=fun _ => p) tendsto_const_nhds s (fun _ => hl)
    simpa only [extendPunctured,dif_pos nz,p,comp_apply] using (H.pointwise p).congr' eqn
  refine ⟨φ,w,hm,H,pt,fun z => ?_⟩
  have h:=shell_limit_weight (P:=P ∘ φ) (r:=r ∘ φ) (u:=u ∘ φ) (b:=fun _ => b)
    (hr.comp hm.tendsto_atTop) (fun n => rp (φ n)) (ha.comp hm.tendsto_atTop) (fun n => hb (φ n)) (sideOf_valid z)
    (pt (sideOf z) z.val (sideOf_valid z))
  have nz : z.val≠0 := z.property
  simpa only [extendPunctured,dif_pos nz] using h

theorem regular_field {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M : ℝ} (o : RegularLift)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (eqc : TailEquicontinuous (fun n (z : RegularLift) => torusCoeffs (u n) z.val)) :
    ∃ (φ : ℕ → ℕ) (w : RegularLift → C2), StrictMono φ ∧
      ConvergesAround (fun n (z : RegularLift) => torusCoeffs (u (φ n)) z.val) w ∧
      (∀ z : RegularLift, flatNorm (w z)≤M*(base (quotientPoint z.val))^δ) ∧
      ∀ z t : RegularLift, t.val= -z.val → w t= -w z := by
  letI : Nonempty RegularLift:=⟨o⟩
  obtain ⟨φ,w,hm,H,_,_⟩:=extract_on_tails _ (fun z : RegularLift => torus_point_bound ha hS hb z.val z.property) eqc
  refine ⟨φ,w,hm,H,fun z => torus_limit_weight (P:=P ∘ φ) (u:=u ∘ φ) (ha.comp hm.tendsto_atTop)
    (hS.comp hm.tendsto_atTop) (fun n => hb (φ n)) (regular_of_not_half z.property) (H.pointwise z),?_⟩
  intro z t ht
  apply tendsto_nhds_unique (H.pointwise t)
  exact (H.pointwise z).neg.congr fun n => by
    change -torusCoeffs (u (φ n)) z.val=torusCoeffs (u (φ n)) t.val
    rw [ht,torus_coeffs_odd _ (regular_of_not_half z.property)]

end Ricci5.Kummer.Concentration
