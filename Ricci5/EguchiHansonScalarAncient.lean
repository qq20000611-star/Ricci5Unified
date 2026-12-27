import Ricci5.EguchiHansonAncientComparison

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The scalar heat equation, hence also a scalar trace equation, has
no nonzero ancient solution uniformly bounded and decaying at the end. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

variable {a c s T l u L η D δ z₀ : ℝ} {f : Quantity}


def AncientSubheat.earlier (h : AncientSubheat a c T f) {t : ℝ} (ht : t≤T) :
    AncientSubheat a c t f where
  ft := h.ft
  fz := h.fz
  fzz := h.fzz
  continuous i := (h.continuous i).mono (prod_mono_left (Iic_subset_Iic.mpr ht))
  glue r hr := h.glue r (hr.trans ht)
  dt r hr z i p := (h.dt r (hr.trans ht) z i p).mono (Iic_subset_Iic.mpr ht)
  dz r hr := h.dz r (hr.trans ht)
  dzz r hr := h.dzz r (hr.trans ht)
  smooth r hr := h.smooth r (hr.trans ht)
  pde r hr := h.pde r (hr.trans ht)

theorem AncientSubheat.nonpos (h : AncientSubheat a c T f) (ha : 0<a) (hc : 0≤c)
    (bound : UpperBound T f) (endDecay : VanishingEnd T f)
    (t : ℝ) (ht : t≤T) (z : ℝ) (i : Bool) (p : C2) : f t z i p≤0 := by
  obtain ⟨M,b⟩ := bound
  apply (h.earlier ht).terminal_nonpos ha hc ⟨M,fun r hr => b r (hr.trans ht)⟩
  intro ε he
  obtain ⟨R,d⟩ := endDecay ε he
  exact ⟨R,fun r hr => d r (hr.trans ht)⟩

def AncientSubheat.neg (h : AncientSubheat a c T f)
    (e : ∀ t≤T, ∀ z i p, h.ft t z i p=c*h.fzz t z i p+lap a (f t z i) p) :
    AncientSubheat a c T (fun t z i p => -f t z i p) where
  ft t z i p := -h.ft t z i p
  fz t z i p := -h.fz t z i p
  fzz t z i p := -h.fzz t z i p
  continuous i := (h.continuous i).neg
  glue t ht z i p ne := congrArg Neg.neg (h.glue t ht z i p ne)
  dt t ht z i p := (h.dt t ht z i p).neg
  dz t ht z i p := (h.dz t ht z i p).neg
  dzz t ht z i p := (h.dzz t ht z i p).neg
  smooth t ht z i := (h.smooth t ht z i).neg
  pde t ht z i p := by
    have eq : lap a (fun y => -f t z i y) p = -lap a (f t z i) p := by
      have u := lap_add_scaled (f:=fun _ : C2 => (0:ℝ)) contDiff_const
        (h.smooth t ht z i) (-1) a p
      have v : lap a (fun _ => 0) p=0 := by simp [lap,lineLevi]
      rw [v] at u
      simpa using! u
    rw [eq,e t ht z i p]
    exact le_of_eq (by ring)

theorem ancient_scalar_zero (ha : 0<a) (hc : 0≤c) (h : AncientSubheat a c T f)
    (e : ∀ t≤T, ∀ z i p, h.ft t z i p=c*h.fzz t z i p+lap a (f t z i) p)
    (bound : UpperBound T (fun t z i p => |f t z i p|))
    (decay : VanishingEnd T (fun t z i p => |f t z i p|)) :
    ∀ t≤T, ∀ z i p, f t z i p=0 := by
  obtain ⟨M,b⟩ := bound
  have x (g : Quantity) (l : ∀ t z i p, g t z i p≤|f t z i p|) :
      UpperBound T g ∧ VanishingEnd T g := by
    refine ⟨⟨M,fun t ht z i p => (l t z i p).trans (b t ht z i p)⟩,?_⟩
    intro ε he
    obtain ⟨R,d⟩ := decay ε he
    exact ⟨R,fun t ht z i p m => (l t z i p).trans (d t ht z i p m)⟩
  obtain ⟨b₁,d₁⟩ := x f (fun _ _ _ _ => le_abs_self _)
  obtain ⟨b₂,d₂⟩ := x (fun t z i p => -f t z i p) (fun _ _ _ _ => neg_le_abs _)
  exact fun t ht z i p => le_antisymm (h.nonpos ha hc b₁ d₁ t ht z i p)
    (neg_nonpos.mp ((h.neg e).nonpos ha hc b₂ d₂ t ht z i p))

end Ricci5.Kummer.EHMaximum
