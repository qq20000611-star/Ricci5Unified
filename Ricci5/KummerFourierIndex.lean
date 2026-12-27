import Ricci5.KummerFourierMoments

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! Use one half of the frequency lattice and both real phases, except at the origin.
The initial zero amplitudes only encode indices. Expansion replaces them by the
computed angular integrals. -/

def zeroData : Data where
  A := fun _ => 0
  P := fun _ => 0
  C := fun _ => 0
  U := fun _ => 0
  V := fun _ => 0
  ca := continuousOn_const
  cp := continuousOn_const
  cc := continuousOn_const
  cu := continuousOn_const
  cv := continuousOn_const
  dp := fun x _ => hasDerivAt_const x _
  dc := fun x _ => hasDerivAt_const x _
  pole := by simp

def PositiveFreq (m n : ℤ) := 0 < m ∨ m = 0 ∧ 0 < n

structure Freq where
  m : ℤ
  n : ℤ
  side : Bool
  good : PositiveFreq m n ∨ m = 0 ∧ n = 0 ∧ side = false
  deriving DecidableEq

def probe (i : Freq) : Wave where
  b := zeroData
  m := i.m
  n := i.n
  phase := if i.side then π/2 else 0
  finite := by
    constructor
    · simp [first,zeroData,X]
    · simp [third,zeroData,Z,Y]
    · unfold eng
      simp [E,X,Z,Y,zeroData]

theorem all_ok (s : Finset Freq) : SeriesOK s probe := by
  rintro ⟨m,n,z,h⟩ _ ⟨p,q,t,k⟩ _ ne
  unfold PositiveFreq at h k
  have d : m = p → n = q → z ≠ t := by
    rintro rfl rfl rfl; exact ne rfl
  change (m+p ≠ 0 ∨ n+q ≠ 0) ∧
    (m=p → n=q → cos ((if z then π/2 else 0)-(if t then π/2 else 0)) = 0)
  constructor
  · by_contra! hh
    have e : m = p ∧ n = q ∧ z = false ∧ t = false := by
      rcases h with h|h <;> rcases k with k|k <;> first | omega | exact ⟨by omega,by omega,h.2.2,k.2.2⟩
    exact d e.1 e.2.1 (e.2.2.1.trans e.2.2.2.symm)
  · intro a b
    have e := d a b
    cases z <;> cases t <;> simp_all

def Spans (s : Finset Freq) (r : Bool) (f : Tor → ℝ) : Prop :=
  ∃ a, ∀ y, f y = synth s probe r a y

theorem Spans.add {s : Finset Freq} {r : Bool} {f g : Tor → ℝ}
    (hf : Spans s r f) (hg : Spans s r g) : Spans s r (fun y => f y + g y) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨fun i => a i + b i,fun y => by simp only [ha,hb,synth,add_mul,Finset.sum_add_distrib]⟩

theorem Spans.scale {s : Finset Freq} {r : Bool} {f : Tor → ℝ}
    (hf : Spans s r f) (c : ℝ) : Spans s r (fun y => c*f y) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨fun i => c*a i,fun y => by simp only [ha,synth,Finset.mul_sum,mul_assoc]⟩

theorem single_span {s : Finset Freq} {i : Freq} (hi : i ∈ s) (r : Bool) :
    Spans s r (trig (probe i) r) := by
  refine ⟨Pi.single i 1,?_⟩
  intro y
  rw [synth,Finset.sum_eq_single_of_mem i hi]
  · simp
  intro j _ ne
  simp [Pi.single_eq_of_ne ne]

theorem positive_span {m n : ℤ} (hp : PositiveFreq m n) (d : ℝ) (r : Bool) :
    ∃ S : Finset Freq, ∀ s ⊇ S, Spans s r (waveCos m n d) := by
  let i : Freq := ⟨m,n,false,Or.inl hp⟩
  let j : Freq := ⟨m,n,true,Or.inl hp⟩
  refine ⟨{i,j},?_⟩
  intro s hs
  let a := phaseOf (probe i) r
  have e : phaseOf (probe j) r = a + π/2 := by
    have nz : ¬(m=0 ∧ n=0) := by unfold PositiveFreq at hp; omega
    cases r <;> simp [phaseOf,probe,i,j,a,nz]
  have l := (single_span (hs (show i ∈ ({i,j}:Finset Freq) by simp)) r).scale (cos (d-a))
  have k := (single_span (hs (show j ∈ ({i,j}:Finset Freq) by simp)) r).scale (sin (d-a))
  convert l.add k using 1
  funext y
  have p : trig (probe i) r y = cos (ang m n a y) := rfl
  have q : trig (probe j) r y = cos (ang m n a y + π/2) := by
    rw [trig,e]
    change cos (ang m n (a+π/2) y) = _
    simp only [ang,add_assoc]
  rw [p,q,waveCos,show ang m n d y = ang m n a y + (d-a) by unfold ang; ring,
    cos_add_pi_div_two,cos_add]
  ring

theorem wave_span (m n : ℤ) (d : ℝ) (r : Bool) :
    ∃ S : Finset Freq, ∀ s ⊇ S, Spans s r (waveCos m n d) := by
  by_cases h : PositiveFreq m n
  · exact positive_span h d r
  by_cases k : PositiveFreq (-m) (-n)
  · have e : waveCos m n d = waveCos (-m) (-n) (-d) := by
      funext y
      rw [waveCos,waveCos,show ang (-m) (-n) (-d) y = -ang m n d y by unfold ang; push_cast; ring,
        cos_neg]
    rw [e]
    exact positive_span k _ _
  unfold PositiveFreq at h k
  have hm : m = 0 := by omega
  have hn : n = 0 := by omega
  subst m n
  let i : Freq := ⟨0,0,false,Or.inr ⟨rfl,rfl,rfl⟩⟩
  refine ⟨{i},fun s hs => ?_⟩
  convert (single_span (hs (Finset.mem_singleton_self i)) r).scale (cos d) using 1
  funext y
  simp [trig,probe,i,phaseOf,waveCos,ang]

end Ricci5.EguchiHanson.Link.Mode
