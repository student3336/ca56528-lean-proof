import Rings
namespace CA56528

def Free (g : Gaps) (i : Int) (t : Nat) : Prop :=
  ∀ k : Nat, k < t → g (i+k) < 2

def prefixOnes (g : Gaps) : Nat → Int → Nat
  | 0, _ => 0
  | t+1, i => if g i < 2 then unit (g i) + prefixOnes g t (i+1) else 0

theorem free_succ (g : Gaps) (i : Int) (t : Nat) :
    Free g i (t+1) ↔ g i < 2 ∧ Free g (i+1) t := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), ?_⟩
    intro k hk
    have hh := h (k+1) (by omega)
    rwa [show i+(↑(k+1) : Int)=i+1+k by omega] at hh
  · rintro ⟨h,hf⟩ k hk
    cases k with
    | zero => simpa using h
    | succ k =>
      rw [show i+(↑(k+1) : Int)=i+1+k by omega]
      exact hf k (by omega)

attribute [local instance] Classical.propDecidable

theorem unit_gapsAt (g : Gaps) (t : Nat) (i : Int) :
    unit (gapsAt g t i) = if Free g i t then unit (g (i+t)) else 0 := by
  have he : gapsAt g t i = 1 ↔ Free g i t ∧ g (i+t) = 1 := one_at g t i
  by_cases hf : Free g i t <;> by_cases hu : g (i+t) = 1 <;> simp [unit,he,hf,hu]

theorem prefixOnes_succ_time (g : Gaps) (t : Nat) (i : Int) :
    prefixOnes g (t+1) i = prefixOnes g t i + unit (gapsAt g t i) := by
  classical
  induction t generalizing i with
  | zero =>
    by_cases h : g i < 2
    · simp [prefixOnes,gapsAt,h]
    · simp [prefixOnes,gapsAt,h,unit,show g i ≠ 1 by omega]
  | succ t ih =>
    by_cases h : g i < 2
    · change (if g i < 2 then unit (g i) + prefixOnes g (t+1) (i+1) else 0) =
        (if g i < 2 then unit (g i) + prefixOnes g t (i+1) else 0) + unit (gapsAt g (t+1) i)
      simp only [h, if_true]
      rw [ih (i+1),unit_gapsAt g t (i+1),unit_gapsAt g (t+1) i]
      have he := free_succ g i t
      simp only [h, true_and] at he
      simp only [he, show i+1+(t:Int)=i+(↑(t+1):Int) by omega, Nat.add_assoc]
    · simp [prefixOnes,h,unit_gapsAt,free_succ]

theorem particle_position_formula {p : Positions} (hs : Strict p) (t : Nat) (i : Int) :
    particlesAt p t i = p i + (prefixOnes (dist p) t i : Int) := by
  induction t with
  | zero => simp [particlesAt,prefixOnes]
  | succ t ih =>
    rw [particlesAt,motion,dist_at hs,ih,prefixOnes_succ_time,Int.natCast_add,Int.add_assoc]

theorem barrier_growth_formula {p : Positions} (hs : Strict p) (t : Nat) (i : Int)
    (h : 2 ≤ dist p i) :
    gapsAt (dist p) t i = dist p i + prefixOnes (dist p) t (i+1) := by
  have hz : prefixOnes (dist p) t i = 0 := by
    cases t with
    | zero => rfl
    | succ t => exact if_neg (by omega)
  have h₀ := dist_eq hs i
  have h₁ := dist_eq (strict_at hs t) i
  rw [dist_at hs,particle_position_formula hs t i,
    particle_position_formula hs t (i+1),hz] at h₁
  omega

theorem onCycle_iff_fixed_with_barrier {p : Positions} {P N : Nat} (hp : 0<P)
    (hs : Strict p) (hr : Repeat p P N) (h : ∃ i, 2 ≤ dist p i) (t : Nat) :
    OnCycle (caAt (bits p) t) ↔ IsFixed (caAt (bits p) t) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨fun hc => ?_,fixed_onCycle⟩
  apply cycle_plus_fixed hc (P-1)
  rw [bits_at hs t]
  have hd : 2 ≤ dist (particlesAt p t) i := by
    rw [dist_at hs]
    exact Nat.le_of_not_lt (fun hlt => by have := (barrier_at (dist p) t i).mp hlt; omega)
  exact fixed_by_particles hp (strict_at hs t) (repeat_at hr t) i hd

def NoLateUnit (g : Gaps) (t : Nat) : Prop :=
  ∀ j : Int, g j = 1 → ∃ k : Nat, k < t ∧ 2 ≤ g (j-(t:Int)+k)

theorem onCycle_iff_window {p : Positions} {P N : Nat} (hp : 0<P)
    (hs : Strict p) (hr : Repeat p P N) (h : ∃ i, 2 ≤ dist p i) (t : Nat) :
    OnCycle (caAt (bits p) t) ↔ NoLateUnit (dist p) t := by
  rw [onCycle_iff_fixed_with_barrier hp hs hr h, bits_at hs, IsFixed,
    fixed_iff (strict_at hs t), dist_at hs]
  constructor
  · intro hfix j hj
    apply Classical.byContradiction
    intro hbad
    have hh : gapsAt (dist p) t (j-(t:Int)) = 1 := by
      apply (one_at ..).mpr
      exact ⟨fun k hk => Nat.lt_of_not_ge (fun hn => hbad ⟨k,hk,hn⟩), by simpa using hj⟩
    exact hfix _ hh
  · intro hw i hi
    obtain ⟨hpre,hend⟩ := (one_at ..).mp hi
    obtain ⟨k,hk,hbar⟩ := hw (i+(t:Int)) hend
    have hh := hpre k hk
    simp at hbar
    omega

theorem raw_orbit_formula {b : Cells} {N : Nat} (hn : 0<N) (hb : SitePeriodic b N)
    (hp : 0 < (occupiedSites b N).length) (t : Nat) (x : Int) :
    let p := enumerate (occupiedSites b N) N
    caAt b t x = true ↔ ∃ i : Int, p i + (prefixOnes (dist p) t i : Int) = x := by
  dsimp only
  let p := enumerate (occupiedSites b N) N
  change caAt b t x = true ↔ ∃ i : Int, p i + (prefixOnes (dist p) t i : Int) = x
  have hs : Strict p := enum_strict hp
  have he : bits p = b := enum_bits hn hb hp
  have he' := congrArg (fun c => caAt c t x) he
  change caAt (bits p) t x = caAt b t x at he'
  rw [← he', bits_at hs, bits_true]
  simp only [Occupied, particle_position_formula hs]

theorem raw_onCycle_iff {b : Cells} {N : Nat} (hn : 0<N) (hb : SitePeriodic b N)
    (t : Nat) :
    let s := occupiedSites b N
    let g := dist (enumerate s N)
    OnCycle (caAt b t) ↔ s.isEmpty = true ∨ (∀ i, g i < 2) ∨ NoLateUnit g t := by
  dsimp only
  let s := occupiedSites b N
  let p := enumerate s N
  change OnCycle (caAt b t) ↔ s.isEmpty = true ∨
    (∀ i, dist p i < 2) ∨ NoLateUnit (dist p) t
  cases he : s.isEmpty with
  | true =>
    have hz : (occupiedSites b N).length = 0 := by
      cases h : s with
      | nil => exact congrArg List.length h
      | cons a as => simp [h] at he
    have h := empty_bits hn hb hz
    rw [h,fixed_stays zero_fixed]
    simp [fixed_onCycle zero_fixed]
  | false =>
    have hp : 0 < (occupiedSites b N).length := by
      cases h : s with
      | nil => simp [h] at he
      | cons a as =>
        change 0 < s.length
        simp [h]
    have hs : Strict p := enum_strict hp
    have hr : Repeat p s.length N := enum_repeat hp
    have hbits : bits p = b := enum_bits hn hb hp
    have ht := congrArg (fun c => OnCycle (caAt c t)) hbits
    change OnCycle (caAt (bits p) t) = OnCycle (caAt b t) at ht
    rw [← ht]
    by_cases h : ∀ i, dist p i < 2
    · have ht' : OnCycle (caAt (bits p) t) := by
        obtain ⟨k,hk,hk'⟩ := no_barrier_cycle hn hs hr h
        refine ⟨k,hk,?_⟩
        rw [← caAt_add, Nat.add_comm t k, caAt_add, hk']
      simp [ht',h]
    · have hbar : ∃ i, 2 ≤ dist p i := by
        apply Classical.byContradiction
        intro hh
        exact h (fun i => Nat.lt_of_not_ge (fun hi => hh ⟨i,hi⟩))
      simp only [Bool.false_eq_true, false_or, h]
      exact onCycle_iff_window hp hs hr hbar t

end CA56528

#print axioms CA56528.raw_orbit_formula
#print axioms CA56528.barrier_growth_formula
#print axioms CA56528.onCycle_iff_window

#print axioms CA56528.raw_onCycle_iff
