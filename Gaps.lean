import Std
namespace CA56528

abbrev Gaps := Int → Nat

def unit (v : Nat) : Nat := if v = 1 then 1 else 0

def gapStep (g : Gaps) : Gaps := fun i =>
  (g i - unit (g i)) + unit (g (i+1))

def gapsAt (g : Gaps) : Nat → Gaps
  | 0 => g
  | t+1 => gapStep (gapsAt g t)

theorem unit_le (a : Nat) : unit a ≤ a := by
  unfold unit
  split <;> omega

theorem unit_small (a : Nat) : unit a ≤ 1 := by
  unfold unit
  split <;> omega

theorem barrier_step (g : Gaps) (i : Int) : gapStep g i < 2 ↔ g i < 2 := by
  unfold gapStep unit
  split <;> split <;> omega

theorem one_step (g : Gaps) (i : Int) :
    gapStep g i = 1 ↔ g i < 2 ∧ g (i+1) = 1 := by
  unfold gapStep unit
  split <;> split <;> omega

theorem barrier_at (g : Gaps) (t : Nat) (i : Int) :
    gapsAt g t i < 2 ↔ g i < 2 := by
  induction t with
  | zero => rfl
  | succ t ih => exact (barrier_step _ _).trans ih

theorem one_at (g : Gaps) (t : Nat) (i : Int) :
    gapsAt g t i = 1 ↔ (∀ k : Nat, k < t → g (i+k) < 2) ∧ g (i+t) = 1 := by
  induction t generalizing i with
  | zero => simp [gapsAt]
  | succ t ih =>
    rw [gapsAt, one_step, barrier_at, ih]
    constructor
    · rintro ⟨hi, hall, hend⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simpa using hi
        | succ k =>
          have h := hall k (by omega)
          rwa [show i+1+(k:Int)=i+(k+1:Nat) by omega] at h
      · rwa [show i+1+(t:Int)=i+(t+1:Nat) by omega] at hend
    · rintro ⟨hall,hend⟩
      refine ⟨by simpa using hall 0 (by omega), ?_, ?_⟩
      · intro k hk
        have h := hall (k+1) (by omega)
        rwa [show i+(k+1:Nat)=i+1+(k:Int) by omega] at h
      · rwa [show i+(t+1:Nat)=i+1+(t:Int) by omega] at hend

def Periodic (g : Gaps) (P : Nat) : Prop := ∀ i, g (i+P) = g i

theorem periodic_mul {g : Gaps} {P : Nat} (h : Periodic g P) (i k : Int) :
    g (i+k*(P:Int)) = g i := by
  have pos (n : Nat) (x : Int) : g (x+(n:Int)*(P:Int))=g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, h, ih]
  cases k with
  | ofNat n => exact pos n i
  | negSucc n =>
    have hh := pos (n+1) (i + Int.negSucc n * (P:Int))
    have he : i + Int.negSucc n * (P:Int) + (↑(n+1) : Int) * (P:Int) = i := by
      rw [Int.add_assoc, ← Int.add_mul]
      have hz : Int.negSucc n + (↑(n+1) : Int) = 0 := by omega
      rw [hz, Int.zero_mul, Int.add_zero]
    rw [he] at hh
    exact hh.symm

theorem periodic_mod {g : Gaps} {P : Nat} (h : Periodic g P) (i : Int) :
    g (i % (P:Int)) = g i := by
  have he := Int.emod_add_ediv i (P:Int)
  rw [Int.mul_comm (P:Int)] at he
  exact (periodic_mul h _ _).symm.trans (congrArg g he)

theorem no_one_after_period {g : Gaps} {P : Nat} (hp : 0<P) (hper : Periodic g P)
    (b : Int) (hb : 2 ≤ g b) (i : Int) : gapsAt g (P-1) i ≠ 1 := by
  intro hi
  obtain ⟨hpre,hend⟩ := (one_at g (P-1) i).mp hi
  let k := ((b-i) % (P:Int)).toNat
  have hk' : (k:Int) = (b-i) % (P:Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hk : k < P := by
    have h := Int.emod_lt_of_pos (b-i) (show (0:Int) < P by omega)
    omega
  have hg : g (i+k) = g b := by
    have he := Int.emod_add_ediv (b-i) (P:Int)
    rw [Int.mul_comm (P:Int)] at he
    have eqn : b = i + (k:Int) + ((b-i)/(P:Int))*(P:Int) := by omega
    rw [eqn, periodic_mul hper]
  by_cases hlt : k < P-1
  · have hh := hpre k hlt
    omega
  · have eqn : k=P-1 := by omega
    rw [eqn] at hg
    omega

def witness (P H : Nat) : Gaps := fun i =>
  if i % (P:Int) = 0 then H-1
  else if i % (P:Int) = (P-1:Nat) then 1 else 0

theorem witness_periodic (P H : Nat) : Periodic (witness P H) P := by
  intro i
  simp [witness, Int.add_emod]

theorem witness_one {P H t : Nat} (hp : 2 ≤ P) (ht : t < P-1) :
    gapsAt (witness P H) t ((P:Int)-1-t) = 1 := by
  apply (one_at ..).mpr
  constructor
  · intro k hk
    have hpos : 0 < (P:Int)-1-t+k := by omega
    have hlt : (P:Int)-1-t+k < P := by omega
    simp [witness, Int.emod_eq_of_lt (by omega : 0 ≤ (P:Int)-1-t+k) hlt,
      show (P:Int)-1-t+k ≠ 0 by omega]
    split <;> omega
  · have hpos : 0 < (P:Int)-1 := by omega
    rw [show (P:Int)-1-t+t = (P:Int)-1 by omega]
    have hmod : ((P:Int)-1) % (P:Int) = (P:Int)-1 := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [witness,hmod,show (P:Int)-1 ≠ 0 by omega, if_false]
    rw [if_pos (by omega)]

end CA56528
