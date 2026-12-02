import Particles
namespace CA56528

abbrev Cells := Int → Bool
def IsFixed (b : Cells) : Prop := caStep b = b
def OnCycle (b : Cells) : Prop := ∃ k : Nat, 0 < k ∧ caAt b k = b
def HoleCount (P N : Nat) := N-P

theorem caAt_add (b : Cells) (t k : Nat) :
    caAt b (t+k) = caAt (caAt b t) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, caAt, ih, caAt]

theorem fixed_stays {b : Cells} (h : IsFixed b) (t : Nat) : caAt b t = b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [caAt, ih]; exact h

theorem fixed_onCycle {b : Cells} (h : IsFixed b) : OnCycle b := ⟨1,by decide,h⟩

theorem cycle_plus_fixed {b : Cells} (hc : OnCycle b) (T : Nat)
    (hf : IsFixed (caAt b T)) : IsFixed b := by
  obtain ⟨k,hk,he⟩ := hc
  have hm (m : Nat) : caAt b (k*m) = b := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, caAt_add, ih, he]
  have hb : T ≤ k*(T+1) := by
    have hz := Nat.mul_le_mul_right (T+1) (show 1 ≤ k by omega)
    simp at hz
    omega
  have h := fixed_stays hf (k*(T+1)-T)
  rw [← caAt_add, show T+(k*(T+1)-T)=k*(T+1) by omega, hm] at h
  rwa [h]

theorem bits_repeat {p : Positions} {P N : Nat} (h : Repeat p P N) (x : Int) :
    bits p (x+N) = bits p x := by
  apply Bool.eq_iff_iff.mpr
  rw [bits_true,bits_true]
  constructor
  · rintro ⟨i,hi⟩
    have hh := h (i-P)
    rw [show i-(P:Int)+P=i by omega] at hh
    exact ⟨i-P,by omega⟩
  · rintro ⟨i,hi⟩
    exact ⟨i+P,by rw [h,hi]⟩

def shift (b : Cells) (t : Nat) : Cells := fun x => b (x+t)

theorem no_barrier_shift {p : Positions} (hs : Strict p) (h : ∀ i, dist p i < 2) :
    caStep (bits p) = shift (bits p) 1 := by
  rw [← motion_bits hs]
  have hm (i : Int) : motion p i = p (i+1)-1 := by
    have hd := dist_eq hs i
    have hh := h i
    unfold motion unit
    split <;> omega
  funext x
  apply Bool.eq_iff_iff.mpr
  change bits (motion p) x = true ↔ bits p (x+1) = true
  rw [bits_true,bits_true]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+1,by rw [hm] at hi; omega⟩
  · rintro ⟨i,hi⟩
    exact ⟨i-1,by rw [hm, show i-1+1=i by omega,hi]; omega⟩

theorem shift_commutes (b : Cells) (t : Nat) : caStep (shift b t) = shift (caStep b) t := by
  funext x
  simp only [caStep,shift]
  rw [show x-1+(t:Int)=x+t-1 by omega, show x+1+(t:Int)=x+t+1 by omega,
    show x+2+(t:Int)=x+t+2 by omega]

theorem no_barrier_cycle {p : Positions} {P N : Nat} (hn : 0<N) (hs : Strict p)
    (hr : Repeat p P N) (h : ∀ i, dist p i < 2) : OnCycle (bits p) := by
  have ht (t : Nat) : caAt (bits p) t = shift (bits p) t := by
    induction t with
    | zero => funext x; simp [caAt,shift]
    | succ t ih =>
      rw [caAt,ih,shift_commutes,no_barrier_shift hs h]
      funext x
      simp [shift]
      congr 1
      omega
  refine ⟨N,hn,?_⟩
  rw [ht]
  funext x
  exact bits_repeat hr x

theorem fixed_by_particles {p : Positions} {P N : Nat} (hp : 0<P)
    (hs : Strict p) (hr : Repeat p P N) (b : Int) (hb : 2≤dist p b) :
    IsFixed (caAt (bits p) (P-1)) := by
  rw [bits_at hs]
  apply (fixed_iff (strict_at hs _)).mpr
  rw [dist_at hs]
  exact no_one_after_period hp (dist_periodic hr) b hb

theorem spacing {p : Positions} (hs : Strict p) {i j : Int} (hij : i ≤ j) :
    p i + (j-i) ≤ p j := by
  have aux (k : Nat) : p i + k ≤ p (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hs (i := i+k) (j := i+↑(k+1)) (by omega)
      omega
  have hh := aux (j-i).toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ j-i)] at hh
  rwa [show i+(j-i)=j by omega] at hh

theorem three_holes {p : Positions} {P N : Nat} (hp : 0<P)
    (hs : Strict p) (hr : Repeat p P N) (b j : Int)
    (hb : 2≤dist p b) (hj : dist p j=1) : P+3 ≤ N := by
  let k := b + (j-b) % (P:Int)
  have hlt : k < b+P := by
    dsimp [k]
    have h := Int.emod_lt_of_pos (j-b) (show (0:Int)<P by omega)
    omega
  have hge : b ≤ k := by
    dsimp [k]
    have h := Int.emod_nonneg (j-b) (show (P:Int) ≠ 0 by omega)
    omega
  have hK : dist p k = 1 := by
    have he := Int.emod_add_ediv (j-b) (P:Int)
    rw [Int.mul_comm (P:Int)] at he
    have hh : j = k + ((j-b)/(P:Int))*(P:Int) := by dsimp [k]; omega
    rw [hh, periodic_mul (dist_periodic hr)] at hj
    exact hj
  have hk : b+1 ≤ k := by
    by_cases he : k=b
    · rw [he] at hK; omega
    · omega
  have ha := dist_eq hs b
  have hc := dist_eq hs k
  have hd := spacing hs hk
  have he := spacing hs (show k+1≤b+P by omega)
  have hf := hr b
  omega

theorem upper_by_density {p : Positions} {P N : Nat} (hp : 0<P) (hn : 0<N)
    (hs : Strict p) (hr : Repeat p P N) :
    OnCycle (caAt (bits p) (if 3 ≤ HoleCount P N then P-1 else 0)) := by
  by_cases hb : ∃ i, 2 ≤ dist p i
  · obtain ⟨b,hb⟩ := hb
    by_cases hh : 3 ≤ HoleCount P N
    · rw [if_pos hh]
      exact fixed_onCycle (fixed_by_particles hp hs hr b hb)
    · rw [if_neg hh]
      change OnCycle (bits p)
      refine fixed_onCycle ((fixed_iff hs).mpr (fun j hj => ?_))
      have h3 := three_holes hp hs hr b j hb hj
      unfold HoleCount at hh
      omega
  · have hc : OnCycle (bits p) :=
      no_barrier_cycle hn hs hr (fun i => by by_cases hi : dist p i < 2; exact hi; exact False.elim (hb ⟨i, by omega⟩))
    obtain ⟨k,hk,he⟩ := hc
    refine ⟨k,hk,?_⟩
    let t := if 3 ≤ HoleCount P N then P-1 else 0
    change caAt (caAt (bits p) t) k = caAt (bits p) t
    rw [← caAt_add, Nat.add_comm t k, caAt_add, he]

theorem upper_global {p : Positions} {P N : Nat} (hp : 0<P) (hn : 0<N)
    (hs : Strict p) (hr : Repeat p P N) : OnCycle (caAt (bits p) (N-4)) := by
  have h := upper_by_density hp hn hs hr
  let t := if 3 ≤ HoleCount P N then P-1 else 0
  have ht : t ≤ N-4 := by
    dsimp [t,HoleCount]
    split <;> omega
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k,hk,?_⟩
  rw [← caAt_add, show N-4+k=(t+k)+(N-4-t) by omega, caAt_add,
    caAt_add (bits p) t k, he, ← caAt_add, show t+(N-4-t)=N-4 by omega]

end CA56528
