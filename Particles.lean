import Gaps
namespace CA56528

abbrev Positions := Int → Int

def Strict (p : Positions) : Prop := ∀ ⦃i j : Int⦄, i < j → p i < p j
def Repeat (p : Positions) (P N : Nat) : Prop := ∀ i, p (i+P) = p i + N

def dist (p : Positions) : Gaps := fun i => (p (i+1)-p i-1).toNat
def motion (p : Positions) : Positions := fun i => p i + (unit (dist p i):Int)
def particlesAt (p : Positions) : Nat → Positions
  | 0 => p
  | t+1 => motion (particlesAt p t)

def Occupied (p : Positions) (x : Int) : Prop := ∃ i : Int, p i = x

theorem dist_eq {p : Positions} (hs : Strict p) (i : Int) :
    (dist p i : Int) = p (i+1)-p i-1 := by
  have h := hs (show i < i+1 by omega)
  unfold dist
  omega

theorem motion_strict {p : Positions} (hs : Strict p) : Strict (motion p) := by
  intro i j hij
  have h := hs hij
  have h1 := unit_small (dist p i)
  have h0 := unit_le (dist p i)
  have he := dist_eq hs i
  by_cases hnext : j = i+1
  · subst j
    unfold motion
    omega
  · have hh := hs (show i+1<j by omega)
    have hk := hs (show i<i+1 by omega)
    unfold motion
    omega

theorem motion_gap {p : Positions} (hs : Strict p) (i : Int) :
    dist (motion p) i = gapStep (dist p) i := by
  have h0 := dist_eq hs i
  have h1 := dist_eq (motion_strict hs) i
  have hl := unit_le (dist p i)
  unfold gapStep
  change (dist (motion p) i : Int) =
    p (i+1) + (unit (dist p (i+1)):Int) - (p i + (unit (dist p i):Int)) - 1 at h1
  simp only [Int.ofNat_sub hl, Int.natCast_add] at *
  omega

theorem dist_periodic {p : Positions} {P N : Nat} (h : Repeat p P N) : Periodic (dist p) P := by
  intro i
  unfold dist
  rw [show i+(P:Int)+1 = i+1+(P:Int) by omega, h, h]
  congr 1
  omega

theorem motion_repeat {p : Positions} {P N : Nat} (h : Repeat p P N) :
    Repeat (motion p) P N := by
  intro i
  unfold motion
  rw [h, dist_periodic h]
  omega

theorem strict_at {p : Positions} (hs : Strict p) (t : Nat) :
    Strict (particlesAt p t) := by
  induction t with
  | zero => exact hs
  | succ _ ih => exact motion_strict ih

theorem repeat_at {p : Positions} {P N : Nat} (h : Repeat p P N) (t : Nat) :
    Repeat (particlesAt p t) P N := by
  induction t with
  | zero => exact h
  | succ _ ih => exact motion_repeat ih

theorem dist_at {p : Positions} (hs : Strict p) (t : Nat) :
    dist (particlesAt p t) = gapsAt (dist p) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [particlesAt, motion_gap (strict_at hs _), gapsAt, ih]

theorem between_empty {p : Positions} (hs : Strict p) (i x : Int)
    (hl : p i < x) (hr : x < p (i+1)) : ¬ Occupied p x := by
  rintro ⟨j,hj⟩
  by_cases hji : j < i
  · have hh := hs hji
    omega
  · by_cases hjj : i+1 < j
    · have hh := hs hjj
      omega
    · have hh : j = i ∨ j=i+1 := by omega
      rcases hh with eq|eq <;> rw [eq] at hj <;> omega

theorem move_iff {p : Positions} (hs : Strict p) (i : Int) :
    dist p i = 1 ↔ ¬ Occupied p (p i+1) ∧ Occupied p (p i+2) := by
  have he := dist_eq hs i
  constructor
  · intro h
    have hh : p (i+1)=p i+2 := by omega
    exact ⟨between_empty hs i (p i+1) (by omega) (by omega), ⟨i+1,hh⟩⟩
  · rintro ⟨hemp, j, hj⟩
    have hlt : i < j := by
      by_cases h : j<i
      · have hh := hs (i := j) (j := i) h; omega
      · by_cases eq : j=i
        · rw [eq] at hj; omega
        · omega
    by_cases hsuc : j=i+1
    · rw [hsuc] at hj
      omega
    · have h := hs (i := i+1) (j := j) (by omega)
      have h' := hs (i := i) (j := i+1) (by omega)
      have hh : p (i+1) = p i+1 := by omega
      exact False.elim (hemp ⟨i+1,hh⟩)

def rule (a b c d : Bool) : Bool :=
  (56528 >>> (8*a.toNat+4*b.toNat+2*c.toNat+d.toNat)) % 2 == 1

theorem local_formula (a b c d : Bool) :
    rule a b c d = ((b && !(!c && d)) || (a && !b && c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

noncomputable def bits (p : Positions) (x : Int) : Bool :=
  @decide (Occupied p x) (Classical.propDecidable _)

theorem bits_true (p : Positions) (x : Int) : bits p x = true ↔ Occupied p x := by simp [bits]

theorem bits_false (p : Positions) (x : Int) : bits p x = false ↔ ¬ Occupied p x := by
  rw [Bool.eq_false_iff]
  exact not_congr (bits_true p x)

theorem neg_pair (p : Positions) (x y : Int) :
    (!bits p x && bits p y) = false ↔ ¬ (¬ Occupied p x ∧ Occupied p y) := by
  rw [Bool.eq_false_iff]
  change ¬ ((!bits p x && bits p y) = true) ↔ _
  rw [Bool.and_eq_true, Bool.not_eq_true', bits_false, bits_true]

def caStep (b : Int → Bool) (x : Int) : Bool := rule (b (x-1)) (b x) (b (x+1)) (b (x+2))

theorem motion_bits {p : Positions} (hs : Strict p) : bits (motion p) = caStep (bits p) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [bits_true]
  simp only [caStep,local_formula,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    neg_pair,bits_true,bits_false]
  constructor
  · rintro ⟨i, hi⟩
    unfold motion at hi
    by_cases hm : dist p i = 1
    · have hx : p i=x-1 := by simp only [unit,hm,if_pos,Int.natCast_one] at hi; omega
      have ⟨ha,hb⟩ := (move_iff hs i).mp hm
      rw [hx, show x-1+1=x by omega] at ha
      rw [hx, show x-1+2=x+1 by omega] at hb
      exact Or.inr ⟨⟨⟨i,hx⟩,ha⟩,hb⟩
    · have hx : p i=x := by simpa [unit,hm] using hi
      have hh := mt (move_iff hs i).mpr hm
      rw [hx] at hh
      exact Or.inl ⟨⟨i,hx⟩,hh⟩
  · rintro (⟨⟨i,hi⟩,hm⟩ | ⟨⟨⟨i,hi⟩,hemp⟩,hfilled⟩)
    · have hh : dist p i ≠ 1 := by
        intro he
        apply hm
        simpa [hi] using (move_iff hs i).mp he
      exact ⟨i,by simp [motion,unit,hh,hi]⟩
    · have hh : dist p i = 1 := (move_iff hs i).mpr (by
        simpa [hi,show x-1+1=x by omega,show x-1+2=x+1 by omega] using And.intro hemp hfilled)
      exact ⟨i,by simp [motion,unit,hh,hi]⟩

def caAt (b : Int → Bool) : Nat → (Int → Bool)
  | 0 => b
  | t+1 => caStep (caAt b t)

theorem bits_at {p : Positions} (hs : Strict p) (t : Nat) :
    caAt (bits p) t = bits (particlesAt p t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [caAt, particlesAt, motion_bits (strict_at hs t), ih]

theorem fixed_iff {p : Positions} (hs : Strict p) :
    caStep (bits p) = bits p ↔ ∀ i, dist p i ≠ 1 := by
  rw [← motion_bits hs]
  constructor
  · intro he i hi
    have h := (move_iff hs i).mp hi
    have hm : Occupied (motion p) (p i+1) := ⟨i,by simp [motion,unit,hi]⟩
    have ht := (bits_true _ _).mpr hm
    rw [he] at ht
    exact h.1 ((bits_true _ _).mp ht)
  · intro hz
    have he : motion p = p := by
      funext i
      simp [motion,unit,hz]
    rw [he]

end CA56528
