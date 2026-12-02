import Transient
namespace CA56528

def witnessPos (P H : Nat) : Positions := fun i =>
  i/(P:Int) * ((P:Int)+H) + i%(P:Int) +
    if i%(P:Int)=0 then 0 else (H:Int)-1

theorem witness_repeat {P H : Nat} (hp : 0<P) : Repeat (witnessPos P H) P (P+H) := by
  intro i
  have hn : (P:Int) ≠ 0 := by omega
  have hd : (i+(P:Int))/(P:Int) = i/(P:Int)+1 := by
    rw [Int.add_ediv_of_dvd_right (Int.dvd_refl _), Int.ediv_self hn]
  have hm : (i+(P:Int))%(P:Int) = i%(P:Int) := by simp [Int.add_emod]
  simp only [witnessPos,hd,hm,Int.add_mul,Int.one_mul,Int.natCast_add]
  omega

theorem witness_spacing {P H : Nat} (hp : 2≤P) (hh : 3≤H) (i : Int) :
    witnessPos P H (i+1) = witnessPos P H i + 1 + (witness P H i : Int) := by
  let r := i%(P:Int)
  let q := i/(P:Int)
  have hDec : r+(P:Int)*q=i := Int.emod_add_ediv i (P:Int)
  have hmin : 0≤r := Int.emod_nonneg _ (by omega)
  have hmax : r<(P:Int) := Int.emod_lt_of_pos _ (by omega)
  have hadd : i+1 = (r+1)+(P:Int)*q := by omega
  have eD : (i+1)/(P:Int) = (r+1)/(P:Int)+q := by
    calc
      _ = ((r+1)+(P:Int)*q)/(P:Int) := congrArg (fun z : Int => z/(P:Int)) hadd
      _ = _ := by
        rw [Int.add_ediv_of_dvd_right (Int.dvd_mul_right _ _), Int.mul_comm (P:Int),
          Int.mul_ediv_cancel _ (by omega : (P:Int) ≠ 0)]
  have eM : (i+1)%(P:Int) = (r+1)%(P:Int) := by
    calc
      _ = ((r+1)+(P:Int)*q)%(P:Int) := congrArg (fun z : Int => z%(P:Int)) hadd
      _ = _ := by rw [Int.add_emod]; simp
  have eP : (↑(P-1) : Int) = (P:Int)-1 := by omega
  by_cases hlast : r=(P:Int)-1
  · have hrs : r+1=(P:Int) := by omega
    rw [hrs, Int.ediv_self (by omega), Int.add_comm 1 q] at eD
    rw [hrs, Int.emod_self] at eM
    have he0 : r ≠ 0 := by omega
    simp only [witnessPos,witness,eD,eM,← show r=i%(P:Int) by rfl, ← show q=i/(P:Int) by rfl,
      he0,if_false,if_pos rfl,eP,hlast, Int.add_mul,Int.one_mul,Int.natCast_one]
    simp [show (P:Int)-1 ≠ 0 by omega]
    omega
  · have hR : 0<r+1 ∧ r+1<(P:Int) := by omega
    rw [Int.ediv_eq_zero_of_lt (by omega) hR.2, Int.zero_add] at eD
    rw [Int.emod_eq_of_lt (by omega) hR.2] at eM
    have hnz : r+1 ≠ 0 := by omega
    by_cases hzero : r=0
    · simp only [witnessPos,witness,eD,eM,← show r=i%(P:Int) by rfl,
        ← show q=i/(P:Int) by rfl, hnz,if_false,hzero,if_pos rfl]
      simp
      omega
    · simp only [witnessPos,witness,eD,eM,← show r=i%(P:Int) by rfl,
        ← show q=i/(P:Int) by rfl, hnz,hzero,if_false,eP,hlast,Int.natCast_zero]
      omega

theorem witness_strict {P H : Nat} (hp : 2≤P) (hh : 3≤H) : Strict (witnessPos P H) := by
  intro i j hij
  have aux (k : Nat) : witnessPos P H i + k ≤ witnessPos P H (i+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := witness_spacing hp hh (i+k)
      have e : i+↑(k+1) = i+k+1 := by omega
      rw [e]
      omega
  have h := aux (j-i).toNat
  rw [Int.toNat_of_nonneg (by omega : 0≤j-i), show i+(j-i)=j by omega] at h
  omega

theorem witness_dist {P H : Nat} (hp : 2≤P) (hh : 3≤H) :
    dist (witnessPos P H) = witness P H := by
  funext i
  have hs := dist_eq (witness_strict hp hh) i
  rw [witness_spacing hp hh] at hs
  omega

theorem sharp_witness {P H : Nat} (hp : 2≤P) (hh : 3≤H) :
    let p := witnessPos P H
    Strict p ∧ Repeat p P (P+H) ∧
    IsFixed (caAt (bits p) (P-1)) ∧
    (∀ t < P-1, ¬ OnCycle (caAt (bits p) t)) := by
  dsimp
  have hs := witness_strict hp hh
  have hr := witness_repeat (H := H) (show 0<P by omega)
  have hb : 2 ≤ dist (witnessPos P H) 0 := by
    rw [witness_dist hp hh]
    simp [witness]
    omega
  have hf := fixed_by_particles (show 0<P by omega) hs hr 0 hb
  refine ⟨hs,hr,hf,?_⟩
  intro t ht hc
  have hf' : IsFixed (caAt (caAt (bits (witnessPos P H)) t) (P-1-t)) := by
    rw [← caAt_add, show t+(P-1-t)=P-1 by omega]
    exact hf
  have h := cycle_plus_fixed hc _ hf'
  rw [bits_at hs] at h
  have hzero := (fixed_iff (strict_at hs t)).mp h
  rw [dist_at hs, witness_dist hp hh] at hzero
  exact hzero _ (witness_one hp ht)

theorem least_global {N : Nat} (hn : 5≤N) :
    ∃ p : Positions, Strict p ∧ Repeat p (N-3) N ∧
      OnCycle (caAt (bits p) (N-4)) ∧
      (∀ t < N-4, ¬ OnCycle (caAt (bits p) t)) := by
  have h := sharp_witness (P := N-3) (H := 3) (by omega) (by decide)
  dsimp at h
  rw [show N-3+3=N by omega, show N-3-1=N-4 by omega] at h
  exact ⟨_,h.1,h.2.1,fixed_onCycle h.2.2.1,h.2.2.2⟩

#print axioms upper_by_density
#print axioms upper_global
#print axioms sharp_witness
#print axioms least_global

end CA56528
