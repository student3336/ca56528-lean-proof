import Sharp
namespace CA56528

def SitePeriodic (b : Cells) (N : Nat) : Prop := ∀ x, b (x+N) = b x

theorem site_mul {b : Cells} {N : Nat} (h : SitePeriodic b N) (x k : Int) :
    b (x+k*(N:Int)) = b x := by
  have he : Periodic (fun z => (b z).toNat) N := fun z => congrArg Bool.toNat (h z)
  have hg := periodic_mul he x k
  cases h1 : b (x+k*(N:Int)) <;> cases h2 : b x <;> simp_all

theorem site_mod {b : Cells} {N : Nat} (h : SitePeriodic b N) (x : Int) :
    b (x%(N:Int)) = b x := by
  have hh := Int.emod_add_ediv x (N:Int)
  rw [Int.mul_comm (N:Int)] at hh
  exact (site_mul h _ _).symm.trans (congrArg b hh)

def occupiedSites (b : Cells) (N : Nat) : List Nat := (List.range N).filter (fun n => b n)

def enumerate (sites : List Nat) (N : Nat) : Positions := fun j =>
  (j/(sites.length:Int)) * N + (sites[(j%(sites.length:Int)).toNat]?.getD 0 : Int)

theorem index_lt (sites : List Nat) (hp : 0<sites.length) (j : Int) :
    (j%(sites.length:Int)).toNat < sites.length := by
  have hm := Int.emod_lt_of_pos j (show (0:Int)<sites.length by omega)
  have h0 := Int.emod_nonneg j (show (sites.length:Int)≠0 by omega)
  omega

theorem eval_enum (sites : List Nat) (N : Nat) (hp : 0<sites.length) (j : Int) :
    enumerate sites N j =
      (j/(sites.length:Int))*N + (sites[(j%(sites.length:Int)).toNat]'(index_lt sites hp j) : Int) := by
  unfold enumerate
  rw [List.getElem?_eq_getElem (index_lt sites hp j)]
  rfl

theorem enum_repeat {sites : List Nat} {N : Nat} (hp : 0<sites.length) :
    Repeat (enumerate sites N) sites.length N := by
  intro j
  have hn : (sites.length:Int) ≠ 0 := by omega
  have he : (j+(sites.length:Int))/(sites.length:Int) = j/(sites.length:Int)+1 := by
    rw [Int.add_ediv_of_dvd_right (Int.dvd_refl _), Int.ediv_self hn]
  have hm : (j+(sites.length:Int))%(sites.length:Int) = j%(sites.length:Int) := by simp [Int.add_emod]
  simp only [enumerate, he, hm,Int.add_mul,Int.one_mul]
  omega

theorem enum_strict {b : Cells} {N : Nat} (hp : 0<(occupiedSites b N).length) :
    Strict (enumerate (occupiedSites b N) N) := by
  intro i j hij
  let xs := occupiedSites b N
  let P := (xs.length:Int)
  change enumerate xs N i < enumerate xs N j
  rw [eval_enum xs N hp i,eval_enum xs N hp j]
  have hq := Int.ediv_le_ediv (c := P) (by dsimp [P,xs]; omega) (Int.le_of_lt hij)
  have xi := List.getElem_mem (index_lt xs hp i)
  have xj := List.getElem_mem (index_lt xs hp j)
  have bound (v : Nat) (hv : v ∈ xs) : v < N :=
    List.mem_range.mp (List.mem_filter.mp hv).1
  have hi := bound _ xi
  have hj := bound _ xj
  change i/P*N + _ < j/P*N + _
  by_cases he : i/P=j/P
  · have hh : i%P < j%P := by
      have hi' := Int.emod_add_ediv i P
      have hj' := Int.emod_add_ediv j P
      rw [he] at hi'
      omega
    have hi0 := Int.emod_nonneg i (show P ≠ 0 by dsimp [P,xs]; omega)
    have hj0 := Int.emod_nonneg j (show P ≠ 0 by dsimp [P,xs]; omega)
    have hv : (i%P).toNat < (j%P).toNat := by omega
    have hpw : List.Pairwise (fun a b : Nat => a<b) xs :=
      List.pairwise_lt_range.filter _
    have hh' := List.pairwise_iff_getElem.mp hpw _ _ (index_lt xs hp i) (index_lt xs hp j) hv
    rw [he]
    omega
  · have hqr : i/P+1 ≤ j/P := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hqr (show (0:Int) ≤ N by omega)
    rw [Int.add_mul,Int.one_mul] at hm
    omega

theorem enum_bits {b : Cells} {N : Nat} (hn : 0<N) (hb : SitePeriodic b N)
    (hp : 0<(occupiedSites b N).length) : bits (enumerate (occupiedSites b N) N) = b := by
  let xs := occupiedSites b N
  let P := (xs.length:Int)
  have hP : P ≠ 0 := by dsimp [P,xs]; omega
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [bits_true]
  constructor
  · rintro ⟨i,hi⟩
    change enumerate xs N i = x at hi
    rw [eval_enum xs N hp i] at hi
    let v := xs[(i%P).toNat]'(index_lt xs hp i)
    change i/P*N+(v:Int)=x at hi
    have hv := (List.mem_filter.mp (List.getElem_mem (index_lt xs hp i))).2
    change b v = true at hv
    rw [← hi,Int.add_comm,site_mul hb]
    exact hv
  · intro hx
    let v := (x%(N:Int)).toNat
    have hv : (v:Int) = x%(N:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hlt : v<N := by
      have hh := Int.emod_lt_of_pos x (show (0:Int)<N by omega)
      omega
    have hmem : v ∈ xs := List.mem_filter.mpr
      ⟨List.mem_range.mpr hlt,by rw [hv,site_mod hb]; exact hx⟩
    obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hmem
    let q := x/(N:Int)
    let i : Int := (k:Int)+P*q
    have hki : (k:Int)<P := by change (k:Int)<(xs.length:Int); omega
    have hq : i/P=q := by
      dsimp [i]
      rw [Int.add_mul_ediv_left _ _ hP, Int.ediv_eq_zero_of_lt (by omega) hki, Int.zero_add]
    have hm : i%P=(k:Int) := by
      dsimp [i]
      rw [Int.add_emod]
      simp [Int.emod_eq_of_lt (by omega : 0 ≤ (k:Int)) hki]
    refine ⟨i,?_⟩
    change enumerate xs N i = x
    unfold enumerate
    change i/P*N + (xs[(i%P).toNat]?.getD 0 : Int) = x
    rw [hq,hm,Int.toNat_ofNat,List.getElem?_eq_getElem hk]
    simp only [Option.getD_some,he,hv]
    rw [Int.mul_comm q]
    exact Int.ediv_add_emod x (N:Int)

theorem empty_bits {b : Cells} {N : Nat} (hn : 0<N) (hb : SitePeriodic b N)
    (he : (occupiedSites b N).length = 0) : b = (fun _ => false) := by
  funext x
  by_cases hx : b x = true
  · let v := (x%(N:Int)).toNat
    have hv : (v:Int) = x%(N:Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hh := Int.emod_lt_of_pos x (show (0:Int)<N by omega)
    have hmem : v ∈ occupiedSites b N := List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),by rw [hv,site_mod hb]; exact hx⟩
    obtain ⟨i,hi,_⟩ := List.mem_iff_getElem.mp hmem
    omega
  · exact Bool.eq_false_iff.mpr hx

theorem zero_fixed : IsFixed (fun _ => false) := by
  funext x
  change rule false false false false = false
  decide

theorem raw_upper {N : Nat} (hn : 0<N) (b : Cells) (hb : SitePeriodic b N) :
    OnCycle (caAt b (N-4)) := by
  by_cases hp : 0<(occupiedSites b N).length
  · rw [← enum_bits hn hb hp]
    exact upper_global hp hn (enum_strict hp) (enum_repeat hp)
  · rw [empty_bits hn hb (by omega), fixed_stays zero_fixed]
    exact fixed_onCycle zero_fixed

theorem sharp_all_rings {N : Nat} (hn : 0<N) :
    (∀ b : Cells, SitePeriodic b N → OnCycle (caAt b (N-4))) ∧
    ∃ b : Cells, SitePeriodic b N ∧ OnCycle (caAt b (N-4)) ∧
      ∀ t < N-4, ¬ OnCycle (caAt b t) := by
  refine ⟨fun b hb => raw_upper hn b hb, ?_⟩
  by_cases h5 : 5≤N
  · obtain ⟨p,_,hr,hc,hh⟩ := least_global h5
    exact ⟨bits p,bits_repeat hr,hc,hh⟩
  · exact ⟨fun _ => false,fun _ => rfl,raw_upper hn _ (fun _ => rfl),fun t ht => by omega⟩

#print axioms motion_bits
#print axioms sharp_all_rings
end CA56528
