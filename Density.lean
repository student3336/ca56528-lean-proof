import Rings
namespace CA56528

theorem ordered_eq {a b : List Nat} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (hm : ∀ x, x ∈ a ↔ x ∈ b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      have hh := (hm y).mpr (by simp)
      simp at hh
  | cons x xs ih =>
    cases b with
    | nil =>
      have hh := (hm x).mp (by simp)
      simp at hh
    | cons y ys =>
      rw [List.pairwise_cons] at ha hb
      have hx := List.mem_cons.mp ((hm x).mp (by simp))
      have hy := List.mem_cons.mp ((hm y).mpr (by simp))
      have he : x=y := by
        rcases hx with he|he
        · exact he
        · have h := hb.1 x he
          rcases hy with he'|he'
          · exact he'.symm
          · have h' := ha.1 y he'
            omega
      subst y
      have hsm (v : Nat) : v ∈ xs ↔ v ∈ ys := by
        constructor
        · intro hv
          rcases List.mem_cons.mp ((hm v).mp (List.mem_cons.mpr (Or.inr hv))) with he|he
          · have := ha.1 v hv; omega
          · exact he
        · intro hv
          rcases List.mem_cons.mp ((hm v).mpr (List.mem_cons.mpr (Or.inr hv))) with he|he
          · have := hb.1 v hv; omega
          · exact he
      rw [ih ha.2 hb.2 hsm]

theorem count_at_zero {p : Positions} {P N : Nat} (_hp : 0<P)
    (hs : Strict p) (hr : Repeat p P N) (h0 : p 0=0) :
    (occupiedSites (bits p) N).length = P := by
  let L := (List.range P).map (fun j : Nat => (p j).toNat)
  have hP : p (P:Int) = (N:Int) := by simpa [h0] using hr 0
  have hnon (i : Int) (hi : 0 ≤ i) : 0 ≤ p i := by
    by_cases he : i = 0
    · simp [he,h0]
    · have hh := hs (i := 0) (j := i) (by omega)
      omega
  have hsorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [L]
    have hs' := hs (i := (i:Int)) (j := (j:Int)) (by omega)
    have hn := hnon i (by omega)
    omega
  have hm (x : Nat) : x ∈ occupiedSites (bits p) N ↔ x ∈ L := by
    unfold occupiedSites
    rw [List.mem_filter, List.mem_range, bits_true, List.mem_map]
    constructor
    · rintro ⟨hx,j,hj⟩
      have hj0 : 0 ≤ j := by
        by_cases hh : j<0
        · have hs' := hs (i := j) (j := 0) hh
          omega
        · omega
      have hjp : j < P := by
        by_cases hh : (P:Int)<j
        · have hs' := hs (i := P) (j := j) hh
          omega
        · by_cases he : j=(P:Int)
          · rw [he,hP] at hj; omega
          · omega
      refine ⟨j.toNat,List.mem_range.mpr (by omega),?_⟩
      rw [Int.toNat_of_nonneg hj0,hj]
      omega
    · rintro ⟨i,hI,he⟩
      have hi := List.mem_range.mp hI
      have hs' := hs (i := i) (j := P) (by omega)
      have hn := hnon i (by omega)
      rw [hP] at hs'
      exact ⟨by omega, ⟨i, by omega⟩⟩
  have he := ordered_eq (List.pairwise_lt_range.filter _) hsorted hm
  unfold occupiedSites
  rw [he]
  simp [L]

theorem density_upper_raw {N : Nat} (hn : 0<N) (b : Cells) (hb : SitePeriodic b N) :
    let P := (occupiedSites b N).length
    OnCycle (caAt b (if 3 ≤ N-P then P-1 else 0)) := by
  dsimp
  by_cases hp : 0<(occupiedSites b N).length
  · have h := upper_by_density hp hn (enum_strict hp) (enum_repeat hp)
    rw [enum_bits hn hb hp] at h
    exact h
  · rw [empty_bits hn hb (by omega),fixed_stays zero_fixed]
    exact fixed_onCycle zero_fixed

theorem density_sharp_raw {P H : Nat} (hp : 2≤P) (hh : 3≤H) :
    ∃ b : Cells, SitePeriodic b (P+H) ∧ (occupiedSites b (P+H)).length=P ∧
      OnCycle (caAt b (P-1)) ∧ (∀ t < P-1, ¬OnCycle (caAt b t)) := by
  let p := witnessPos P H
  obtain ⟨hs,hr,hfixed,hlower⟩ := sharp_witness hp hh
  have hz : p 0=0 := by simp [p,witnessPos]
  exact ⟨bits p,bits_repeat hr,count_at_zero (by omega) hs hr hz,fixed_onCycle hfixed,hlower⟩

#print axioms density_upper_raw
#print axioms density_sharp_raw
end CA56528
