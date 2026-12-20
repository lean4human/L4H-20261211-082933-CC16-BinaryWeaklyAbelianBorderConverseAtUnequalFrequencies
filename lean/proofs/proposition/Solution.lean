import Mathlib
import Target

-- Equal block counts and recurrent strip extrema.
open scoped BigOperators

def BorderExample.mask (kind : Fin 3) : ℕ := ![9826623561232, 5130696174165, 9771526884465] kind

def BorderExample.blockLetter (kind : Fin 3) (offset : ℕ) : Fin 2 :=
  if (BorderExample.mask kind).testBit offset then 1 else 0

def BorderExample.kind (block : ℕ) : Fin 3 :=
  if block % 3 ≠ 0 then 0
  else
    let j := block / 3
    if (Nat.sqrt j)^2 = j then 1
    else if (Nat.sqrt (j+1))^2 = j+1 then 2 else 0

def BorderExample.word (n : ℕ) : Fin 2 :=
  BorderExample.blockLetter (BorderExample.kind (n / 44)) (n % 44)

def BorderExample.count (s n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if BorderExample.word (s + i) = 1 then 1 else 0

def BorderExample.localCount (kind : Fin 3) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if BorderExample.blockLetter kind i = 1 then 1 else 0

def BorderExample.localHeight (kind : Fin 3) (n : ℕ) : ℤ :=
  11 * (BorderExample.localCount kind n : ℤ) - 5 * (n : ℤ)

def BorderExample.height (n : ℕ) : ℤ :=
  11 * (BorderExample.count 0 n : ℤ) - 5 * (n : ℤ)

theorem BorderExample.count_add (s m n : ℕ) :
    BorderExample.count s (m + n) =
      BorderExample.count s m + BorderExample.count (s + m) n := by
  induction n with
  | zero => simp [BorderExample.count]
  | succ n ih =>
    simp only [Nat.add_succ, BorderExample.count, Finset.sum_range_succ] at *
    rw [ih]
    simp only [Nat.add_assoc]

theorem BorderExample.count_in_block (k n : ℕ) (hn : n ≤ 44) :
    BorderExample.count (44 * k) n = BorderExample.localCount (BorderExample.kind k) n := by
  unfold BorderExample.count BorderExample.localCount
  apply Finset.sum_congr rfl
  intro i hi
  have hlt : i < 44 := (Finset.mem_range.mp hi).trans_le hn
  have hd : (44 * k + i) / 44 = k := by omega
  have hm : (44 * k + i) % 44 = i := by omega
  simp [BorderExample.word, hd, hm]

theorem BorderExample.block_twenty : ∀ k : Fin 3, BorderExample.localCount k 44 = 20 := by decide

theorem BorderExample.count_at_cut (k : ℕ) :
    BorderExample.count 0 (44 * k) = 20 * k := by
  induction k with
  | zero => simp [BorderExample.count]
  | succ k ih =>
    rw [Nat.mul_succ, BorderExample.count_add, zero_add, ih,
      BorderExample.count_in_block k 44 le_rfl, BorderExample.block_twenty, Nat.mul_succ]

theorem BorderExample.height_in_block (k i : ℕ) (hi : i < 44) :
    BorderExample.height (44 * k + i) = BorderExample.localHeight (BorderExample.kind k) i := by
  unfold BorderExample.height BorderExample.localHeight
  rw [BorderExample.count_add, zero_add, BorderExample.count_at_cut,
    BorderExample.count_in_block k i hi.le]
  push_cast
  ring

theorem BorderExample.height_eq (n : ℕ) :
    BorderExample.height n =
      BorderExample.localHeight (BorderExample.kind (n / 44)) (n % 44) := by
  have h := BorderExample.height_in_block (n / 44) (n % 44) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at h

theorem BorderExample.bounds_table :
    ∀ (k : Fin 3) (i : Fin 44),
      -52 ≤ BorderExample.localHeight k i.val ∧ BorderExample.localHeight k i.val ≤ 9 := by
  intro k
  fin_cases k <;> decide

theorem BorderExample.height_bounds (n : ℕ) :
    -52 ≤ BorderExample.height n ∧ BorderExample.height n ≤ 9 := by
  rw [BorderExample.height_eq]
  exact BorderExample.bounds_table _ ⟨n % 44, Nat.mod_lt _ (by decide)⟩

theorem BorderExample.low_table : BorderExample.localHeight 0 28 = -52 := by decide

theorem BorderExample.high_table : BorderExample.localHeight 0 40 = 9 := by decide

theorem BorderExample.extremes_near (n : ℕ) :
    (∃ i, n ≤ i ∧ i ≤ n + 160 ∧ BorderExample.height i = -52) ∧
    (∃ j, n ≤ j ∧ j ≤ n + 160 ∧ BorderExample.height j = 9) := by
  let k := n / 44 + 1
  let k' := if k % 3 = 0 then k + 1 else k
  have hk' : k ≤ k' ∧ k' ≤ k + 1 ∧ k' % 3 ≠ 0 := by
    dsimp [k']
    split <;> omega
  have hkind : BorderExample.kind k' = 0 := by simp [BorderExample.kind, hk'.2.2]
  refine ⟨⟨44 * k' + 28, ?_, ?_, ?_⟩, ⟨44 * k' + 40, ?_, ?_, ?_⟩⟩
  · dsimp [k] at hk'; omega
  · dsimp [k] at hk'; omega
  · rw [BorderExample.height_in_block k' 28 (by decide), hkind, BorderExample.low_table]
  · dsimp [k] at hk'; omega
  · dsimp [k] at hk'; omega
  · rw [BorderExample.height_in_block k' 40 (by decide), hkind, BorderExample.high_table]

-- The two marker blocks bound longer runs of the middle block.
def BorderExample.leftBlock (n : ℕ) := 3 * n ^ 2

def BorderExample.rightBlock (n : ℕ) := 3 * ((n + 1) ^ 2 - 1)

def BorderExample.leftEnd (n : ℕ) := 44 * BorderExample.leftBlock n + 43

def BorderExample.rightEnd (n : ℕ) := 44 * BorderExample.rightBlock n + 7

theorem BorderExample.block_gap (n : ℕ) :
    BorderExample.rightBlock n = BorderExample.leftBlock n + 6 * n := by
  have h : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  unfold BorderExample.rightBlock BorderExample.leftBlock
  omega

theorem BorderExample.left_kind (n : ℕ) :
    BorderExample.kind (BorderExample.leftBlock n) = 1 := by
  simp [BorderExample.leftBlock, BorderExample.kind, Nat.sqrt_eq']

theorem BorderExample.right_kind (n : ℕ) (hn : 0 < n) :
    BorderExample.kind (BorderExample.rightBlock n) = 2 := by
  have hs : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hpred : (n + 1) ^ 2 - 1 + 1 = (n + 1) ^ 2 := by omega
  have hroot : Nat.sqrt ((n + 1) ^ 2 - 1) = n := by
    exact (Nat.eq_sqrt'.mpr ⟨by omega, by omega⟩).symm
  unfold BorderExample.rightBlock BorderExample.kind
  have hdiv : 3 * ((n + 1) ^ 2 - 1) / 3 = (n + 1) ^ 2 - 1 := by omega
  simp only [Nat.mul_mod_right, ne_eq, not_true_eq_false, ite_false, hdiv]
  rw [hroot, hpred, Nat.sqrt_eq']
  have hne : n ^ 2 ≠ (n + 1) ^ 2 - 1 := by omega
  simp [hne]

theorem BorderExample.middle_kind (n k : ℕ)
    (hl : BorderExample.leftBlock n < k) (hr : k < BorderExample.rightBlock n) :
    BorderExample.kind k = 0 := by
  by_cases hmod : k % 3 = 0
  · unfold BorderExample.leftBlock at hl
    unfold BorderExample.rightBlock at hr
    have hdiv₁ : n ^ 2 < k / 3 := by omega
    have hdiv₂ : k / 3 + 1 < (n + 1) ^ 2 := by omega
    have hroot : Nat.sqrt (k / 3) = n :=
      (Nat.eq_sqrt'.mpr ⟨hdiv₁.le, by omega⟩).symm
    have hroot' : Nat.sqrt (k / 3 + 1) = n :=
      (Nat.eq_sqrt'.mpr ⟨by omega, hdiv₂⟩).symm
    have hne : n ^ 2 ≠ k / 3 := ne_of_lt hdiv₁
    have hne' : n ^ 2 ≠ k / 3 + 1 := by omega
    simp [BorderExample.kind, hmod, hroot, hroot', hne, hne']
  · simp [BorderExample.kind, hmod]

theorem BorderExample.left_height (n : ℕ) :
    BorderExample.height (BorderExample.leftEnd n) = 5 := by
  rw [BorderExample.leftEnd, BorderExample.height_in_block _ _ (by decide),
    BorderExample.left_kind]
  decide

theorem BorderExample.right_height (n : ℕ) (hn : 0 < n) :
    BorderExample.height (BorderExample.rightEnd n) = 9 := by
  rw [BorderExample.rightEnd, BorderExample.height_in_block _ _ (by decide),
    BorderExample.right_kind n hn]
  decide

theorem BorderExample.in_fragment (n x : ℕ) (hn : 0 < n)
    (hl : BorderExample.leftEnd n < x) (hr : x < BorderExample.rightEnd n) :
    (∃ k i : ℕ, BorderExample.leftBlock n < k ∧ k < BorderExample.rightBlock n ∧
      i < 44 ∧ x = 44 * k + i ∧ BorderExample.height x = BorderExample.localHeight 0 i) ∨
    (∃ i : ℕ, i < 7 ∧ x = 44 * BorderExample.rightBlock n + i ∧
      BorderExample.height x = BorderExample.localHeight 2 i) := by
  unfold BorderExample.leftEnd at hl
  unfold BorderExample.rightEnd at hr
  have hm : x = 44 * (x / 44) + x % 44 := by omega
  have hk : BorderExample.leftBlock n < x / 44 := by omega
  have hkr : x / 44 ≤ BorderExample.rightBlock n := by omega
  have hi : x % 44 < 44 := Nat.mod_lt _ (by decide)
  rcases lt_or_eq_of_le hkr with hb | hb
  · refine Or.inl ⟨x / 44, x % 44, hk, hb, hi, hm, ?_⟩
    rw [BorderExample.height_eq, BorderExample.middle_kind n _ hk hb]
  · refine Or.inr ⟨x % 44, by omega, by omega, ?_⟩
    rw [BorderExample.height_eq, hb, BorderExample.right_kind n hn]

theorem BorderExample.s_prefix :
    ∀ i : Fin 44, let h := BorderExample.localHeight 0 i.val
      h ≠ 5 ∧ (5 < h → i.val = 40 ∧ h = 9) := by decide

theorem BorderExample.b_prefix :
    ∀ i : Fin 7, let h := BorderExample.localHeight 2 i.val
      h ≠ 5 ∧ (5 < h → i.val = 1 ∧ h = 6) := by decide

def BorderExample.suffixResiduesOk (i : ℕ) (height : ℤ) : Prop :=
  let e := 9 - height
  e ≠ 1 ∧ (0 < e → e % 4 = 0 → (7 - (i : ℤ)) % 44 ≠ (41 * (e / 4)) % 44)

theorem BorderExample.s_suffix :
    ∀ i : Fin 44, BorderExample.suffixResiduesOk i.val (BorderExample.localHeight 0 i.val) := by
  unfold BorderExample.suffixResiduesOk
  decide

theorem BorderExample.b_suffix :
    ∀ i : Fin 7, BorderExample.suffixResiduesOk i.val (BorderExample.localHeight 2 i.val) := by
  unfold BorderExample.suffixResiduesOk
  decide

-- The only positive prefix possibilities lead to incompatible suffix lengths.
theorem BorderExample.equal_frequency_height (s u e v : ℕ)
    (hv : v ≤ e)
    (same : BorderExample.count s u * v = BorderExample.count (e - v) v * u) :
    (BorderExample.height (s + u) - BorderExample.height s) * (v : ℤ) =
      (BorderExample.height e - BorderExample.height (e - v)) * (u : ℤ) := by
  have he : e - v + v = e := by omega
  have h₁ := BorderExample.count_add 0 s u
  have h₂ := BorderExample.count_add 0 (e-v) v
  rw [zero_add] at h₁
  rw [zero_add, he] at h₂
  unfold BorderExample.height
  rw [h₁, h₂]
  push_cast
  have hsame : (BorderExample.count s u : ℤ) * (v : ℤ) =
      (BorderExample.count (e - v) v : ℤ) * (u : ℤ) := by exact_mod_cast same
  nlinarith

theorem BorderExample.four_congruence (d v u : ℤ)
    (hu : u % 44 = 41) (h : 4 * v = d * u) :
    d % 4 = 0 ∧ v % 44 = (41 * (d / 4)) % 44 := by
  have hu' : u % 4 = 1 := by omega
  have hdiv := congrArg (fun x : ℤ => x % 4) h
  have hdiv' : d % 4 = 0 := by
    have hleft : (4 * v) % 4 = 0 := by simp
    rw [hleft, Int.mul_emod d u, hu', mul_one, Int.emod_emod] at hdiv
    exact hdiv.symm
  have hd : d = 4 * (d / 4) := by omega
  have hv : v = (d / 4) * u := by
    calc
      v = (4 * v) / 4 := by omega
      _ = (d * u) / 4 := by rw [h]
      _ = (d / 4) * u := by
        have heq : d * u = 4 * ((d / 4) * u) := by
          calc
            d * u = (4 * (d / 4)) * u := congrArg (fun x => x * u) hd
            _ = 4 * ((d / 4) * u) := by ring
        rw [heq]
        omega
  refine ⟨hdiv', ?_⟩
  calc
    v % 44 = ((d / 4) * u) % 44 := congrArg (fun x => x % 44) hv
    _ = ((d / 4 % 44) * 41) % 44 := by rw [Int.mul_emod, hu]
    _ = (41 * (d / 4)) % 44 := by
      conv_rhs => rw [mul_comm, Int.mul_emod, show (41 : ℤ) % 44 = 41 by decide]

theorem BorderExample.no_border (n : ℕ) (hn : 0 < n)
    (u v : ℕ) (hu₀ : 0 < u) (hv₀ : 0 < v)
    (hu : u < BorderExample.rightEnd n - BorderExample.leftEnd n)
    (hv : v < BorderExample.rightEnd n - BorderExample.leftEnd n) :
    BorderExample.count (BorderExample.leftEnd n) u * v ≠
      BorderExample.count (BorderExample.rightEnd n - v) v * u := by
  intro h
  let s := BorderExample.leftEnd n
  let e := BorderExample.rightEnd n
  have he : v ≤ e := by dsimp [e]; omega
  have hratio := BorderExample.equal_frequency_height s u e v he h
  rw [BorderExample.left_height, BorderExample.right_height n hn] at hratio
  let d := BorderExample.height (s + u) - 5
  let f := 9 - BorderExample.height (e - v)
  change d * (v : ℤ) = f * (u : ℤ) at hratio
  have huf : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu₀
  have hvf : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv₀
  have hf : 0 ≤ f := by
    have hbound := (BorderExample.height_bounds (e-v)).2
    dsimp [f]
    omega
  have hdp : 0 ≤ d := by
    by_contra! hd
    exact (not_lt_of_ge (mul_nonneg hf huf.le)) (hratio ▸ mul_neg_of_neg_of_pos hd hvf)
  have hprefix := BorderExample.in_fragment n (s + u) hn (by dsimp [s]; omega)
    (by dsimp [s]; omega)
  have hsuffix := BorderExample.in_fragment n (e-v) hn (by dsimp [e]; omega)
    (by dsimp [e]; omega)
  have hsuffix_congruence : ∃ i : ℕ,
      (v : ℤ) % 44 = (7 - (i : ℤ)) % 44 ∧ BorderExample.suffixResiduesOk i (BorderExample.height (e-v)) := by
    rcases hsuffix with ⟨k, i, _, _, hi, heq, hh⟩ | ⟨i, hi, heq, hh⟩
    · refine ⟨i, ?_, ?_⟩
      · have hend : e = 44 * BorderExample.rightBlock n + 7 := rfl
        omega
      · rw [hh]
        exact BorderExample.s_suffix ⟨i, hi⟩
    · refine ⟨i, ?_, ?_⟩
      · have hend : e = 44 * BorderExample.rightBlock n + 7 := rfl
        omega
      · rw [hh]
        exact BorderExample.b_suffix ⟨i, hi⟩
  obtain ⟨i, hvm, hres⟩ := hsuffix_congruence
  change f ≠ 1 ∧ (0 < f → f % 4 = 0 → (7 - (i : ℤ)) % 44 ≠ (41 * (f / 4)) % 44) at hres
  rcases hprefix with ⟨k, j, _, _, hj, heq, hh⟩ | ⟨j, hj, heq, hh⟩
  · have htable := BorderExample.s_prefix ⟨j, hj⟩
    change BorderExample.localHeight 0 j ≠ 5 ∧
      (5 < BorderExample.localHeight 0 j → j = 40 ∧ BorderExample.localHeight 0 j = 9) at htable
    have hpositive : 5 < BorderExample.localHeight 0 j := by dsimp [d] at hdp; omega
    obtain ⟨rfl, h9⟩ := htable.2 hpositive
    have h4 : d = 4 := by dsimp [d]; omega
    have hus : (u : ℤ) % 44 = 41 := by
      have hs : s = 44 * BorderExample.leftBlock n + 43 := rfl
      omega
    have hf' : 0 < f := by
      by_contra! h0
      have hf0 : f = 0 := by omega
      rw [h4, hf0, zero_mul] at hratio
      omega
    rw [h4] at hratio
    obtain ⟨hdiv, hvm'⟩ := BorderExample.four_congruence f v u hus hratio
    exact hres.2 hf' hdiv (hvm.symm.trans hvm')
  · have htable := BorderExample.b_prefix ⟨j, hj⟩
    change BorderExample.localHeight 2 j ≠ 5 ∧
      (5 < BorderExample.localHeight 2 j → j = 1 ∧ BorderExample.localHeight 2 j = 6) at htable
    have hpositive : 5 < BorderExample.localHeight 2 j := by dsimp [d] at hdp; omega
    obtain ⟨rfl, h6⟩ := htable.2 hpositive
    have h1 : d = 1 := by dsimp [d]; omega
    rw [h1, one_mul] at hratio
    have hf' : 0 < f := by
      by_contra! h0
      have hf0 : f = 0 := by omega
      rw [hf0, zero_mul] at hratio
      omega
    have huv : (v : ℤ) < 2 * (u : ℤ) := by
      have hs : s = 44 * BorderExample.leftBlock n + 43 := rfl
      have hend : e = 44 * BorderExample.rightBlock n + 7 := rfl
      have hgap := BorderExample.block_gap n
      have hvlen : v < e - s := hv
      clear * - hn hs hend hgap hvlen heq
      omega
    have hf1 : f = 1 := by
      by_contra hne
      have htwo : 2 ≤ f := by omega
      have hge := mul_le_mul_of_nonneg_right htwo huf.le
      omega
    exact hres.1 hf1

-- Arbitrarily long unbordered factors violate the frozen proposition.
theorem BorderExample.many_unbordered (L : ℕ) :
    ∃ s length : ℕ, L < length ∧
      ∀ u v : ℕ, 0 < u → u < length → 0 < v → v < length →
        BorderExample.count s u * v ≠ BorderExample.count (s + (length - v)) v * u := by
  let n := L + 1
  let s := BorderExample.leftEnd n
  let e := BorderExample.rightEnd n
  have hn : 0 < n := by dsimp [n]; omega
  have hgap := BorderExample.block_gap n
  have hs : s = 44 * BorderExample.leftBlock n + 43 := rfl
  have he : e = 44 * BorderExample.rightBlock n + 7 := rfl
  have hlen : L < e - s := by have hn' : n = L + 1 := rfl; omega
  refine ⟨s, e - s, hlen, fun u v hu₀ hu hv₀ hv => ?_⟩
  have hdiff : s + (e - s - v) = e - v := by omega
  rw [hdiff]
  exact BorderExample.no_border n hn u v hu₀ hv₀ hu hv

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  specialize h BorderExample.word
  have periodic : ∃ (cut : ℕ → ℕ) (B : ℕ),
      (∀ i, cut i < cut (i+1) ∧ cut (i+1) - cut i ≤ B) ∧
      (∀ i j, BorderExample.count (cut i) (cut (i+1) - cut i) * (cut (j+1) - cut j) =
        BorderExample.count (cut j) (cut (j+1) - cut j) * (cut (i+1) - cut i)) ∧
      2 * BorderExample.count (cut 0) (cut (0+1) - cut 0) ≠ cut (0+1) - cut 0 := by
    have diff (i : ℕ) : 44 * (i+1) - 44*i = 44 := by omega
    have counts (i : ℕ) : BorderExample.count (44*i) 44 = 20 := by
      rw [BorderExample.count_in_block i 44 le_rfl, BorderExample.block_twenty]
    refine ⟨fun i => 44*i, 44, ?_, ?_, ?_⟩
    · intro i
      constructor
      · change 44 * i < 44 * (i + 1)
        omega
      · exact (diff i).le
    · intro i j
      rw [diff i, diff j, counts i, counts j]
    · simpa only [diff, counts] using (show 2 * 20 ≠ 44 by decide)
  let G : ℕ → ℚ := fun i => 2 * (BorderExample.count 0 i : ℚ) - (i : ℚ)
  have hG (i : ℕ) : G i = (2 * (BorderExample.height i : ℚ) - (i : ℚ)) / 11 := by
    unfold G BorderExample.height
    push_cast
    ring
  have strip : ∃ (slope lower upper : ℚ) (L U : ℕ),
      (∀ i : ℕ, slope * (i : ℚ) + lower ≤ G i ∧ G i ≤ slope * (i : ℚ) + upper) ∧
      (∀ n, ∃ i, n ≤ i ∧ i ≤ n + L ∧ G i = slope * (i : ℚ) + lower) ∧
      (∀ n, ∃ j, n ≤ j ∧ j ≤ n + U ∧ G j = slope * (j : ℚ) + upper) := by
    refine ⟨-1/11, -104/11, 18/11, 160, 160, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨hl, hu⟩ := BorderExample.height_bounds i
      have hl' : (-52 : ℚ) ≤ (BorderExample.height i : ℚ) := by exact_mod_cast hl
      have hu' : (BorderExample.height i : ℚ) ≤ 9 := by exact_mod_cast hu
      rw [hG]
      constructor <;> linarith
    · intro n
      obtain ⟨i, hni, hin, hi⟩ := (BorderExample.extremes_near n).1
      refine ⟨i, hni, hin, ?_⟩
      rw [hG, hi]
      push_cast
      ring
    · intro n
      obtain ⟨j, hnj, hjn, hj⟩ := (BorderExample.extremes_near n).2
      refine ⟨j, hnj, hjn, ?_⟩
      rw [hG, hj]
      push_cast
      ring
  obtain ⟨L, hL⟩ := h periodic strip
  obtain ⟨s, n, hn, hbad⟩ := BorderExample.many_unbordered L
  obtain ⟨u, v, hu, hun, hv, hvn, hs⟩ := hL s n hn
  exact hbad u v hu hun hv hvn hs
