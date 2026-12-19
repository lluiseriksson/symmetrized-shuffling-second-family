/-
  SymmetrizedShuffling.lean
  Pure-Init Lean 4.36.0 formalization of core universal identities and exact
  finite certificates for the second symmetrized shuffling family
  nu_{(2^k, 1^{n-2k})} on S_n (Reiner, Saliola, and Welker, Mem. AMS 2014).

  No Mathlib, no sorry, no custom axioms, no native_decide.
-/

namespace SymmetrizedShuffling

/-- Pure-Init binomial coefficient `C(n, k)` via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binom_succ_succ, binom_zero_right, ih]
    omega

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      rw [binom_succ_succ, ih (by omega), ih (by omega)]

theorem binom_succ_right_eq (n k : Nat) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  induction n generalizing k with
  | zero =>
    simp [binom_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      simp [binom_one_right, binom_zero_right]
    | succ k' =>
      rw [binom_succ_succ n (k' + 1)]
      by_cases hle : k' + 1 ≤ n
      · have h1 := ih k'
        have h2 := ih (k' + 1)
        have hstep :
            (k' + 2) * (binom n (k' + 1) + binom n (k' + 2)) =
              (k' + 1) * binom n (k' + 1) + binom n (k' + 1) +
                (k' + 2) * binom n (k' + 2) := by
          rw [Nat.mul_add]
          rw [show k' + 2 = (k' + 1) + 1 from rfl, Nat.add_mul (k' + 1) 1, Nat.one_mul]
        rw [hstep, h1, h2]
        have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = 1 + (n - (k' + 1)) := by omega
        rw [hsub1, binom_succ_succ n k', Nat.mul_add]
        have hrhs :
            (n - k') * binom n (k' + 1) =
              binom n (k' + 1) + (n - (k' + 1)) * binom n (k' + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul]
        rw [hrhs]
        omega
      · have hgt1 : n < k' + 1 := by omega
        have hgt2 : n < k' + 2 := by omega
        rw [binom_eq_zero_of_lt hgt1, binom_eq_zero_of_lt hgt2]
        rw [binom_succ_succ n k', binom_eq_zero_of_lt hgt1]
        have hsub : n + 1 - (k' + 1) = 0 := by omega
        rw [hsub]
        simp

/-- Integer sign function. -/
def sgnInt (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

/-- Adjacent transposition swapping `2 * r` and `2 * r + 1`. -/
def adjSwap (r x : Nat) : Nat :=
  if x == 2 * r then 2 * r + 1
  else if x == 2 * r + 1 then 2 * r
  else x

/-- `adjSwap r` is an involution on all `Nat`. -/
theorem adjSwap_involutive (r x : Nat) : adjSwap r (adjSwap r x) = x := by
  unfold adjSwap
  by_cases h1 : x == 2 * r
  · have hx : x = 2 * r := beq_iff_eq.mp h1
    subst hx
    simp
  · by_cases h2 : x == 2 * r + 1
    · have hx : x = 2 * r + 1 := beq_iff_eq.mp h2
      subst hx
      simp
    · simp [h1, h2]

/-- Core order-preservation lemma for Theorem 1's sign-reversing involution:
    if `{x, y} ≠ {2r, 2r+1}`, then `adjSwap r` preserves strict order. -/
theorem adjSwap_preserves_lt (r x y : Nat)
    (hne1 : ¬ (x = 2 * r ∧ y = 2 * r + 1))
    (hne2 : ¬ (x = 2 * r + 1 ∧ y = 2 * r)) :
    adjSwap r x < adjSwap r y ↔ x < y := by
  unfold adjSwap
  by_cases hx1 : x = 2 * r
  · subst hx1
    have hy2 : y ≠ 2 * r + 1 := fun hy => hne1 ⟨rfl, hy⟩
    by_cases hy1 : y = 2 * r
    · subst hy1; simp
    · simp [hy1, hy2]; omega
  · by_cases hx2 : x = 2 * r + 1
    · subst hx2
      have hy1 : y ≠ 2 * r := fun hy => hne2 ⟨rfl, hy⟩
      by_cases hy2 : y = 2 * r + 1
      · subst hy2; simp
      · simp [hy1, hy2]; omega
    · by_cases hy1 : y = 2 * r
      · subst hy1; simp [hx1, hx2]; omega
      · by_cases hy2 : y = 2 * r + 1
        · subst hy2; simp [hx1, hx2]; omega
        · simp [hx1, hx2, hy1, hy2]

/-- Core sign-reversal lemma for Theorem 1's involution:
    when `{x, y} ≠ {2r, 2r+1}`, swapping inputs and applying `adjSwap r`
    strictly negates `sgnInt (y - x)`. -/
theorem adjSwap_sgn_neg (r x y : Nat)
    (hne1 : ¬ (x = 2 * r ∧ y = 2 * r + 1))
    (hne2 : ¬ (x = 2 * r + 1 ∧ y = 2 * r)) :
    sgnInt ((adjSwap r x : Int) - (adjSwap r y : Int)) =
      - sgnInt ((y : Int) - (x : Int)) := by
  unfold sgnInt
  have h1 := adjSwap_preserves_lt r y x
    (fun ⟨ha, hb⟩ => hne2 ⟨hb, ha⟩)
    (fun ⟨ha, hb⟩ => hne1 ⟨hb, ha⟩)
  have h2 := adjSwap_preserves_lt r x y hne1 hne2
  by_cases hlt : x < y
  · have hlt' : adjSwap r x < adjSwap r y := h2.mpr hlt
    simp only [show ¬ ((adjSwap r x : Int) - (adjSwap r y : Int) > 0) by omega,
               show (adjSwap r x : Int) - (adjSwap r y : Int) < 0 by omega,
               show (y : Int) - (x : Int) > 0 by omega,
               ite_false, ite_true]
  · by_cases heq : x = y
    · subst heq; simp
    · have hgt : y < x := by omega
      have hgt' : adjSwap r y < adjSwap r x := h1.mpr hgt
      simp only [show (adjSwap r x : Int) - (adjSwap r y : Int) > 0 by omega,
                 show ¬ ((y : Int) - (x : Int) > 0) by omega,
                 show (y : Int) - (x : Int) < 0 by omega,
                 ite_true, ite_false]
      decide

/-- `adjSwap r` preserves membership of unordered pairs in the standard matching. -/
theorem adjSwap_pair_iff (r q x y : Nat) :
    ((adjSwap r x = 2 * q ∧ adjSwap r y = 2 * q + 1) ∨
     (adjSwap r x = 2 * q + 1 ∧ adjSwap r y = 2 * q)) ↔
    ((x = 2 * q ∧ y = 2 * q + 1) ∨
     (x = 2 * q + 1 ∧ y = 2 * q)) := by
  by_cases hqr : q = r
  · subst hqr
    have hswap : ∀ z,
        (adjSwap q z = 2 * q ↔ z = 2 * q + 1) ∧
        (adjSwap q z = 2 * q + 1 ↔ z = 2 * q) := by
      intro z
      unfold adjSwap
      by_cases h1 : z = 2 * q
      · subst h1; constructor <;> simp
      · by_cases h2 : z = 2 * q + 1
        · subst h2; constructor <;> simp
        · simp [h1, h2]
    have hx := hswap x
    have hy := hswap y
    rw [hx.1, hx.2, hy.1, hy.2, Or.comm]
  · have hfix : ∀ z,
        (adjSwap r z = 2 * q ↔ z = 2 * q) ∧
        (adjSwap r z = 2 * q + 1 ↔ z = 2 * q + 1) := by
      intro z
      unfold adjSwap
      by_cases h1 : z = 2 * r
      · subst h1; constructor <;> simp <;> omega
      · by_cases h2 : z = 2 * r + 1
        · subst h2; constructor <;> simp <;> omega
        · simp [h1, h2]
    have hx := hfix x
    have hy := hfix y
    simp [hx.1, hx.2, hy.1, hy.2]

/-- Normal-step sign difference identity used in Theorem 3. -/
theorem sgn_diff_step (i j v : Int) (hij : i < j) :
    sgnInt (v - i) - sgnInt (v - j) =
      if i < v ∧ v < j then 2
      else if v = i ∨ v = j then 1
      else 0 := by
  unfold sgnInt
  by_cases h1 : v < i
  · have : ¬ (i < v ∧ v < j) := by omega
    have : ¬ (v = i ∨ v = j) := by omega
    simp_all; omega
  · by_cases h2 : v = i
    · subst h2; simp; omega
    · by_cases h3 : v < j
      · have : i < v ∧ v < j := by omega
        simp_all; omega
      · by_cases h4 : v = j
        · subst h4; simp; omega
        · have : ¬ (i < v ∧ v < j) := by omega
          have : ¬ (v = i ∨ v = j) := by omega
          simp_all; omega

/-- Algebraic core of Case B crossing removal in Theorem 3:
    `(t1 - t2) * (t1 + t2) = t1^2 - t2^2`, which vanishes modulo `(t1^2, t2^2)`. -/
theorem caseB_squarefree_cancel (t1 t2 : Int) :
    (t1 - t2) * (t1 + t2) = t1 * t1 - t2 * t2 := by
  have h1 : (t1 - t2) * (t1 + t2) = t1 * t1 + t1 * t2 - t2 * t1 - t2 * t2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, Int.mul_comm t2 t1]
  omega

/-- Direct indexed sum `∑_{u=0}^{n-1} C(u, t) * C(n - 1 - u, s)`. -/
def binomConv (n t s : Nat) : Nat :=
  (List.range n).foldl (fun acc u => acc + binom u t * binom (n - 1 - u) s) 0

private theorem foldl_sum_congr {α β : Type} [Add α] (l : List β) (f g : β → α) (init : α)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact ih (init + g x) (fun y hy => h y (by simp [hy]))

private theorem foldl_add_init {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

private theorem foldl_add_init_int {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x)]
    omega

theorem binomConv_succ (n t s : Nat) :
    binomConv (n + 1) t s =
      binom 0 t * binom n s +
      (List.range n).foldl (fun acc u => acc + binom (u + 1) t * binom (n - 1 - u) s) 0 := by
  unfold binomConv
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.zero_add]
  have hsub1 : n + 1 - 1 - 0 = n := by omega
  rw [hsub1]
  have hcong :
      (List.range n).foldl (fun x y => x + binom y.succ t * binom (n + 1 - 1 - y.succ) s)
        (binom 0 t * binom n s) =
      (List.range n).foldl (fun x y => x + binom (y + 1) t * binom (n - 1 - y) s)
        (binom 0 t * binom n s) := by
    refine foldl_sum_congr (List.range n) _ _ _ ?_
    intro y _
    have hsub : n + 1 - 1 - y.succ = n - 1 - y := by omega
    rw [hsub]
  rw [hcong]
  exact foldl_add_init (List.range n) (fun u => binom (u + 1) t * binom (n - 1 - u) s)
    (binom 0 t * binom n s)

private theorem foldl_add_split {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_init xs (fun y => f y + g y) (f x + g x)]
    rw [foldl_add_init xs f (f x), foldl_add_init xs g (g x)]
    rw [ih]
    omega

/-- Exact Chu-Vandermonde identity (all `n, t, s : Nat`):
    `∑_{u=0}^{n-1} C(u, t) * C(n - 1 - u, s) = C(n, t + s + 1)`. -/
theorem binomConv_eq_choose (n t s : Nat) :
    binomConv n t s = binom n (t + s + 1) := by
  induction n generalizing t with
  | zero =>
    unfold binomConv
    simp [binom_zero_succ]
  | succ n ih =>
    rw [binomConv_succ]
    cases t with
    | zero =>
      have hfold :
          (List.range n).foldl (fun acc u => acc + binom (u + 1) 0 * binom (n - 1 - u) s) 0 =
            binomConv n 0 s := by
        unfold binomConv
        refine foldl_sum_congr (List.range n) _ _ 0 ?_
        intro u _
        simp [binom_zero_right]
      rw [hfold, ih 0, binom_zero_right, Nat.one_mul]
      simp only [binom_succ_succ, Nat.add_comm]
    | succ t' =>
      simp only [binom_zero_succ, Nat.zero_mul, Nat.zero_add]
      have hstep :
          (List.range n).foldl (fun acc u => acc + binom (u + 1) (t' + 1) * binom (n - 1 - u) s) 0 =
            (List.range n).foldl (fun acc u => acc + (binom u t' * binom (n - 1 - u) s +
              binom u (t' + 1) * binom (n - 1 - u) s)) 0 := by
        congr 1
        funext acc u
        rw [binom_succ_succ u t', Nat.add_mul]
      rw [hstep, foldl_add_split]
      have h1 : (List.range n).foldl (fun acc u => acc + binom u t' * binom (n - 1 - u) s) 0 =
          binomConv n t' s := rfl
      have h2 : (List.range n).foldl (fun acc u => acc + binom u (t' + 1) * binom (n - 1 - u) s) 0 =
          binomConv n (t' + 1) s := rfl
      rw [h1, h2, ih t', ih (t' + 1)]
      have heq : t' + 1 + s + 1 = (t' + s + 1) + 1 := by omega
      rw [heq, binom_succ_succ n (t' + s + 1)]

/-- Alternating sum of odd length `2a + 1` equals `+1`. -/
theorem altSum_odd_len (a : Nat) :
    (List.range (2 * a + 1)).foldl
      (fun (acc : Int) t => acc + if t % 2 == 0 then 1 else -1) 0 = 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h2 : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
    rw [h2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    have h1 : (2 * a + 1) % 2 = 1 := by omega
    have h2 : (2 * a + 1 + 1) % 2 = 0 := by omega
    simp [h1, h2]

/-- Count of odd integers in `{0, 1, ..., 2a}` equals `a`. -/
theorem count_odd_le_2a (a : Nat) :
    (List.range (2 * a + 1)).foldl (fun acc t => acc + if t % 2 == 1 then 1 else 0) 0 = a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have h2 : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by omega
    rw [h2, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]
    have h1 : (2 * a + 1) % 2 = 1 := by omega
    have h2 : (2 * a + 1 + 1) % 2 = 0 := by omega
    simp [h1, h2]

/-- Exact odd-hook binomial sum identity (Theorem 4):
    `a * C(n, 2a) + ∑_{t odd < 2a} ∑_{u=0}^{n-1} C(u, t) C(n-1-u, 2a-t) = a * C(n+1, 2a+1)`. -/
theorem odd_hook_binom_sum (n a : Nat) :
    a * binom n (2 * a) +
      (List.range (2 * a + 1)).foldl
        (fun acc t => acc + if t % 2 == 1 then binomConv n t (2 * a - t) else 0) 0 =
      a * binom (n + 1) (2 * a + 1) := by
  have hfold :
      (List.range (2 * a + 1)).foldl
        (fun acc t => acc + if t % 2 == 1 then binomConv n t (2 * a - t) else 0) 0 =
      (List.range (2 * a + 1)).foldl
        (fun acc t => acc + if t % 2 == 1 then binom n (2 * a + 1) else 0) 0 := by
    refine foldl_sum_congr (List.range (2 * a + 1)) _ _ 0 ?_
    intro t ht
    simp only [List.mem_range] at ht
    by_cases hodd : t % 2 == 1
    · rw [ite_eq_left hodd, ite_eq_left hodd, binomConv_eq_choose]
      have hts : t + (2 * a - t) + 1 = 2 * a + 1 := by omega
      rw [hts]
    · simp [hodd]
  have hpull : ∀ (l : List Nat) (c : Nat),
      l.foldl (fun acc t => acc + if t % 2 == 1 then c else 0) 0 =
        l.foldl (fun acc t => acc + if t % 2 == 1 then 1 else 0) 0 * c := by
    intro l c
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init xs (fun t => if t % 2 == 1 then c else 0)]
      rw [foldl_add_init xs (fun t => if t % 2 == 1 then 1 else 0)]
      rw [ih]
      by_cases hx : x % 2 == 1 <;> simp [hx, Nat.add_mul]
  rw [hfold, hpull, count_odd_le_2a]
  rw [binom_succ_succ n (2 * a), Nat.mul_add]

/-- Exact even-hook binomial sum identity (Theorem 4):
    `∑_{t=0}^{2a} (-1)^t ∑_{u=0}^{n-1} C(u, t) C(n-1-u, 2a-t) = C(n, 2a+1)`. -/
theorem even_hook_binom_sum (n a : Nat) :
    (List.range (2 * a + 1)).foldl
      (fun (acc : Int) t =>
        acc + (if t % 2 == 0 then 1 else -1) * (binomConv n t (2 * a - t) : Int)) 0 =
      (binom n (2 * a + 1) : Int) := by
  have hfold :
      (List.range (2 * a + 1)).foldl
        (fun (acc : Int) t =>
          acc + (if t % 2 == 0 then 1 else -1) * (binomConv n t (2 * a - t) : Int)) 0 =
      (List.range (2 * a + 1)).foldl
        (fun (acc : Int) t =>
          acc + (if t % 2 == 0 then 1 else -1) * (binom n (2 * a + 1) : Int)) 0 := by
    refine foldl_sum_congr (List.range (2 * a + 1)) _ _ 0 ?_
    intro t ht
    simp only [List.mem_range] at ht
    rw [binomConv_eq_choose]
    have hts : t + (2 * a - t) + 1 = 2 * a + 1 := by omega
    rw [hts]
  have hpull : ∀ (l : List Nat) (c : Int),
      l.foldl (fun (acc : Int) t => acc + (if t % 2 == 0 then 1 else -1) * c) 0 =
        l.foldl (fun (acc : Int) t => acc + if t % 2 == 0 then 1 else -1) 0 * c := by
    intro l c
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_init_int xs (fun t => (if t % 2 == 0 then 1 else -1) * c)]
      rw [foldl_add_init_int xs (fun t => if t % 2 == 0 then 1 else -1)]
      rw [ih, Int.add_mul]
  rw [hfold, hpull, altSum_odd_len, Int.one_mul]

/-- Exact parity count in Theorem 4's odd-hook swap proof:
    among `r ∈ {0, ..., 2a - 1}`, the number of `r` with `r + (if k ≤ r then 1 else 0)` odd
    equals `a` when `k` is even, and `a - 1` when `k` is odd (for all `k ≤ 2a`). -/
theorem parity_shift_odd_count (a k : Nat) (hk : k ≤ 2 * a) :
    (List.range (2 * a)).foldl
      (fun acc r => acc + if (r + if k ≤ r then 1 else 0) % 2 == 1 then 1 else 0) 0 =
      if k % 2 == 0 then a else a - 1 := by
  induction a generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ a ih =>
    have hlen : 2 * (a + 1) = 2 * a + 2 := by omega
    rw [hlen, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hle : k ≤ 2 * a
    · rw [ih k hle]
      have hc1 : k ≤ 2 * a := hle
      have hc2 : k ≤ 2 * a + 1 := by omega
      simp only [hc1, hc2, ite_true]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * a + 1 + 1) % 2 = 0 := by omega
      simp only [h1, h2]
      by_cases hev : k % 2 == 0
      · simp [hev]
      · have hpos : a ≥ 1 := by
          cases a with
          | zero =>
            have hk0 : k = 0 := by omega
            subst hk0
            exact absurd rfl hev
          | succ a' => omega
        simp [hev]
        omega
    · have hcnt : ∀ m,
          (List.range (2 * m)).foldl (fun acc r => acc + if r % 2 == 1 then 1 else 0) 0 = m := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm =>
          have : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [this, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [ihm]
          have hp0 : (2 * m) % 2 = 0 := by omega
          have hp1 : (2 * m + 1) % 2 = 1 := by omega
          simp [hp0, hp1]
      by_cases hk1 : k = 2 * a + 1
      · subst hk1
        have hstep :
            (List.range (2 * a)).foldl
              (fun acc r => acc + if (r + if 2 * a + 1 ≤ r then 1 else 0) % 2 == 1 then 1 else 0) 0 =
            (List.range (2 * a)).foldl
              (fun acc r => acc + if r % 2 == 1 then 1 else 0) 0 := by
          refine foldl_sum_congr (List.range (2 * a)) _ _ 0 ?_
          intro r hr
          simp only [List.mem_range] at hr
          have : ¬ (2 * a + 1 ≤ r) := by omega
          simp [this]
        rw [hstep, hcnt a]
        have hn1 : ¬ (2 * a + 1 ≤ 2 * a) := by omega
        simp [hn1]
        omega
      · have hk2 : k = 2 * a + 2 := by omega
        subst hk2
        have hstep :
            (List.range (2 * a)).foldl
              (fun acc r => acc + if (r + if 2 * a + 2 ≤ r then 1 else 0) % 2 == 1 then 1 else 0) 0 =
            (List.range (2 * a)).foldl
              (fun acc r => acc + if r % 2 == 1 then 1 else 0) 0 := by
          refine foldl_sum_congr (List.range (2 * a)) _ _ 0 ?_
          intro r hr
          simp only [List.mem_range] at hr
          have : ¬ (2 * a + 2 ≤ r) := by omega
          simp [this]
        rw [hstep, hcnt a]
        have hn1 : ¬ (2 * a + 2 ≤ 2 * a) := by omega
        have hn2 : ¬ (2 * a + 2 ≤ 2 * a + 1) := by omega
        simp [hn1, hn2]

/-- Exact factorial function. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact matching count `B_{(2^k, 1^{n-2k})} = n! / (2^k k! (n-2k)!)`. -/
def matchCount (n k : Nat) : Nat :=
  fact n / (2 ^ k * fact k * fact (n - 2 * k))

/-- Exact polynomial identity for `a = 2` two-row partitions `(n-2, 2)`:
    `8 * C(n+2, 6) + 2 * C(n+1, 6) = 10 * C(n+1, 6) + 8 * C(n+1, 5)`. -/
theorem two_row_a2_pascal_eq (n : Nat) :
    8 * binom (n + 2) 6 + 2 * binom (n + 1) 6 =
      10 * binom (n + 1) 6 + 8 * binom (n + 1) 5 := by
  have hp : binom (n + 2) 6 = binom (n + 1) 5 + binom (n + 1) 6 := binom_succ_succ (n + 1) 5
  rw [hp]
  omega

/-- Exact identity `3 * (10 * C(n+1, 6) + 4 * C(n+1, 5)) = (5n - 8) * C(n+1, 5)` for all `n ≥ 4`. -/
theorem two_row_a2_rational_eq (n : Nat) (hn : n ≥ 4) :
    3 * (10 * binom (n + 1) 6 + 4 * binom (n + 1) 5) =
      (5 * n - 8) * binom (n + 1) 5 := by
  have hrel : 6 * binom (n + 1) 6 = (n - 4) * binom (n + 1) 5 := by
    have h := binom_succ_right_eq (n + 1) 5
    have hsub : n + 1 - 5 = n - 4 := by omega
    rw [hsub] at h
    exact h
  have h30 : 30 * binom (n + 1) 6 = 5 * (n - 4) * binom (n + 1) 5 := by
    calc 30 * binom (n + 1) 6
        = 5 * (6 * binom (n + 1) 6) := by rw [← Nat.mul_assoc]
      _ = 5 * ((n - 4) * binom (n + 1) 5) := by rw [hrel]
      _ = 5 * (n - 4) * binom (n + 1) 5 := by rw [← Nat.mul_assoc]
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  change 30 * binom (n + 1) 6 + 12 * binom (n + 1) 5 = (5 * n - 8) * binom (n + 1) 5
  rw [h30, ← Nat.add_mul]
  congr 1
  omega

/-- Exact sum `∑_{d=1}^{n-1} d*(n-d)` for `a = 1` two-row partitions. -/
def sumGapProd : Nat → Nat
  | 0 => 0
  | n + 1 => (List.range n).foldl (fun acc d => acc + (d + 1) * (n - d)) 0

private theorem sum_succ_eq_binom (m : Nat) :
    (List.range (m + 1)).foldl (fun acc d => acc + (d + 1)) 0 = binom (m + 2) 2 := by
  induction m with
  | zero => decide
  | succ k ihk =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihk]
    rw [binom_succ_succ (k + 2) 1, binom_one_right (k + 2), Nat.add_comm]

/-- Exact `a = 1` two-row sum `∑_{d=1}^{n-1} d*(n-d) = C(n+1, 3)`. -/
theorem two_row_a1_sum_eq_choose (n : Nat) :
    sumGapProd n = binom (n + 1) 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have hlhs : sumGapProd (m + 2) =
          (List.range (m + 1)).foldl (fun acc d => acc + (d + 1) * (m + 1 - d)) 0 := rfl
      have hih :
          (List.range m).foldl (fun acc d => acc + (d + 1) * (m - d)) 0 = binom (m + 2) 3 := ih
      have hdiff :
          (List.range (m + 1)).foldl (fun acc d => acc + (d + 1) * (m + 1 - d)) 0 =
            (List.range m).foldl (fun acc d => acc + (d + 1) * (m - d)) 0 +
            (List.range (m + 1)).foldl (fun acc d => acc + (d + 1)) 0 := by
        rw [List.range_succ (n := m), List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hsub : m + 1 - m = 1 := by omega
        rw [hsub, Nat.mul_one]
        have hsplit :
            (List.range m).foldl (fun acc d => acc + (d + 1) * (m + 1 - d)) 0 =
              (List.range m).foldl (fun acc d => acc + ((d + 1) * (m - d) + (d + 1))) 0 := by
          refine foldl_sum_congr (List.range m) _ _ 0 ?_
          intro d hd
          simp only [List.mem_range] at hd
          have : m + 1 - d = (m - d) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        rw [hsplit, foldl_add_split]
        omega
      rw [hlhs, hdiff, hih, sum_succ_eq_binom m]
      rw [binom_succ_succ (m + 2) 2, Nat.add_comm]

/-- Sign of cut matrix `J_T^(u)` Pfaffian: `(-1)^(2a - t) = (-1)^t`. -/
theorem pfaffian_cut_parity (a t : Nat) (ht : t ≤ 2 * a) :
    (2 * a - t) % 2 = t % 2 := by omega

/-- Exact closed-form hook and `a = 2` two-row eigenvalue evaluators. -/
def oddHookGamma (n a : Nat) : Nat :=
  fact a * fact (n - 2 * a) * binom (n + 1) (2 * a + 1)

def evenHookGamma (n a : Nat) : Nat :=
  fact a * fact (n - 2 * a - 1) * binom n (2 * a + 1)

def twoRowA2Gamma (n : Nat) : Nat :=
  2 * fact (n - 4) * (10 * binom (n + 1) 6 + 4 * binom (n + 1) 5)

/-- Exact recursive Pfaffian on an integer skew-symmetric matrix. -/
def pfaffianAux : Nat → List (List Int) → Int
  | 0, _ => 1
  | _, [] => 1
  | fuel + 1, mat =>
    match mat with
    | [] => 1
    | [_] => 0
    | row0 :: rest =>
      let m := row0.length
      if m % 2 == 1 then 0
      else if m == 2 then row0.getD 1 0
      else
        (List.range (m - 1)).foldl (fun acc k =>
          let j := k + 1
          let entry := row0.getD j 0
          if entry == 0 then acc
          else
            let sg : Int := if k % 2 == 0 then 1 else -1
            let subRows := rest.eraseIdx k
            let subMat := subRows.map (fun r => (r.drop 1).eraseIdx k)
            acc + sg * entry * pfaffianAux fuel subMat
        ) 0

def cutMatrixJ (m t : Nat) : List (List Int) :=
  (List.range m).map (fun i =>
    (List.range m).map (fun j =>
      if i == j then 0
      else if i < j then if i < t ∧ t ≤ j then -1 else 1
      else if j < t ∧ t ≤ i then 1 else -1))

/-- Exact square-root coefficient table: `c_m = [x^m] (1 + 2x)^(1/2) * m!`. -/
def sqrtCoeff : Nat → Int
  | 0 => 1
  | m + 1 => sqrtCoeff m * (1 - 2 * (m : Int))

/-- Binary-tree representation of a multilinear polynomial in `Q[t_0, ..., t_{a-1}]/(t_0^2, ..., t_{a-1}^2)`. -/
inductive Poly : Type where
  | leaf : Int → Poly
  | node : Poly → Poly → Poly

def Poly.zero : Nat → Poly
  | 0 => .leaf 0
  | d + 1 => .node (Poly.zero d) (Poly.zero d)

def Poly.one : Nat → Poly
  | 0 => .leaf 1
  | d + 1 => .node (Poly.one d) (Poly.zero d)

def Poly.add : Poly → Poly → Poly
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l1 r1, .node l2 r2 => .node (l1.add l2) (r1.add r2)
  | p, _ => p

/-- Multiply `p` by `∑_{S ⊆ mask} sqrtCoeff (k + |S|) * ∏_{r ∈ S} t_r` modulo `(t_0^2, ..., t_{a-1}^2)`. -/
def Poly.mulSqrt : Nat → Poly → Nat → Nat → Poly
  | 0, .leaf v, _, k => .leaf (v * sqrtCoeff k)
  | d + 1, .node l r, mask, k =>
    let bit := mask % 2
    let rest := mask / 2
    let p0 := Poly.mulSqrt d l rest k
    if bit == 0 then
      .node p0 (Poly.mulSqrt d r rest k)
    else
      .node p0 ((Poly.mulSqrt d r rest k).add (Poly.mulSqrt d l rest (k + 1)))
  | _, p, _, _ => p

def Poly.topCoeff : Poly → Int
  | .leaf v => v
  | .node _ r => r.topCoeff

def edgeMask (pairs : List (Nat × Nat)) (e : Nat) : Nat :=
  let rec go (ps : List (Nat × Nat)) (idx : Nat) (acc : Nat) : Nat :=
    match ps with
    | [] => acc
    | (i, j) :: rest =>
      let acc' := if i ≤ e ∧ e + 1 ≤ j then acc + (1 <<< idx) else acc
      go rest (idx + 1) acc'
  go pairs 0 0

/-- Exact square-root generating function evaluator on a matching in `[0, n)`. -/
def evalSqrtEdge (n : Nat) (pairs : List (Nat × Nat)) : Int :=
  let a := pairs.length
  let finalPoly := (List.range (n - 1)).foldl (fun poly e =>
    let mask := edgeMask pairs e
    if mask == 0 then poly else Poly.mulSqrt a poly mask 0
  ) (Poly.one a)
  finalPoly.topCoeff

-- Exact kernel-verified finite certificates (rfl / decide; no native_decide)

theorem cert_matchCount_6_3 : matchCount 6 3 = 15 := by decide
theorem cert_matchCount_8_4 : matchCount 8 4 = 105 := by decide

theorem cert_odd_hook_3_1 : oddHookGamma 3 1 = 4 := by decide
theorem cert_odd_hook_4_1 : oddHookGamma 4 1 = 20 := by decide
theorem cert_odd_hook_5_1 : oddHookGamma 5 1 = 120 := by decide
theorem cert_odd_hook_5_2 : oddHookGamma 5 2 = 12 := by decide
theorem cert_odd_hook_6_2 : oddHookGamma 6 2 = 84 := by decide
theorem cert_odd_hook_7_3 : oddHookGamma 7 3 = 48 := by decide
theorem cert_odd_hook_8_3 : oddHookGamma 8 3 = 432 := by decide
theorem cert_odd_hook_8_4 : oddHookGamma 8 4 = 24 := by decide

theorem cert_even_hook_3_1 : evenHookGamma 3 1 = 1 := by decide
theorem cert_even_hook_4_1 : evenHookGamma 4 1 = 4 := by decide
theorem cert_even_hook_5_1 : evenHookGamma 5 1 = 20 := by decide
theorem cert_even_hook_5_2 : evenHookGamma 5 2 = 2 := by decide
theorem cert_even_hook_6_2 : evenHookGamma 6 2 = 12 := by decide
theorem cert_even_hook_7_3 : evenHookGamma 7 3 = 6 := by decide
theorem cert_even_hook_8_3 : evenHookGamma 8 3 = 48 := by decide

theorem cert_two_row_a2_4 : twoRowA2Gamma 4 = 8 := by decide
theorem cert_two_row_a2_5 : twoRowA2Gamma 5 = 68 := by decide
theorem cert_two_row_a2_6 : twoRowA2Gamma 6 = 616 := by decide
theorem cert_two_row_a2_7 : twoRowA2Gamma 7 = 6048 := by decide
theorem cert_two_row_a2_8 : twoRowA2Gamma 8 = 64512 := by decide

theorem cert_pfaffian_J2_0 : pfaffianAux 4 (cutMatrixJ 2 0) = 1 := by decide
theorem cert_pfaffian_J2_1 : pfaffianAux 4 (cutMatrixJ 2 1) = -1 := by decide
theorem cert_pfaffian_J4_0 : pfaffianAux 6 (cutMatrixJ 4 0) = 1 := by decide
theorem cert_pfaffian_J4_1 : pfaffianAux 6 (cutMatrixJ 4 1) = -1 := by decide
theorem cert_pfaffian_J4_2 : pfaffianAux 6 (cutMatrixJ 4 2) = 1 := by decide
theorem cert_pfaffian_J4_3 : pfaffianAux 6 (cutMatrixJ 4 3) = -1 := by decide
theorem cert_pfaffian_J6_0 : pfaffianAux 8 (cutMatrixJ 6 0) = 1 := by decide
theorem cert_pfaffian_J6_1 : pfaffianAux 8 (cutMatrixJ 6 1) = -1 := by decide
theorem cert_pfaffian_J6_2 : pfaffianAux 8 (cutMatrixJ 6 2) = 1 := by decide
theorem cert_pfaffian_J6_3 : pfaffianAux 8 (cutMatrixJ 6 3) = -1 := by decide

theorem cert_sqrt_edge_4_cross : evalSqrtEdge 4 [(0, 2), (1, 3)] = 2 := by decide
theorem cert_sqrt_edge_4_nest  : evalSqrtEdge 4 [(0, 3), (1, 2)] = 1 := by decide
theorem cert_sqrt_edge_5_32    : evalSqrtEdge 5 [(0, 3), (1, 4)] = 5 := by decide
theorem cert_sqrt_edge_6_cross : evalSqrtEdge 6 [(0, 3), (1, 4), (2, 5)] = 5 := by decide
theorem cert_sqrt_edge_6_nest  : evalSqrtEdge 6 [(0, 5), (1, 4), (2, 3)] = 1 := by decide
theorem cert_sqrt_edge_7_cross : evalSqrtEdge 7 [(0, 4), (1, 5), (2, 6)] = 16 := by decide
theorem cert_sqrt_edge_8_cross : evalSqrtEdge 8 [(0, 4), (1, 5), (2, 6), (3, 7)] = 16 := by decide
theorem cert_sqrt_edge_8_nest  : evalSqrtEdge 8 [(0, 7), (1, 6), (2, 5), (3, 4)] = 1 := by decide

theorem cert_sqrtCoeff_0 : sqrtCoeff 0 = 1 := by decide
theorem cert_sqrtCoeff_1 : sqrtCoeff 1 = 1 := by decide
theorem cert_sqrtCoeff_2 : sqrtCoeff 2 = -1 := by decide
theorem cert_sqrtCoeff_3 : sqrtCoeff 3 = 3 := by decide
theorem cert_sqrtCoeff_4 : sqrtCoeff 4 = -15 := by decide
theorem cert_sqrtCoeff_5 : sqrtCoeff 5 = 105 := by decide

end SymmetrizedShuffling
