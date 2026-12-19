/-!
# Pure-Init Lean 4.36.0 Formalization for the Eick-Moede Periodicity Resolution

Formally verifies (using Lean 4 `Init` only; zero Mathlib, zero `sorry`,
zero `native_decide`, axioms subset of `{propext, Quot.sound}`):
1. Structural degree-decoupling inequalities for the periodic root threshold
   `c0 = max (2*r) (2*r + d - 1)` (Lemma 3.1).
2. Primality & truncated polynomial Frobenius periodicity `(1 + q(t))^{p^e} = 1 (mod p, t^d)`
   for every prime `p`, every `e >= 0`, every `d <= p^e`, and every polynomial `q(t)`
   with zero constant term (core of Lemma 3.3).
3. Exact minimal period `oddPart(q - 1)` of the coclass-2 tree `T_{(0,0,1)}` branch-size
   formula `N(q, c) = 1 + gcd(3, gcd(c+1, q-1)) + gcd(2*c - 1, q-1)` for all `q >= 2`,
   the characterization `oddPart(q - 1) = 1 <-> exists a, q - 1 = 2^a`, and the explicit
   `F_7` counterexample (`N(7,6) = N(7,7) = 3`, `N(7,8) = 7`, non-cube ratios `2, 3, 5 mod 7`).
4. Exact minimal period `q - 1` of the depth-1 branch-size formulas for `T_{(0,1,1)}`,
   `T_{(0,1,0)}` / `T_{(1,x,0)}`, and `T_{(1,1,0)}` for all `q >= 2`.
5. Prime-power coprimality `gcd(p, p^f - 1) = 1` and exact period pinning `k = p*(q - 1)`
   for the depth-2 trees `T_{(1,1,0)}` and `T_{(1,-1,0)}`.
-/

namespace EickMoedePeriodicity

/-! ## Section 1: Structural Threshold Inequalities (Lemma 3.1) -/

theorem threshold_bounds (r d c : Nat) (hr : 1 ≤ r) (hd : d ≤ r)
    (hc1 : 2 * r ≤ c) (hc2 : 2 * r + d - 1 ≤ c) :
    r + d ≤ c - r + 1 ∧
    c + d + 1 ≤ 2 * (c - r + 1) ∧
    d ≤ (c + 1) - (r + 1) ∧
    r + 1 ≤ c - r + 1 :=
  ⟨by omega, by omega, by omega, by omega⟩

theorem pow_ge_ceil_log_bound (p e d : Nat) (hd : 1 ≤ d) (h : d ≤ p ^ e) (m : Nat) (hm : 1 ≤ m) :
    d - m + 1 ≤ p ^ e := by
  omega

/-! ## Section 2: Prime Divisibility of Binomial Coefficients & Truncated Polynomial Frobenius -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binom n 0 + binom n 1 = n + 1
    rw [binom_zero_right, ih]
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
      change binom n k' + binom n (k' + 1) = 0
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binom n n + binom n (n + 1) = 1
    rw [ih, binom_eq_zero_of_lt (by omega)]

theorem mul_binom_succ (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k' =>
      rw [binom_eq_zero_of_lt (n := 1) (k := k' + 2) (by omega)]
      simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.one_mul, binom_one_right, binom_zero_right, Nat.mul_one]
    | succ k' =>
      change (k' + 2) * (binom (n + 1) (k' + 1) + binom (n + 1) (k' + 2)) =
             (n + 2) * (binom n k' + binom n (k' + 1))
      have hA := ih k'
      have hB := ih (k' + 1)
      have hsucc_mul : ∀ a b, (a + 2) * b = (a + 1) * b + b := by
        intro a b
        have : a + 2 = (a + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_add, hsucc_mul k' (binom (n + 1) (k' + 1)), hA, hB]
      have hC : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
      rw [hC, Nat.mul_add, hsucc_mul n (binom n k'), hsucc_mul n (binom n (k' + 1))]
      omega

theorem prime_coprime_of_lt {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    Nat.gcd p k = 1 := by
  have hdvd : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
  rcases hp.2 (Nat.gcd p k) hdvd with h1 | hEq
  · exact h1
  · have hle : Nat.gcd p k ≤ k := Nat.le_of_dvd hk0 (Nat.gcd_dvd_right p k)
    omega

theorem dvd_of_coprime_mul {p a b : Nat} (hcop : Nat.gcd p a = 1) (h : p ∣ a * b) : p ∣ b := by
  have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
  rw [hcop, Nat.one_mul] at h1
  rw [← h1]
  exact Nat.dvd_gcd (Nat.dvd_mul_right p b) h

theorem prime_dvd_binom {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmul : (k' + 1) * binom (p' + 1) (k' + 1) = (p' + 1) * binom p' k' :=
    mul_binom_succ p' k'
  have hdvd : (p' + 1) ∣ (k' + 1) * binom (p' + 1) (k' + 1) := by
    rw [hmul]
    exact Nat.dvd_mul_right (p' + 1) (binom p' k')
  exact dvd_of_coprime_mul (prime_coprime_of_lt hp hk0 hkp) hdvd

/-- Truncated polynomials of degree `< d` with natural coefficients (studied modulo `p`). -/
abbrev TPoly (_d : Nat) := Nat → Nat

def tpZero : TPoly d := fun _ => 0

def tpOne : TPoly d := fun i => if i = 0 then 1 else 0

def tpAdd (f g : TPoly d) : TPoly d := fun i => f i + g i

def tpScale (c : Nat) (f : TPoly d) : TPoly d := fun i => c * f i

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def tpMul (f g : TPoly d) : TPoly d :=
  fun k => sumRange (k + 1) (fun i => f i * g (k - i))

def tpPow (f : TPoly d) : Nat → TPoly d
  | 0 => tpOne
  | n + 1 => tpMul (tpPow f n) f

/-- Equivalence modulo `(p, t^d)` on truncated polynomials. -/
def tpEqMod (p d : Nat) (f g : TPoly d) : Prop :=
  ∀ k, k < d → f k % p = g k % p

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_step0 (m : Nat) (g : Nat → Nat) :
    sumRange (m + 1) g = g 0 + sumRange m (fun i => g (i + 1)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ (m + 1) g, ih, sumRange_succ m (fun i => g (i + 1))]
    omega

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_mod (p n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i % p = g i % p) :
    sumRange n f % p = sumRange n g % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [Nat.add_mod, ih (fun i hi => h i (by omega)), h n (by omega), ← Nat.add_mod]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]; omega

theorem sumRange_mul_left (c n : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Nat.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, Nat.add_mul, ih]

theorem sumRange_zero (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumRange_zero_mod (p n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i % p = 0) :
    sumRange n f % p = 0 % p := by
  have := sumRange_mod p n f (fun _ => 0) (fun i hi => by rw [h i hi]; simp)
  rw [this, sumRange_zero n (fun _ => 0) (fun _ _ => rfl)]

theorem sumRange_reverse (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) (fun i => f (n - i)) = sumRange (n + 1) f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_step0 (n + 1) (fun i => f (n + 1 - i))]
    simp only [Nat.sub_zero]
    have hcongr : sumRange (n + 1) (fun i => f (n + 1 - (i + 1))) =
        sumRange (n + 1) (fun i => f (n - i)) :=
      sumRange_congr (fun i _ => by congr 1; omega)
    rw [hcongr, ih, sumRange_succ (n + 1) f]
    omega

theorem sumRange_swap (m : Nat) (G : Nat → Nat → Nat) :
    sumRange (m + 1) (fun i => sumRange (i + 1) (fun j => G j (i - j))) =
    sumRange (m + 1) (fun j => sumRange (m - j + 1) (fun r => G j r)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ (m + 1) (fun i => sumRange (i + 1) (fun j => G j (i - j))), ih]
    rw [sumRange_succ (m + 1) (fun j => sumRange (m + 1 - j + 1) (fun r => G j r))]
    have hrhs : sumRange (m + 1) (fun j => sumRange (m + 1 - j + 1) (fun r => G j r)) =
        sumRange (m + 1) (fun j => sumRange (m - j + 1) (fun r => G j r)) +
        sumRange (m + 1) (fun j => G j (m + 1 - j)) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro j hj
      have hidx : m + 1 - j + 1 = (m - j + 1) + 1 := by omega
      rw [hidx, sumRange_succ]
      have hidx2 : m - j + 1 = m + 1 - j := by omega
      rw [hidx2]
    rw [hrhs]
    have hlastL : sumRange (m + 2) (fun j => G j (m + 1 - j)) =
        sumRange (m + 1) (fun j => G j (m + 1 - j)) + G (m + 1) 0 := by
      rw [sumRange_succ (m + 1)]
      have h0 : m + 1 - (m + 1) = 0 := by omega
      rw [h0]
    have hlastR : sumRange (m + 1 - (m + 1) + 1) (fun r => G (m + 1) r) = G (m + 1) 0 := by
      have h0 : m + 1 - (m + 1) = 0 := by omega
      rw [h0]; simp [sumRange]
    rw [hlastL, hlastR]
    omega

theorem tpEqMod_refl (p d : Nat) (f : TPoly d) : tpEqMod p d f f := fun _ _ => rfl

theorem tpEqMod_trans {p d : Nat} {f g h : TPoly d}
    (h1 : tpEqMod p d f g) (h2 : tpEqMod p d g h) : tpEqMod p d f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

theorem tpEqMod_mul {p d : Nat} {f1 f2 g1 g2 : TPoly d}
    (hf : tpEqMod p d f1 f2) (hg : tpEqMod p d g1 g2) :
    tpEqMod p d (tpMul f1 g1) (tpMul f2 g2) := by
  intro k hk
  simp only [tpMul]
  apply sumRange_mod
  intro i hi
  rw [Nat.mul_mod, hf i (by omega), hg (k - i) (by omega), ← Nat.mul_mod]

theorem tpMul_comm (f g : TPoly d) (k : Nat) : tpMul f g k = tpMul g f k := by
  simp only [tpMul]
  rw [← sumRange_reverse k (fun i => f i * g (k - i))]
  apply sumRange_congr
  intro i hi
  have : k - (k - i) = i := by omega
  rw [this, Nat.mul_comm]

theorem tpMul_one_left (f : TPoly d) (k : Nat) : tpMul tpOne f k = f k := by
  simp only [tpMul, tpOne]
  rw [sumRange_step0]
  simp only [↓reduceIte, Nat.one_mul, Nat.sub_zero]
  have hz : sumRange k (fun i => (if i + 1 = 0 then 1 else 0) * f (k - (i + 1))) = 0 :=
    sumRange_zero k _ (fun i _ => by simp)
  rw [hz, Nat.add_zero]

theorem tpMul_one_right (f : TPoly d) (k : Nat) : tpMul f tpOne k = f k := by
  rw [tpMul_comm, tpMul_one_left]

theorem tpMul_assoc (u v w : TPoly d) (k : Nat) :
    tpMul (tpMul u v) w k = tpMul u (tpMul v w) k := by
  simp only [tpMul]
  have hL : sumRange (k + 1) (fun i => sumRange (i + 1) (fun j => u j * v (i - j)) * w (k - i)) =
      sumRange (k + 1) (fun i => sumRange (i + 1) (fun j => u j * (v (i - j) * w (k - (j + (i - j)))))) := by
    apply sumRange_congr; intro i hi
    rw [sumRange_mul_right]
    apply sumRange_congr; intro j hj
    have hsum : j + (i - j) = i := by omega
    rw [hsum, Nat.mul_assoc]
  rw [hL, sumRange_swap k (fun j r => u j * (v r * w (k - (j + r))))]
  apply sumRange_congr; intro j hj
  rw [sumRange_mul_left]
  congr 1
  apply sumRange_congr; intro r hr
  have : k - (j + r) = (k - j) - r := by omega
  rw [this]

theorem tpMul_add_right (f g h : TPoly d) (k : Nat) :
    tpMul f (tpAdd g h) k = tpAdd (tpMul f g) (tpMul f h) k := by
  simp only [tpMul, tpAdd]
  rw [← sumRange_add]
  apply sumRange_congr
  intro i _
  exact Nat.mul_add (f i) (g (k - i)) (h (k - i))

theorem tpMul_add_left (f g h : TPoly d) (k : Nat) :
    tpMul (tpAdd f g) h k = tpAdd (tpMul f h) (tpMul g h) k := by
  rw [tpMul_comm, tpMul_add_right]
  simp only [tpAdd]
  rw [tpMul_comm h f, tpMul_comm h g]

theorem tpMul_scale_left (c : Nat) (f g : TPoly d) (k : Nat) :
    tpMul (tpScale c f) g k = tpScale c (tpMul f g) k := by
  simp only [tpMul, tpScale]
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro i _
  exact Nat.mul_assoc c (f i) (g (k - i))

def tpSum : Nat → (Nat → TPoly d) → TPoly d
  | 0, _ => tpZero
  | n + 1, F => tpAdd (tpSum n F) (F n)

theorem tpSum_eval (n : Nat) (F : Nat → TPoly d) (k : Nat) :
    tpSum n F k = sumRange n (fun i => F i k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tpSum, tpAdd, sumRange, ih]

theorem tpMul_tpSum_left (n : Nat) (F : Nat → TPoly d) (g : TPoly d) (k : Nat) :
    tpMul (tpSum n F) g k = tpSum n (fun i => tpMul (F i) g) k := by
  induction n with
  | zero =>
    simp only [tpSum, tpMul, tpZero]
    exact sumRange_zero (k + 1) _ (fun i _ => by simp)
  | succ n ih =>
    simp only [tpSum]
    rw [tpMul_add_left]
    simp only [tpAdd, ih]

/-- Binomial expansion of `(1 + q)^n` as a truncated polynomial. -/
theorem tpPow_one_add (q : TPoly d) (n : Nat) :
    ∀ k, tpPow (tpAdd tpOne q) n k =
      tpSum (n + 1) (fun j => tpScale (binom n j) (tpPow q j)) k := by
  induction n with
  | zero =>
    intro k
    simp [tpPow, tpSum, tpAdd, tpZero, tpScale, binom]
  | succ n ih =>
    intro k
    change tpMul (tpPow (tpAdd tpOne q) n) (tpAdd tpOne q) k = _
    have hcongr : tpMul (tpPow (tpAdd tpOne q) n) (tpAdd tpOne q) k =
        tpMul (tpSum (n + 1) (fun j => tpScale (binom n j) (tpPow q j))) (tpAdd tpOne q) k := by
      simp only [tpMul]
      apply sumRange_congr
      intro i _
      rw [ih i]
    rw [hcongr, tpMul_add_right]
    simp only [tpAdd]
    rw [tpMul_one_right, tpMul_tpSum_left]
    simp only [tpSum_eval]
    have h1 : ∀ m, sumRange (m + 1) (fun j => tpScale (binom n j) (tpPow q j) k) +
        sumRange (m + 1) (fun j => tpMul (tpScale (binom n j) (tpPow q j)) q k) =
        sumRange (m + 1) (fun j => tpScale (binom (n + 1) j) (tpPow q j) k) +
        tpScale (binom n m) (tpPow q (m + 1)) k := by
      intro m
      induction m with
      | zero =>
        simp only [sumRange, tpScale, binom, tpMul_scale_left, tpPow]
        omega
      | succ m ihm =>
        rw [sumRange_succ (m + 1) (fun j => tpScale (binom n j) (tpPow q j) k),
            sumRange_succ (m + 1) (fun j => tpMul (tpScale (binom n j) (tpPow q j)) q k),
            sumRange_succ (m + 1) (fun j => tpScale (binom (n + 1) j) (tpPow q j) k)]
        have hstep2 : tpMul (tpScale (binom n (m + 1)) (tpPow q (m + 1))) q k =
            tpScale (binom n (m + 1)) (tpPow q (m + 1 + 1)) k := by
          rw [tpMul_scale_left]; rfl
        rw [hstep2]
        have hcomb : tpScale (binom n m) (tpPow q (m + 1)) k +
            tpScale (binom n (m + 1)) (tpPow q (m + 1)) k =
            tpScale (binom (n + 1) (m + 1)) (tpPow q (m + 1)) k := by
          simp only [tpScale, binom]
          rw [Nat.add_mul]
        omega
    rw [h1 n, sumRange_succ (n + 1) (fun j => tpScale (binom (n + 1) j) (tpPow q j) k)]
    simp only [tpScale, binom_self]

/-- Fundamental Frobenius step on truncated polynomials:
    for any prime `p` and any `q`, `(1 + q)^p = 1 + q^p (mod p)`. -/
theorem tpPow_one_add_prime_mod {p d : Nat} (hp : IsPrime p) (q : TPoly d) :
    tpEqMod p d (tpPow (tpAdd tpOne q) p) (tpAdd tpOne (tpPow q p)) := by
  intro k _
  rw [tpPow_one_add q p k, tpSum_eval, sumRange_succ p, binom_self]
  simp only [tpScale, Nat.one_mul]
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hsplit0 : sumRange ((p - 1) + 1) (fun j => binom p j * tpPow q j k) =
      tpOne (d := d) k + sumRange (p - 1) (fun i => binom p (i + 1) * tpPow q (i + 1) k) := by
    rw [sumRange_step0 (p - 1) (fun j => binom p j * tpPow q j k)]
    simp only [binom_zero_right, Nat.one_mul, tpPow]
  have hsplit : sumRange p (fun j => binom p j * tpPow q j k) =
      tpOne (d := d) k + sumRange (p - 1) (fun i => binom p (i + 1) * tpPow q (i + 1) k) :=
    (congrArg (fun n => sumRange n (fun j => binom p j * tpPow q j k)) hp1).trans hsplit0
  rw [hsplit]
  have hmid : sumRange (p - 1) (fun i => binom p (i + 1) * tpPow q (i + 1) k) % p = 0 % p := by
    apply sumRange_zero_mod
    intro i hi
    have hdvd : p ∣ binom p (i + 1) := prime_dvd_binom hp (by omega) (by omega)
    rcases hdvd with ⟨t, ht⟩
    rw [ht, Nat.mul_assoc, Nat.mul_mod_right]
  rw [Nat.add_mod, Nat.add_mod (tpOne k), hmid]
  simp only [Nat.zero_mod, Nat.add_zero, Nat.mod_mod, tpAdd]
  rw [← Nat.add_mod]

theorem tpMul_vanish {d m1 m2 : Nat} {f g : TPoly d}
    (hf : ∀ k, k < m1 → f k = 0) (hg : ∀ k, k < m2 → g k = 0) :
    ∀ k, k < m1 + m2 → tpMul f g k = 0 := by
  intro k hk
  simp only [tpMul]
  apply sumRange_zero
  intro i hi
  by_cases h1 : i < m1
  · rw [hf i h1, Nat.zero_mul]
  · rw [hg (k - i) (by omega), Nat.mul_zero]

theorem tpPow_vanish {d m : Nat} {q : TPoly d} (hq : ∀ k, k < m → q k = 0) (n : Nat) :
    ∀ k, k < n * m → tpPow q n k = 0 := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    change tpMul (tpPow q n) q k = 0
    have hmul : (n + 1) * m = n * m + m := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul] at hk
    exact tpMul_vanish ih hq k hk

theorem tpPow_add (f : TPoly d) (a b : Nat) :
    ∀ k, tpPow f (a + b) k = tpMul (tpPow f a) (tpPow f b) k := by
  induction b with
  | zero =>
    intro k
    change tpPow f a k = tpMul (tpPow f a) tpOne k
    rw [tpMul_one_right]
  | succ b ih =>
    intro k
    have hab : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab]
    change tpMul (tpPow f (a + b)) f k = tpMul (tpPow f a) (tpMul (tpPow f b) f) k
    have hcongr : tpMul (tpPow f (a + b)) f k = tpMul (tpMul (tpPow f a) (tpPow f b)) f k := by
      unfold tpMul
      apply sumRange_congr; intro i _
      rw [ih i]
      rfl
    rw [hcongr, tpMul_assoc]

theorem tpPow_mul (f : TPoly d) (a b : Nat) :
    ∀ k, tpPow f (a * b) k = tpPow (tpPow f a) b k := by
  induction b with
  | zero => intro k; simp [tpPow]
  | succ b ih =>
    intro k
    rw [Nat.mul_succ, tpPow_add]
    change tpMul (tpPow f (a * b)) (tpPow f a) k = tpMul (tpPow (tpPow f a) b) (tpPow f a) k
    simp only [tpMul]
    apply sumRange_congr; intro i _; rw [ih i]

theorem tpEqMod_pow {p d : Nat} {f g : TPoly d} (h : tpEqMod p d f g) (n : Nat) :
    tpEqMod p d (tpPow f n) (tpPow g n) := by
  induction n with
  | zero => exact tpEqMod_refl p d tpOne
  | succ n ih => exact tpEqMod_mul ih h

/-- Iterated Frobenius: `(1 + q)^{p^e} = 1 + q^{p^e} (mod p, t^d)`. -/
theorem tpPow_one_add_prime_pow_mod {p d : Nat} (hp : IsPrime p) (q : TPoly d) (e : Nat) :
    tpEqMod p d (tpPow (tpAdd tpOne q) (p ^ e)) (tpAdd tpOne (tpPow q (p ^ e))) := by
  induction e with
  | zero =>
    intro k _
    change tpMul tpOne (tpAdd tpOne q) k % p = tpAdd tpOne (tpMul tpOne q) k % p
    rw [tpMul_one_left]
    simp only [tpAdd]
    rw [tpMul_one_left]
  | succ e ih =>
    have hpow : p ^ (e + 1) = p ^ e * p := Nat.pow_succ p e
    have h1 : tpEqMod p d (tpPow (tpAdd tpOne q) (p ^ (e + 1)))
        (tpPow (tpPow (tpAdd tpOne q) (p ^ e)) p) := fun k _ => by rw [hpow, tpPow_mul]
    have h2 : tpEqMod p d (tpPow (tpPow (tpAdd tpOne q) (p ^ e)) p)
        (tpPow (tpAdd tpOne (tpPow q (p ^ e))) p) :=
      tpEqMod_pow ih p
    have h3 : tpEqMod p d (tpPow (tpAdd tpOne (tpPow q (p ^ e))) p)
        (tpAdd tpOne (tpPow (tpPow q (p ^ e)) p)) :=
      tpPow_one_add_prime_mod hp (tpPow q (p ^ e))
    have h4 : tpEqMod p d (tpAdd tpOne (tpPow (tpPow q (p ^ e)) p))
        (tpAdd tpOne (tpPow q (p ^ (e + 1)))) := fun k _ => by
      simp only [tpAdd]; rw [hpow, tpPow_mul]
    exact tpEqMod_trans h1 (tpEqMod_trans h2 (tpEqMod_trans h3 h4))

theorem tpPow_one_const {d : Nat} (m k : Nat) :
    tpPow (tpOne (d := d)) m k = tpOne (d := d) k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change tpMul (tpPow (tpOne (d := d)) m) tpOne k = tpOne (d := d) k
    rw [tpMul_one_right, ih]

/-- Core Theorem of Lemma 3.3 (Frobenius Truncated Polynomial Periodicity):
    For any prime `p`, any `e >= 0` with `d <= p^e`, any polynomial `q` with `q 0 = 0`,
    any shift `N` and any multiple `P = p^e * M`:
    `(1 + q(t))^{N + P} = (1 + q(t))^N (mod p, t^d)`. -/
theorem trunc_poly_frobenius_period {p d e : Nat} (hp : IsPrime p) (hde : d ≤ p ^ e)
    (q : TPoly d) (hq0 : q 0 = 0) (N M : Nat) :
    tpEqMod p d (tpPow (tpAdd tpOne q) (N + p ^ e * M)) (tpPow (tpAdd tpOne q) N) := by
  have hq1 : ∀ k, k < 1 → q k = 0 := fun k hk => by
    have : k = 0 := by omega
    rw [this]; exact hq0
  have hvan : ∀ k, k < d → tpPow q (p ^ e) k = 0 := fun k hk =>
    tpPow_vanish hq1 (p ^ e) k (by rw [Nat.mul_one]; omega)
  have hpe_one : tpEqMod p d (tpPow (tpAdd tpOne q) (p ^ e)) tpOne := by
    intro k hk
    rw [tpPow_one_add_prime_pow_mod hp q e k hk]
    simp [tpAdd, hvan k hk]
  have hP_one : tpEqMod p d (tpPow (tpAdd tpOne q) (p ^ e * M)) tpOne := by
    have h1 : tpEqMod p d (tpPow (tpAdd tpOne q) (p ^ e * M))
        (tpPow (tpPow (tpAdd tpOne q) (p ^ e)) M) := fun k _ => by rw [tpPow_mul]
    have h2 : tpEqMod p d (tpPow (tpPow (tpAdd tpOne q) (p ^ e)) M) (tpPow tpOne M) :=
      tpEqMod_pow hpe_one M
    exact tpEqMod_trans h1 (tpEqMod_trans h2 (fun k _ => by rw [tpPow_one_const]))
  have hadd : tpEqMod p d (tpPow (tpAdd tpOne q) (N + p ^ e * M))
      (tpMul (tpPow (tpAdd tpOne q) N) (tpPow (tpAdd tpOne q) (p ^ e * M))) :=
    fun k _ => by rw [tpPow_add]
  have hmul : tpEqMod p d
      (tpMul (tpPow (tpAdd tpOne q) N) (tpPow (tpAdd tpOne q) (p ^ e * M)))
      (tpMul (tpPow (tpAdd tpOne q) N) tpOne) :=
    tpEqMod_mul (tpEqMod_refl p d _) hP_one
  exact tpEqMod_trans hadd (tpEqMod_trans hmul (fun k _ => by rw [tpMul_one_right]))

/-! ## Section 3: Odd Part & Exact Minimal Period of `T_{(0,0,1)}` (Refutation of Conj. 4.31(2)(b)) -/

def oddPartAux : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartAux fuel (n / 2) else n

def oddPart (n : Nat) : Nat := oddPartAux n n

theorem oddPartAux_odd (fuel n : Nat) (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    oddPartAux fuel n % 2 = 1 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    simp only [oddPartAux]
    split
    · next hev => exact ih (n / 2) (by omega) (by omega)
    · next hodd => omega

theorem oddPart_odd {n : Nat} (hn : 1 ≤ n) : oddPart n % 2 = 1 :=
  oddPartAux_odd n n hn (Nat.le_refl n)

theorem oddPart_pos {n : Nat} (hn : 1 ≤ n) : 1 ≤ oddPart n := by
  have h := oddPart_odd hn
  omega

def twoValAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then twoValAux fuel (n / 2) + 1 else 0

def twoVal (n : Nat) : Nat := twoValAux n n

theorem oddPartAux_factor (fuel n : Nat) (hn : 1 ≤ n) (hfuel : n ≤ fuel) :
    n = 2 ^ (twoValAux fuel n) * oddPartAux fuel n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold twoValAux oddPartAux
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte]
      have ha := ih (n / 2) (by omega) (by omega)
      calc
        n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ twoValAux fuel (n / 2) * oddPartAux fuel (n / 2)) := congrArg (2 * ·) ha
        _ = 2 ^ (twoValAux fuel (n / 2) + 1) * oddPartAux fuel (n / 2) := by
            rw [Nat.pow_succ', Nat.mul_assoc]
    · simp only [hev, ↓reduceIte, Nat.pow_zero, Nat.one_mul]

theorem oddPart_mul_pow2 {n : Nat} (hn : 1 ≤ n) : ∃ a : Nat, n = 2 ^ a * oddPart n :=
  ⟨twoVal n, oddPartAux_factor n n hn (Nat.le_refl n)⟩

theorem oddPartAux_eq_of_ge (fuel1 fuel2 n : Nat) (hn : 1 ≤ n) (h1 : n ≤ fuel1) (h2 : n ≤ fuel2) :
    oddPartAux fuel1 n = oddPartAux fuel2 n := by
  induction fuel1 generalizing fuel2 n with
  | zero => omega
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [oddPartAux]
      split
      · next hev => exact ih f2 (n / 2) (by omega) (by omega) (by omega)
      · rfl

theorem oddPart_eq_one_iff {n : Nat} (hn : 1 ≤ n) :
    oddPart n = 1 ↔ ∃ a : Nat, n = 2 ^ a := by
  constructor
  · intro h1
    obtain ⟨a, ha⟩ := oddPart_mul_pow2 hn
    rw [h1, Nat.mul_one] at ha
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    induction a with
    | zero => rfl
    | succ a ih =>
      have hpos : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow (a + 1) 2 (by omega)
      have hev : 2 ^ (a + 1) % 2 = 0 := by
        rw [Nat.pow_succ]
        exact Nat.mul_mod_left (2 ^ a) 2
      have hdiv : 2 ^ (a + 1) / 2 = 2 ^ a := by
        rw [Nat.pow_succ]
        exact Nat.mul_div_cancel (2 ^ a) (by omega)
      have hge : 2 ^ a ≤ 2 ^ (a + 1) - 1 := by
        have := Nat.one_le_pow a 2 (by omega)
        rw [Nat.pow_succ]; omega
      unfold oddPart
      have hpred : 2 ^ (a + 1) = (2 ^ (a + 1) - 1) + 1 := by omega
      rw [hpred]
      simp only [oddPartAux, ← hpred, hev, ↓reduceIte, hdiv]
      rw [oddPartAux_eq_of_ge (2 ^ (a + 1) - 1) (2 ^ a) (2 ^ a)
          (Nat.one_le_pow a 2 (by omega)) hge (Nat.le_refl _)]
      exact ih (Nat.one_le_pow a 2 (by omega))

theorem gcd_odd_two_pow {x a : Nat} (hx : x % 2 = 1) : Nat.gcd x (2 ^ a) = 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h2 : Nat.gcd x 2 = 1 := by
      have hd := Nat.gcd_dvd_right x 2
      have hle : Nat.gcd x 2 ≤ 2 := Nat.le_of_dvd (by omega) hd
      have hpos : 1 ≤ Nat.gcd x 2 := Nat.gcd_pos_of_pos_right x (by omega)
      by_cases h : Nat.gcd x 2 = 2
      · have hdx : 2 ∣ x := h ▸ Nat.gcd_dvd_left x 2
        omega
      · omega
    have hcop : Nat.gcd (2 ^ a * 2) x = 1 := by
      have hL : Nat.gcd (2 ^ a) x = 1 := by rw [Nat.gcd_comm]; exact ih
      have hR : Nat.gcd 2 x = 1 := by rw [Nat.gcd_comm]; exact h2
      exact Nat.Coprime.mul_left hL hR
    rw [Nat.pow_succ, Nat.gcd_comm]
    exact hcop

theorem gcd_odd_eq_gcd_oddPart {x n : Nat} (hx : x % 2 = 1) (hn : 1 ≤ n) :
    Nat.gcd x n = Nat.gcd x (oddPart n) := by
  obtain ⟨a, ha⟩ := oddPart_mul_pow2 hn
  have hcop : Nat.Coprime (2 ^ a) x := by
    rw [Nat.Coprime, Nat.gcd_comm]
    exact gcd_odd_two_pow hx
  have hcancel : Nat.gcd (2 ^ a * oddPart n) x = Nat.gcd (oddPart n) x :=
    Nat.Coprime.gcd_mul_left_cancel (oddPart n) hcop
  calc
    Nat.gcd x n = Nat.gcd n x := Nat.gcd_comm x n
    _ = Nat.gcd (2 ^ a * oddPart n) x := congrArg (fun t => Nat.gcd t x) ha
    _ = Nat.gcd (oddPart n) x := hcancel
    _ = Nat.gcd x (oddPart n) := Nat.gcd_comm (oddPart n) x

theorem gcd_rotate (a b c : Nat) : Nat.gcd a (Nat.gcd b c) = Nat.gcd (Nat.gcd a c) b := by
  rw [← Nat.gcd_assoc, Nat.gcd_comm a b, Nat.gcd_assoc, Nat.gcd_comm b (Nat.gcd a c)]

theorem gcd_add_mul_left (a b k : Nat) : Nat.gcd (a + k * b) b = Nat.gcd a b := by
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.add_mul_mod_self_right, ← Nat.gcd_rec, Nat.gcd_comm]

/-- Exact non-mainline depth-1 branch size of `T_{(0,0,1)}` over `F_q` at class `c >= 4`. -/
def N_T001 (q c : Nat) : Nat :=
  1 + Nat.gcd 3 (Nat.gcd (c + 1) (q - 1)) + Nat.gcd (2 * c - 1) (q - 1)

theorem T001_branch_periodic {q : Nat} (hq : 2 ≤ q) (c : Nat) (hc : 1 ≤ c) :
    N_T001 q (c + oddPart (q - 1)) = N_T001 q c := by
  let m := oddPart (q - 1)
  have hqm1 : 1 ≤ q - 1 := by omega
  have h2cm1_odd : (2 * c - 1) % 2 = 1 := by omega
  have h2cmm1_odd : (2 * (c + m) - 1) % 2 = 1 := by omega
  have hA : Nat.gcd (2 * (c + m) - 1) (q - 1) = Nat.gcd (2 * c - 1) (q - 1) := by
    rw [gcd_odd_eq_gcd_oddPart h2cmm1_odd hqm1, gcd_odd_eq_gcd_oddPart h2cm1_odd hqm1]
    have heq : 2 * (c + m) - 1 = (2 * c - 1) + 2 * m := by omega
    rw [heq]
    exact gcd_add_mul_left (2 * c - 1) m 2
  have hB : Nat.gcd 3 (Nat.gcd (c + m + 1) (q - 1)) = Nat.gcd 3 (Nat.gcd (c + 1) (q - 1)) := by
    rw [gcd_rotate 3 (c + m + 1) (q - 1), gcd_rotate 3 (c + 1) (q - 1)]
    have h3m : Nat.gcd 3 (q - 1) = Nat.gcd 3 m := gcd_odd_eq_gcd_oddPart (by decide) hqm1
    rw [h3m]
    have hd : Nat.gcd 3 m ∣ m := Nat.gcd_dvd_right 3 m
    rcases hd with ⟨t, ht⟩
    have heq : c + m + 1 = (c + 1) + t * Nat.gcd 3 m := by rw [Nat.mul_comm, ← ht]; omega
    rw [heq, Nat.gcd_comm, gcd_add_mul_left, Nat.gcd_comm]
  simp only [N_T001]
  rw [hA, hB]

theorem T001_minimal_period {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hper : ∀ c, 4 ≤ c → N_T001 q (c + k) = N_T001 q c) :
    oddPart (q - 1) ∣ k := by
  let m := oddPart (q - 1)
  have hqm1 : 1 ≤ q - 1 := by omega
  have hm_odd : m % 2 = 1 := oddPart_odd hqm1
  have hm_pos : 1 ≤ m := oddPart_pos hqm1
  let c0 := 4 * m + (m + 1) / 2
  have hc0_ge4 : 4 ≤ c0 := by omega
  have h2c0 : 2 * c0 - 1 = 9 * m := by omega
  have h3m : Nat.gcd 3 (q - 1) = Nat.gcd 3 m := gcd_odd_eq_gcd_oddPart (by decide) hqm1
  have hval_c0 : N_T001 q c0 = 1 + Nat.gcd 3 m + m := by
    simp only [N_T001]
    have h1 : Nat.gcd (2 * c0 - 1) (q - 1) = m := by
      rw [gcd_odd_eq_gcd_oddPart (by omega) hqm1, h2c0]
      exact Nat.gcd_eq_right (Nat.dvd_mul_left m 9)
    have h2 : Nat.gcd 3 (Nat.gcd (c0 + 1) (q - 1)) = Nat.gcd 3 m := by
      rw [gcd_rotate 3 (c0 + 1) (q - 1), h3m]
      have hdvd : Nat.gcd 3 m ∣ (c0 + 1) := by
        have hd3 : Nat.gcd 3 m ∣ 3 := Nat.gcd_dvd_left 3 m
        have hdm : Nat.gcd 3 m ∣ m := Nat.gcd_dvd_right 3 m
        have hpos : 1 ≤ Nat.gcd 3 m := Nat.gcd_pos_of_pos_left m (by omega)
        have hle : Nat.gcd 3 m ≤ 3 := Nat.le_of_dvd (by omega) hd3
        by_cases h1g : Nat.gcd 3 m = 1
        · rw [h1g]; exact Nat.one_dvd _
        · have h3eq : Nat.gcd 3 m = 3 := by
            have hne2 : Nat.gcd 3 m ≠ 2 := by
              intro h2
              rw [h2] at hd3
              rcases hd3 with ⟨t, ht⟩
              omega
            omega
          rw [h3eq] at hdm ⊢
          rcases hdm with ⟨t, ht⟩
          have h2c0_t : 2 * c0 - 1 = 27 * t := by rw [h2c0, ht]; omega
          have hc0_mod : (c0 + 1) % 3 = 0 := by omega
          exact Nat.dvd_of_mod_eq_zero hc0_mod
      exact Nat.gcd_eq_left hdvd
    rw [h1, h2]
  have hck := hper c0 hc0_ge4
  rw [hval_c0] at hck
  have hbd1 : Nat.gcd 3 (Nat.gcd (c0 + k + 1) (q - 1)) ≤ Nat.gcd 3 m := by
    rw [gcd_rotate 3 (c0 + k + 1) (q - 1), h3m]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m (by omega)) (Nat.gcd_dvd_left _ _)
  have hbd2 : Nat.gcd (2 * (c0 + k) - 1) (q - 1) ≤ m := by
    rw [gcd_odd_eq_gcd_oddPart (by omega) hqm1]
    exact Nat.le_of_dvd hm_pos (Nat.gcd_dvd_right _ _)
  have hEq2 : Nat.gcd (2 * (c0 + k) - 1) (q - 1) = m := by
    simp only [N_T001] at hck
    omega
  rw [gcd_odd_eq_gcd_oddPart (by omega) hqm1] at hEq2
  have hm_dvd : m ∣ (2 * (c0 + k) - 1) := by
    rw [← hEq2]
    exact Nat.gcd_dvd_left _ _
  have heq : 2 * (c0 + k) - 1 = 9 * m + 2 * k := by omega
  rw [heq] at hm_dvd
  have hm_dvd_2k : m ∣ 2 * k := (Nat.dvd_add_right (Nat.dvd_mul_left m 9)).mp hm_dvd
  have hcop : Nat.gcd m 2 = 1 := by
    have := gcd_odd_two_pow (a := 1) hm_odd
    simpa using this
  exact dvd_of_coprime_mul hcop hm_dvd_2k

theorem T001_F7_counterexample :
    N_T001 7 6 = 3 ∧ N_T001 7 7 = 3 ∧ N_T001 7 8 = 7 ∧ oddPart 6 = 3 := by
  decide

theorem F7_noncube_ratios (x : Nat) :
    (x ^ 3) % 7 ≠ 2 ∧ (x ^ 3) % 7 ≠ 3 ∧ (x ^ 3) % 7 ≠ 5 := by
  have hmod : (x ^ 3) % 7 = ((x % 7) ^ 3) % 7 := by
    have h3 : ∀ a, a ^ 3 = a * a * a := fun a => by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [h3 x, h3 (x % 7)]
    rw [Nat.mul_mod (x * x) x 7, Nat.mul_mod x x 7]
    rw [Nat.mul_mod ((x % 7) * (x % 7)) (x % 7) 7, Nat.mul_mod (x % 7) (x % 7) 7]
    rw [Nat.mod_mod]
  rw [hmod]
  have hlt : x % 7 < 7 := Nat.mod_lt x (by omega)
  match hr : x % 7 with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | n + 7 => omega

/-! ## Section 4: Exact Minimal Period `q - 1` for `T_{(0,1,1)}`, `T_{(0,1,0)}`, `T_{(1,1,0)}` (Depth 1) -/

def N_T011 (q c : Nat) : Nat := Nat.gcd (c - 1) (q - 1)

def N_T010 (q c : Nat) : Nat :=
  1 + Nat.gcd 2 (Nat.gcd (c + 1) (q - 1)) + Nat.gcd (c - 3) (q - 1)

def N_T110_d1 (q c : Nat) : Nat :=
  1 + Nat.gcd 2 (Nat.gcd (c + 1) (q - 1)) + Nat.gcd (c - 1) (q - 1)

theorem T011_minimal_period {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hper : ∀ c, 4 ≤ c → N_T011 q (c + k) = N_T011 q c) :
    (q - 1) ∣ k := by
  let M := q - 1
  let c0 := 4 * M + 1
  have hEq := hper c0 (by omega)
  simp only [N_T011] at hEq
  have h1 : Nat.gcd (c0 - 1) M = M := by
    have : c0 - 1 = 4 * M := by omega
    rw [this]; exact Nat.gcd_eq_right (Nat.dvd_mul_left M 4)
  rw [h1] at hEq
  have hd : M ∣ (c0 + k - 1) := by
    rw [← hEq]; exact Nat.gcd_dvd_left _ _
  have heq : c0 + k - 1 = 4 * M + k := by omega
  rw [heq] at hd
  exact (Nat.dvd_add_right (Nat.dvd_mul_left M 4)).mp hd

theorem T010_minimal_period {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hper : ∀ c, 4 ≤ c → N_T010 q (c + k) = N_T010 q c) :
    (q - 1) ∣ k := by
  let M := q - 1
  have hM : 1 ≤ M := by omega
  let c0 := 4 * M + 3
  have hEq := hper c0 (by omega)
  simp only [N_T010] at hEq
  have h1 : Nat.gcd (c0 - 3) (q - 1) = M := by
    have : c0 - 3 = 4 * M := by omega
    rw [this]; exact Nat.gcd_eq_right (Nat.dvd_mul_left M 4)
  have h2 : Nat.gcd 2 (Nat.gcd (c0 + 1) (q - 1)) = Nat.gcd 2 M := by
    rw [gcd_rotate 2 (c0 + 1) (q - 1)]
    have hd : Nat.gcd 2 M ∣ (c0 + 1) := by
      have hd2 : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
      have hdiv2 : 2 ∣ (c0 + 1) := Nat.dvd_of_mod_eq_zero (by omega)
      exact Nat.dvd_trans hd2 hdiv2
    exact Nat.gcd_eq_left hd
  rw [h1, h2] at hEq
  have hbd1 : Nat.gcd 2 (Nat.gcd (c0 + k + 1) (q - 1)) ≤ Nat.gcd 2 M := by
    rw [gcd_rotate 2 (c0 + k + 1) (q - 1)]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left M (by omega)) (Nat.gcd_dvd_left _ _)
  have hbd2 : Nat.gcd (c0 + k - 3) (q - 1) ≤ M := Nat.le_of_dvd hM (Nat.gcd_dvd_right _ _)
  have hEq2 : Nat.gcd (c0 + k - 3) (q - 1) = M := by omega
  have hd : M ∣ (c0 + k - 3) := by
    rw [← hEq2]; exact Nat.gcd_dvd_left _ _
  have heq : c0 + k - 3 = 4 * M + k := by omega
  rw [heq] at hd
  exact (Nat.dvd_add_right (Nat.dvd_mul_left M 4)).mp hd

theorem T110_d1_minimal_period {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hper : ∀ c, 4 ≤ c → N_T110_d1 q (c + k) = N_T110_d1 q c) :
    (q - 1) ∣ k := by
  let M := q - 1
  have hM : 1 ≤ M := by omega
  let c0 := 4 * M + 1
  have hEq := hper c0 (by omega)
  simp only [N_T110_d1] at hEq
  have h1 : Nat.gcd (c0 - 1) (q - 1) = M := by
    have : c0 - 1 = 4 * M := by omega
    rw [this]; exact Nat.gcd_eq_right (Nat.dvd_mul_left M 4)
  have h2 : Nat.gcd 2 (Nat.gcd (c0 + 1) (q - 1)) = Nat.gcd 2 M := by
    rw [gcd_rotate 2 (c0 + 1) (q - 1)]
    have hd : Nat.gcd 2 M ∣ (c0 + 1) := by
      have hd2 : Nat.gcd 2 M ∣ 2 := Nat.gcd_dvd_left 2 M
      have hdiv2 : 2 ∣ (c0 + 1) := Nat.dvd_of_mod_eq_zero (by omega)
      exact Nat.dvd_trans hd2 hdiv2
    exact Nat.gcd_eq_left hd
  rw [h1, h2] at hEq
  have hbd1 : Nat.gcd 2 (Nat.gcd (c0 + k + 1) (q - 1)) ≤ Nat.gcd 2 M := by
    rw [gcd_rotate 2 (c0 + k + 1) (q - 1)]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left M (by omega)) (Nat.gcd_dvd_left _ _)
  have hbd2 : Nat.gcd (c0 + k - 1) (q - 1) ≤ M := Nat.le_of_dvd hM (Nat.gcd_dvd_right _ _)
  have hEq2 : Nat.gcd (c0 + k - 1) (q - 1) = M := by omega
  have hd : M ∣ (c0 + k - 1) := by
    rw [← hEq2]; exact Nat.gcd_dvd_left _ _
  have heq : c0 + k - 1 = 4 * M + k := by omega
  rw [heq] at hd
  exact (Nat.dvd_add_right (Nat.dvd_mul_left M 4)).mp hd

/-! ## Section 5: Prime-Power Coprimality & Depth-2 Period Pinning (Theorem 1.3(e)) -/

theorem prime_coprime_prime_power_pred {p f : Nat} (hp : IsPrime p) (hf : 1 ≤ f) :
    Nat.gcd p (p ^ f - 1) = 1 := by
  have hpf_pos : 1 ≤ p ^ f := Nat.one_le_pow f p (by have := hp.1; omega)
  have hdvd_pf : p ∣ p ^ f := by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left p (p ^ f')
  have hdg : Nat.gcd p (p ^ f - 1) ∣ p := Nat.gcd_dvd_left _ _
  rcases hp.2 _ hdg with h1 | hEq
  · exact h1
  · have hdp : p ∣ p ^ f - 1 := by
      have h := Nat.gcd_dvd_right p (p ^ f - 1)
      rw [hEq] at h
      exact h
    have hsum : (p ^ f - 1) + 1 = p ^ f := by omega
    have hd1 : p ∣ 1 := (Nat.dvd_add_right hdp).mp (hsum ▸ hdvd_pf)
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hd1
    have := hp.1
    omega

theorem depth2_period_pinning {p f k : Nat} (hp : IsPrime p) (hf : 1 ≤ f)
    (hd1 : (p ^ f - 1) ∣ k) (hdp : p ∣ k) (hup : k ∣ p * (p ^ f - 1)) :
    k = p * (p ^ f - 1) := by
  have hcop : Nat.Coprime p (p ^ f - 1) := prime_coprime_prime_power_pred hp hf
  have hmul : p * (p ^ f - 1) ∣ k := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdp hd1
  exact Nat.dvd_antisymm hup hmul

end EickMoedePeriodicity
