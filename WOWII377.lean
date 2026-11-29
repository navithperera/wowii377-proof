/-! Finite sums and counts over `{0, …, n-1}`, core Lean only. -/
set_option linter.unusedSectionVars false

namespace G377

/-- `S n f = f 0 + f 1 + ⋯ + f (n-1)`. -/
def S : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => S n f + f n

/-- `C n P` = number of `v < n` with `P v`. -/
def C (n : Nat) (P : Nat → Prop) [DecidablePred P] : Nat := S n (fun v => if P v then 1 else 0)

@[simp] theorem S_zero (f : Nat → Nat) : S 0 f = 0 := rfl
@[simp] theorem S_succ (n : Nat) (f : Nat → Nat) : S (n+1) f = S n f + f n := rfl

theorem S_add (n : Nat) (f g : Nat → Nat) : S n (fun v => f v + g v) = S n f + S n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S_succ, ih]; omega

theorem S_mul_const (n k : Nat) (f : Nat → Nat) : S n (fun v => k * f v) = k * S n f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [S_succ, ih, Nat.mul_add]

theorem S_le (n : Nat) (f g : Nat → Nat) (h : ∀ v, v < n → f v ≤ g v) : S n f ≤ S n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [S_succ]
    have := ih (fun v hv => h v (by omega)); have := h n (by omega); omega

theorem S_congr (n : Nat) (f g : Nat → Nat) (h : ∀ v, v < n → f v = g v) : S n f = S n g := by
  have := S_le n f g (fun v hv => Nat.le_of_eq (h v hv)); have := S_le n g f (fun v hv => Nat.le_of_eq (h v hv).symm); omega

theorem S_mul_le (n k : Nat) (f : Nat → Nat) (h : ∀ v, v < n → f v ≤ k) : S n f ≤ k * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [S_succ]
    have := ih (fun v hv => h v (by omega)); have := h n (by omega)
    rw [Nat.mul_succ]; omega

/-- Swapping a double sum. -/
theorem S_swap (n m : Nat) (F : Nat → Nat → Nat) :
    S n (fun a => S m (fun b => F a b)) = S m (fun b => S n (fun a => F a b)) := by
  induction n with
  | zero =>
    simp only [S_zero]
    induction m with
    | zero => rfl
    | succ m ih => simp [S_succ, ← ih]
  | succ n ih =>
    simp only [S_succ, ih]
    rw [← S_add]

@[simp] theorem S_zero_fun (n : Nat) : S n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

theorem S_indicator (m g : Nat) : S m (fun t => if g = t then 1 else 0) = if g < m then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [S_succ, ih]
    by_cases h1 : g < m
    · have : g ≠ m := by omega
      simp [h1, this, show g < m + 1 by omega]
    · by_cases h2 : g = m
      · subst h2; simp
      · simp [h1, h2, show ¬ g < m + 1 by omega]

section counts
variable (n : Nat)

theorem C_le (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, v < n → P v → Q v) : C n P ≤ C n Q := by
  unfold C; apply S_le; intro v hv
  by_cases hP : P v
  · simp [hP, h v hv hP]
  · simp [hP]

theorem C_congr (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, v < n → (P v ↔ Q v)) : C n P = C n Q := by
  have := C_le n P Q (fun v hv hp => (h v hv).1 hp)
  have := C_le n Q P (fun v hv hq => (h v hv).2 hq); omega

theorem C_split (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    C n P = C n (fun v => P v ∧ Q v) + C n (fun v => P v ∧ ¬ Q v) := by
  unfold C; rw [← S_add]; apply S_congr; intro v _
  by_cases hP : P v <;> by_cases hQ : Q v <;> simp [hP, hQ]

theorem C_or (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, v < n → ¬ (P v ∧ Q v)) : C n (fun v => P v ∨ Q v) = C n P + C n Q := by
  unfold C; rw [← S_add]; apply S_congr; intro v hv
  have := h v hv
  by_cases hP : P v <;> by_cases hQ : Q v <;> simp_all

theorem C_le_n (P : Nat → Prop) [DecidablePred P] : C n P ≤ n := by
  have := S_mul_le n 1 (fun v => if P v then 1 else 0) (fun v _ => by split <;> omega)
  unfold C; omega

theorem C_true : C n (fun _ => True) = n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold C at *; simp only [S_succ, ih]; simp

theorem C_compl (P : Nat → Prop) [DecidablePred P] : C n P + C n (fun v => ¬ P v) = n := by
  have h := C_split n (fun _ => True) P
  rw [C_true] at h
  have e1 : C n (fun v => True ∧ P v) = C n P := C_congr n _ _ (fun v _ => by simp)
  have e2 : C n (fun v => True ∧ ¬ P v) = C n (fun v => ¬ P v) := C_congr n _ _ (fun v _ => by simp)
  omega

theorem C_zero_of (P : Nat → Prop) [DecidablePred P] (h : ∀ v, v < n → ¬ P v) : C n P = 0 := by
  have := C_le n P (fun _ => False) (fun v hv hp => h v hv hp)
  have : C n (fun _ => False) = 0 := by
    unfold C; induction n with
    | zero => rfl
    | succ n ih => simp
  omega

theorem C_pos (P : Nat → Prop) [DecidablePred P] (a : Nat) (ha : a < n) (hP : P a) : 1 ≤ C n P := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold C at *; simp only [S_succ]
    by_cases h : a = n
    · subst h; simp [hP]
    · have := ih (by omega); omega

theorem C_single (a : Nat) (ha : a < n) : C n (fun v => v = a) = 1 := by
  unfold C
  have h1 := S_indicator n a
  rw [if_pos ha] at h1
  have h2 : (S n fun v => if v = a then 1 else 0) = S n (fun t => if a = t then 1 else 0) :=
    S_congr _ _ _ (fun v _ => by
      by_cases h : v = a
      · simp [h]
      · have : ¬ a = v := fun e => h e.symm
        simp [h, this])
  rw [h2]; exact h1

theorem C_two (P : Nat → Prop) [DecidablePred P] (a b : Nat) (ha : a < n) (hb : b < n)
    (hab : a ≠ b) (hPa : P a) (hPb : P b) : 2 ≤ C n P := by
  have h := C_split n P (fun v => v = a)
  have h1 : C n (fun v => P v ∧ v = a) = 1 := by
    rw [← C_single n a ha]; exact C_congr n _ _ (fun v _ => by constructor <;> intro h <;> simp_all)
  have h2 := C_pos n (fun v => P v ∧ ¬ v = a) b hb ⟨hPb, fun e => hab e.symm⟩
  omega

theorem C_three (P : Nat → Prop) [DecidablePred P] (a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hPa : P a) (hPb : P b) (hPc : P c) : 3 ≤ C n P := by
  have h := C_split n P (fun v => v = a)
  have h1 : C n (fun v => P v ∧ v = a) = 1 := by
    rw [← C_single n a ha]; exact C_congr n _ _ (fun v _ => by constructor <;> intro h <;> simp_all)
  have h2 := C_two n (fun v => P v ∧ ¬ v = a) b c hb hc hbc ⟨hPb, fun e => hab e.symm⟩ ⟨hPc, fun e => hac e.symm⟩
  omega

theorem C_le_one (P : Nat → Prop) [DecidablePred P]
    (h : ∀ a b, a < n → b < n → P a → P b → a = b) : C n P ≤ 1 := by
  induction n with
  | zero => unfold C; simp
  | succ n ih =>
    unfold C at *; simp only [S_succ]
    by_cases hn : P n
    · have : S n (fun v => if P v then 1 else 0) = 0 := by
        have := C_zero_of n P (fun v hv hv' => by have := h v n (by omega) (by omega) hv' hn; omega)
        unfold C at this; exact this
      simp [hn, this]
    · simp only [hn, if_false]; have := ih (fun a b ha hb => h a b (by omega) (by omega)); omega

/-- Fibre counting: summing the sizes of the fibres of `g` gives the total count. -/
theorem fiber (m : Nat) (P : Nat → Prop) [DecidablePred P] (g : Nat → Nat)
    (hg : ∀ v, v < n → P v → g v < m) :
    S m (fun t => C n (fun v => P v ∧ g v = t)) = C n P := by
  unfold C
  rw [S_swap]
  apply S_congr; intro v hv
  by_cases hP : P v
  · have := S_indicator m (g v)
    rw [if_pos (hg v hv hP)] at this
    simp only [hP, true_and, if_true]
    exact this
  · simp [hP]

/-- Counting with multiplicities: if `f v ≥ k` on the vertices with `P`, then `S n f ≥ k * C n P`. -/
theorem S_ge_mul (k : Nat) (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P]
    (h : ∀ v, v < n → P v → k ≤ f v) : k * C n P ≤ S n f := by
  unfold C
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [S_succ]
    have := ih (fun v hv hp => h v (by omega) hp)
    by_cases hP : P n
    · have := h n (by omega) hP; simp only [hP, if_true]; rw [Nat.mul_add]; omega
    · simp only [hP, if_false, Nat.add_zero]; omega

end counts

/-! ## Trees, degrees and the invariants of Conjecture 377

A tree on the vertex set `{0, …, n-1}` is given by a parent function: every vertex `v ≥ 1`
is joined to `par v < v`. Every finite tree arises this way (number the vertices in
breadth-first order from any root), so stating the theorem for all such `par` is the same as
stating it for all trees. -/

section tree
variable (n : Nat) (par : Nat → Nat)

/-- Adjacency in the tree with parent function `par`. -/
def Adj (u v : Nat) : Prop := u < n ∧ v < n ∧ ((0 < u ∧ par u = v) ∨ (0 < v ∧ par v = u))

instance (u : Nat) : DecidablePred (Adj n par u) := fun v => by unfold Adj; infer_instance

/-- Degree of a vertex. -/
def deg (v : Nat) : Nat := C n (Adj n par v)

/-- Running maximum `max (f 0) … (f (k-1))` (and `0` for `k = 0`). -/
def mx (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (mx f k) (f k)

/-- Maximum degree `Δ`. -/
def maxDeg : Nat := mx (deg n par) n

/-- `v` is an isolated vertex of `⟨M⟩`: it has maximum degree and no neighbour of maximum degree. -/
def IsI (v : Nat) : Prop :=
  v < n ∧ deg n par v = maxDeg n par ∧ C n (fun u => Adj n par v u ∧ deg n par u = maxDeg n par) = 0

instance : DecidablePred (IsI n par) := fun v => by unfold IsI; infer_instance

/-- `D` is a total dominating set: every vertex has a neighbour in `D`. -/
def IsTDS (D : Nat → Prop) : Prop := ∀ v, v < n → ∃ u, Adj n par v u ∧ D u

/-- First `d ≥ d₀` (searching `k` steps) satisfying `P`. -/
def firstSat (P : Nat → Prop) [DecidablePred P] : Nat → Nat → Nat
  | 0, d => d
  | k + 1, d => if P d then d else firstSat P k (d + 1)

/-- Upper median of the degree sequence: with degrees sorted `d₁ ≤ ⋯ ≤ dₙ`, it is
`d_(⌊n/2⌋+1)`, i.e. the least `d` such that at least `⌊n/2⌋ + 1` vertices have degree `≤ d`. -/
def upperMedian : Nat :=
  firstSat (fun d => n / 2 + 1 ≤ C n (fun v => deg n par v ≤ d)) (n + 1) 0

end tree

/-! ### Basic facts -/

theorem mx_ge (f : Nat → Nat) (k v : Nat) (hv : v < k) : f v ≤ mx f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [mx]
    by_cases h : v = k
    · subst h; omega
    · have := ih (by omega); omega

theorem firstSat_le (P : Nat → Prop) [DecidablePred P] (d₀ : Nat) (hP : P d₀) :
    ∀ k d, d ≤ d₀ → d₀ < d + k → firstSat P k d ≤ d₀ := by
  intro k
  induction k with
  | zero => intro d h1 h2; omega
  | succ k ih =>
    intro d h1 h2
    simp only [firstSat]
    by_cases h : P d
    · simp [h]; omega
    · simp only [h, if_false]
      have : d ≠ d₀ := fun e => h (e ▸ hP)
      exact ih (d + 1) (by omega) (by omega)

theorem C_pos_eq_pred (n : Nat) : C n (fun v => 0 < v) + 1 = n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · right; exact h
  · left
    have h1 := C_compl n (fun v => 0 < v)
    have h2 : C n (fun v => ¬ 0 < v) = C n (fun v => v = 0) := C_congr n _ _ (fun v _ => by omega)
    rw [h2, C_single n 0 h] at h1; omega

section facts
variable {n : Nat} {par : Nat → Nat} (hp : ∀ v, 0 < v → par v < v)
include hp

theorem adj_symm {u v : Nat} (h : Adj n par u v) : Adj n par v u := by
  unfold Adj at *; omega

theorem adj_lt {u v : Nat} (h : Adj n par u v) : u < n ∧ v < n := ⟨h.1, h.2.1⟩

theorem adj_ne {u v : Nat} (h : Adj n par u v) : u ≠ v := by
  have := hp u; have := hp v; unfold Adj at h; omega

theorem adj_down {u v : Nat} (h : Adj n par v u) (hlt : u < v) : 0 < v ∧ par v = u := by
  have := hp u; have := hp v; unfold Adj at h; omega

theorem adj_up {u v : Nat} (h : Adj n par v u) (hlt : v < u) : 0 < u ∧ par u = v := by
  have := hp u; have := hp v; unfold Adj at h; omega

theorem adj_par {v : Nat} (hv : v < n) (h0 : 0 < v) : Adj n par v (par v) := by
  have := hp v h0; unfold Adj; omega

theorem no_c3 {a b c : Nat} (h1 : Adj n par a b) (h2 : Adj n par b c) (h3 : Adj n par c a) : False := by
  have := hp a; have := hp b; have := hp c; unfold Adj at h1 h2 h3; omega

theorem no_c4 {a b c d : Nat} (h1 : Adj n par a b) (h2 : Adj n par b c) (h3 : Adj n par c d)
    (h4 : Adj n par d a) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have := hp a; have := hp b; have := hp c; have := hp d
  unfold Adj at h1 h2 h3 h4; omega

theorem no_c5 {a b c d e : Nat} (h1 : Adj n par a b) (h2 : Adj n par b c) (h3 : Adj n par c d)
    (h4 : Adj n par d e) (h5 : Adj n par e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have := hp a; have := hp b; have := hp c; have := hp d; have := hp e
  unfold Adj at h1 h2 h3 h4 h5; omega

/-- Number of children of `v`. -/
abbrev ch (n : Nat) (par : Nat → Nat) (v : Nat) : Nat := C n (fun c => 0 < c ∧ par c = v)

theorem deg_eq {v : Nat} (hv : v < n) : deg n par v = ch n par v + (if 0 < v then 1 else 0) := by
  unfold deg
  have e : C n (Adj n par v) = C n (fun u => (0 < u ∧ par u = v) ∨ (0 < v ∧ u = par v)) :=
    C_congr n _ _ (fun u hu => by have := hp u; have := hp v; unfold Adj; omega)
  rw [e, C_or n _ _ (fun u _ h => by
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h; have := hp u h1; have := hp v h3; omega)]
  by_cases h0 : 0 < v
  · have := hp v h0
    rw [C_congr n (fun u => 0 < v ∧ u = par v) (fun u => u = par v) (fun u _ => by simp [h0]),
      C_single n (par v) (by omega)]
    simp [h0]
  · rw [C_zero_of n (fun u => 0 < v ∧ u = par v) (fun u _ h => h0 h.1)]; simp [h0]

theorem sum_ch : S n (ch n par) = C n (fun v => 0 < v) := by
  have := fiber n n (fun c => 0 < c) par (fun c hc h => by have := hp c h; omega)
  exact this

theorem sum_deg (hn : 1 ≤ n) : S n (deg n par) + 2 = 2 * n := by
  have e : S n (deg n par) = S n (fun v => ch n par v + (if 0 < v then 1 else 0)) :=
    S_congr n _ _ (fun v hv => deg_eq hp hv)
  rw [e, S_add, sum_ch hp]
  have : S n (fun v => if 0 < v then 1 else 0) = C n (fun v => 0 < v) := rfl
  rw [this]
  rcases C_pos_eq_pred n with h | h <;> omega

theorem deg_pos (hn : 2 ≤ n) {v : Nat} (hv : v < n) : 1 ≤ deg n par v := by
  unfold deg
  by_cases h0 : 0 < v
  · exact C_pos n _ (par v) (by have := hp v h0; omega) (adj_par hp hv h0)
  · have h1 : par 1 = 0 := by have := hp 1 (by omega); omega
    exact C_pos n _ 1 (by omega) (by unfold Adj; omega)

theorem deg_le_max {v : Nat} (hv : v < n) : deg n par v ≤ maxDeg n par := mx_ge _ _ _ hv

end facts

theorem C_exists (n : Nat) (P : Nat → Prop) [DecidablePred P] (h : 1 ≤ C n P) : ∃ a, a < n ∧ P a := by
  apply Classical.byContradiction; intro hne
  have := C_zero_of n P (fun v hv hP => hne ⟨v, hv, hP⟩); omega

theorem C_or_le (n : Nat) (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    C n (fun v => P v ∨ Q v) ≤ C n P + C n Q := by
  unfold C; rw [← S_add]; apply S_le; intro v _
  by_cases hP : P v <;> by_cases hQ : Q v <;> simp [hP, hQ]

theorem C_eq_one_unique (n : Nat) (P : Nat → Prop) [DecidablePred P] (h : C n P ≤ 1)
    {a b : Nat} (ha : a < n) (hb : b < n) (hPa : P a) (hPb : P b) : a = b := by
  apply Classical.byContradiction; intro hab
  have := C_two n P a b ha hb hab hPa hPb; omega

section facts2
variable {n : Nat} {par : Nat → Nat} (hp : ∀ v, 0 < v → par v < v)
include hp

theorem IsI_lt {v : Nat} (h : IsI n par v) : v < n := h.1
theorem IsI_deg {v : Nat} (h : IsI n par v) : deg n par v = maxDeg n par := h.2.1
theorem IsI_nb {v u : Nat} (h : IsI n par v) (hu : Adj n par v u) : deg n par u ≠ maxDeg n par := by
  intro e
  have := C_pos n (fun u => Adj n par v u ∧ deg n par u = maxDeg n par) u (adj_lt hp hu).2 ⟨hu, e⟩
  have := h.2.2; omega
theorem IsI_nb_not {v u : Nat} (h : IsI n par v) (hu : Adj n par v u) : ¬ IsI n par u :=
  fun hI => IsI_nb hp h hu (IsI_deg hp hI)

theorem upperMedian_le_two (hn : 3 ≤ n) : upperMedian n par ≤ 2 := by
  unfold upperMedian
  apply firstSat_le _ 2 _ (n + 1) 0 (by omega) (by omega)
  -- at least ⌊n/2⌋+1 vertices have degree ≤ 2, from the degree sum 2n - 2
  have hs := sum_deg hp (n := n) (by omega)
  have hlow : S n (fun v => (if deg n par v ≤ 2 then 1 else 0) + 3 * (if ¬ deg n par v ≤ 2 then 1 else 0))
      ≤ S n (deg n par) := by
    apply S_le; intro v hv
    have := deg_pos hp (by omega) hv
    by_cases h : deg n par v ≤ 2 <;> simp [h] <;> omega
  rw [S_add] at hlow
  have h3 : S n (fun v => 3 * (if ¬ deg n par v ≤ 2 then 1 else 0))
      = 3 * C n (fun v => ¬ deg n par v ≤ 2) := by
    unfold C; exact S_mul_const n 3 _
  rw [h3] at hlow
  have hc := C_compl n (fun v => deg n par v ≤ 2)
  change C n (fun v => deg n par v ≤ 2) + 3 * C n (fun v => ¬ deg n par v ≤ 2) ≤ S n (deg n par) at hlow
  omega

theorem upperMedian_le_one (h : n + 1 ≤ 2 * C n (fun v => deg n par v ≤ 1)) : upperMedian n par ≤ 1 := by
  unfold upperMedian
  apply firstSat_le _ 1 _ (n + 1) 0 (by omega)
  · have := C_le_n n (fun v => deg n par v ≤ 1); omega
  · omega

theorem tds_two {D : Nat → Prop} [DecidablePred D] (hD : IsTDS n par D) (hn : 1 ≤ n) : 2 ≤ C n D := by
  obtain ⟨u, hu, hDu⟩ := hD 0 (by omega)
  obtain ⟨w, hw, hDw⟩ := hD u (adj_lt hp hu).2
  exact C_two n D u w (adj_lt hp hu).2 (adj_lt hp hw).2 (adj_ne hp hw) hDu hDw

end facts2

/-! ### Components of `T − X` via their top vertices -/

/-- Parent, made total: `par v` when `par v < v`, otherwise `0`. -/
def sp (par : Nat → Nat) (v : Nat) : Nat := if par v < v then par v else 0

/-- The top of `v`: climb towards the root `0` until the parent lies in `X` (or we reach `0`).
For `v ∉ X` this is the vertex of `v`'s component of `T − X` closest to the root. -/
def topF (par : Nat → Nat) (X : Nat → Prop) [DecidablePred X] (v : Nat) : Nat :=
  if h : v = 0 then 0 else if X (sp par v) then v else topF par X (sp par v)
termination_by v
decreasing_by unfold sp; split <;> omega

theorem topF_le (par : Nat → Nat) (X : Nat → Prop) [DecidablePred X] (v : Nat) : topF par X v ≤ v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rw [topF]
    by_cases h : v = 0
    · simp [h]
    · simp only [h, dite_false]
      split
      · omega
      · have hs : sp par v < v := by unfold sp; split <;> omega
        have := ih _ hs; omega

section main
variable {n : Nat} {par : Nat → Nat} (hp : ∀ v, 0 < v → par v < v)
include hp

theorem sp_eq {v : Nat} (h : 0 < v) : sp par v = par v := by unfold sp; simp [hp v h]

theorem topF_self (X : Nat → Prop) [DecidablePred X] {v : Nat} (h : v = 0 ∨ X (par v)) :
    topF par X v = v := by
  rw [topF]
  by_cases h0 : v = 0
  · simp [h0]
  · simp only [h0, dite_false]
    have : X (sp par v) := by
      rw [sp_eq hp (by omega)]
      rcases h with h | h
      · exact absurd h h0
      · exact h
    simp [this]

theorem topF_step (X : Nat → Prop) [DecidablePred X] {v : Nat} (h0 : 0 < v) (hX : ¬ X (par v)) :
    topF par X v = topF par X (par v) := by
  rw [topF]
  have hne : v ≠ 0 := by omega
  simp only [hne, dite_false]
  rw [sp_eq hp h0]; simp [hX]

/-- The isolates of `⟨M⟩` missed by `D`. -/
def Xs (n : Nat) (par : Nat → Nat) (D : Nat → Prop) (v : Nat) : Prop := IsI n par v ∧ ¬ D v
instance (D : Nat → Prop) [DecidablePred D] : DecidablePred (Xs n par D) :=
  fun v => by unfold Xs; infer_instance

/-- Tops: vertices outside `X` that are the root or whose parent is in `X`. -/
def isTop (n : Nat) (par : Nat → Nat) (D : Nat → Prop) (t : Nat) : Prop :=
  t < n ∧ ¬ Xs n par D t ∧ (t = 0 ∨ Xs n par D (par t))
instance (D : Nat → Prop) [DecidablePred D] : DecidablePred (isTop n par D) :=
  fun v => by unfold isTop; infer_instance

theorem n_pos_of (hΔ : 3 ≤ maxDeg n par) : 0 < n := by
  cases n with
  | zero => simp [maxDeg, mx] at hΔ
  | succ k => omega

/-- (W) every top has a vertex of `D ∖ I` with the same top. -/
theorem tops_witness (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D) (t : Nat)
    (hT : isTop n par D t) :
    ∃ w, w < n ∧ D w ∧ ¬ IsI n par w ∧ topF par (Xs n par D) w = t := by
  obtain ⟨ht, hXt, ht0⟩ := hT
  have topt : topF par (Xs n par D) t = t := topF_self hp _ ht0
  obtain ⟨u, htu, hDu⟩ := hD t ht
  have hun := (adj_lt hp htu).2
  have hut : t < u := by
    apply Classical.byContradiction; intro hlt
    have hne := adj_ne hp htu
    have ⟨h0, hpt⟩ := adj_down hp htu (by omega)
    rcases ht0 with e | hx
    · omega
    · rw [hpt] at hx; exact hx.2 hDu
  have ⟨hu0, hpu⟩ := adj_up hp htu hut
  have topu : topF par (Xs n par D) u = t := by
    rw [topF_step hp _ hu0 (by rw [hpu]; exact hXt), hpu, topt]
  by_cases hIu : IsI n par u
  · obtain ⟨z, huz, hDz⟩ := hD u hun
    have hzn := (adj_lt hp huz).2
    refine ⟨z, hzn, hDz, IsI_nb_not hp hIu huz, ?_⟩
    by_cases hzu : z < u
    · have ⟨_, e⟩ := adj_down hp huz hzu
      rw [hpu] at e; subst e; exact topt
    · have hne := adj_ne hp huz
      have ⟨hz0, hpz⟩ := adj_up hp huz (by omega)
      have : ¬ Xs n par D (par z) := by rw [hpz]; exact fun h => h.2 hDu
      rw [topF_step hp _ hz0 this, hpz, topu]
  · exact ⟨u, hun, hDu, hIu, topu⟩

/-- (A) `|D| ≥ |D ∩ I| + #tops`. -/
theorem bound_A (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D) :
    C n (fun v => D v ∧ IsI n par v) + C n (isTop n par D) ≤ C n D := by
  have top_lt : ∀ v, v < n → topF par (Xs n par D) v < n :=
    fun v hv => by have := topF_le par (Xs n par D) v; omega
  have pw : ∀ t, t < n →
      C n (fun v => (D v ∧ IsI n par v) ∧ topF par (Xs n par D) v = t) + (if isTop n par D t then 1 else 0)
      ≤ C n (fun v => D v ∧ topF par (Xs n par D) v = t) := by
    intro t _
    have hs := C_split n (fun v => D v ∧ topF par (Xs n par D) v = t) (IsI n par)
    have e : C n (fun v => (D v ∧ topF par (Xs n par D) v = t) ∧ IsI n par v)
        = C n (fun v => (D v ∧ IsI n par v) ∧ topF par (Xs n par D) v = t) :=
      C_congr n _ _ (fun v _ => by
        constructor
        · intro h; exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
        · intro h; exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    by_cases hT : isTop n par D t
    · obtain ⟨w, hw, hDw, hIw, htw⟩ := tops_witness hp D hD t hT
      have := C_pos n (fun v => (D v ∧ topF par (Xs n par D) v = t) ∧ ¬ IsI n par v) w hw ⟨⟨hDw, htw⟩, hIw⟩
      rw [if_pos hT]; omega
    · rw [if_neg hT]; omega
  have f1 := fiber n n (fun v => D v ∧ IsI n par v) (topF par (Xs n par D)) (fun v hv _ => top_lt v hv)
  have f2 := fiber n n D (topF par (Xs n par D)) (fun v hv _ => top_lt v hv)
  have hle := S_le n _ _ pw
  rw [S_add, f1, f2] at hle
  exact hle

/-- (B) `#tops ≥ 2|X| + 1` when `Δ ≥ 3`. -/
theorem bound_B (D : Nat → Prop) [DecidablePred D] (hΔ : 3 ≤ maxDeg n par) :
    2 * C n (Xs n par D) + 1 ≤ C n (isTop n par D) := by
  have hn := n_pos_of hp hΔ
  have h1 : C n (fun c => (0 < c ∧ Xs n par D (par c)) ∨ (c = 0 ∧ ¬ Xs n par D 0)) ≤ C n (isTop n par D) := by
    apply C_le; intro c hc h
    rcases h with ⟨h0, hX⟩ | ⟨e, hX0⟩
    · refine ⟨hc, ?_, Or.inr hX⟩
      intro hXc
      exact IsI_nb_not hp hXc.1 (adj_par hp hc h0) hX.1
    · subst e; exact ⟨hc, hX0, Or.inl rfl⟩
  rw [C_or n _ _ (fun c _ h => by omega)] at h1
  have h3 : C n (fun c => c = 0 ∧ ¬ Xs n par D 0) = if Xs n par D 0 then 0 else 1 := by
    by_cases hX0 : Xs n par D 0
    · rw [if_pos hX0]; exact C_zero_of n _ (fun c _ h => h.2 hX0)
    · rw [if_neg hX0, C_congr n _ (fun c => c = 0) (fun c _ => by simp [hX0])]
      exact C_single n 0 hn
  have h4 : C n (fun c => 0 < c ∧ Xs n par D (par c))
      = S n (fun x => C n (fun c => (0 < c ∧ Xs n par D (par c)) ∧ par c = x)) :=
    (fiber n n _ par (fun c hc h => by have := hp c h.1; omega)).symm
  have h5 : ∀ x, x < n → 2 * (if Xs n par D x then 1 else 0) + (if x = 0 ∧ Xs n par D x then 1 else 0)
      ≤ C n (fun c => (0 < c ∧ Xs n par D (par c)) ∧ par c = x) := by
    intro x hx
    by_cases hXx : Xs n par D x
    · have e : C n (fun c => (0 < c ∧ Xs n par D (par c)) ∧ par c = x) = ch n par x :=
        C_congr n _ _ (fun c _ => by
          constructor
          · intro h; exact ⟨h.1.1, h.2⟩
          · intro h; exact ⟨⟨h.1, by rw [h.2]; exact hXx⟩, h.2⟩)
      rw [e]
      have hd := deg_eq hp hx
      rw [IsI_deg hp hXx.1] at hd
      by_cases h0 : x = 0
      · subst h0
        rw [if_pos hXx, if_pos ⟨rfl, hXx⟩]
        simp at hd; omega
      · rw [if_pos hXx, if_neg (fun h => h0 h.1)]
        rw [if_pos (by omega : 0 < x)] at hd; omega
    · rw [if_neg hXx, if_neg (fun h => hXx h.2)]; omega
  have hs := S_le n _ _ h5
  rw [← h4, S_add, S_mul_const] at hs
  have h6 : C n (fun x => x = 0 ∧ Xs n par D x) = if Xs n par D 0 then 1 else 0 := by
    by_cases hX0 : Xs n par D 0
    · rw [if_pos hX0, C_congr n _ (fun x => x = 0) (fun x _ => by
        constructor
        · intro h; exact h.1
        · intro h; subst h; exact ⟨rfl, hX0⟩)]
      exact C_single n 0 hn
    · rw [if_neg hX0]; exact C_zero_of n _ (fun x _ h => by rw [h.1] at h; exact hX0 h.2)
  change 2 * C n (Xs n par D) + C n (fun x => x = 0 ∧ Xs n par D x) ≤ C n (fun c => 0 < c ∧ Xs n par D (par c)) at hs
  rw [h6] at hs
  by_cases hX0 : Xs n par D 0
  · rw [if_pos hX0] at hs; rw [if_pos hX0] at h3; omega
  · rw [if_neg hX0] at hs; rw [if_neg hX0] at h3; omega

/-- The main counting bound, for `Δ ≥ 3`: `|I| + |I ∖ D| + 1 ≤ |D|`. -/
theorem main_bound (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D) (hΔ : 3 ≤ maxDeg n par) :
    C n (IsI n par) + C n (Xs n par D) + 1 ≤ C n D := by
  have A := bound_A hp D hD
  have B := bound_B hp D hΔ
  have hC := C_split n (IsI n par) D
  have e : C n (fun v => IsI n par v ∧ D v) = C n (fun v => D v ∧ IsI n par v) :=
    C_congr n _ _ (fun v _ => And.comm)
  change C n (IsI n par) = C n (fun v => IsI n par v ∧ D v) + C n (Xs n par D) at hC
  omega

end main

theorem S_point (n z k : Nat) (hz : z < n) : S n (fun d => if d = z then k else 0) = k := by
  have e : S n (fun d => if d = z then k else 0) = S n (fun d => k * (if d = z then 1 else 0)) :=
    S_congr n _ _ (fun d _ => by by_cases h : d = z <;> simp [h])
  rw [e, S_mul_const]
  have := C_single n z hz
  unfold C at this; rw [this]; simp

theorem C_eq_two (n : Nat) (P : Nat → Prop) [DecidablePred P] (h : C n P = 2) :
    ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ P a ∧ P b ∧ ∀ c, c < n → P c → c = a ∨ c = b := by
  obtain ⟨a, ha, hPa⟩ := C_exists n P (by omega)
  have hs := C_split n P (fun v => v = a)
  have e1 : C n (fun v => P v ∧ v = a) = 1 := by
    rw [C_congr n _ (fun v => v = a) (fun v _ => ⟨fun h => h.2, fun h => ⟨h ▸ hPa, h⟩⟩)]
    exact C_single n a ha
  obtain ⟨b, hb, hPb, hba⟩ := C_exists n (fun v => P v ∧ ¬ v = a) (by omega)
  refine ⟨a, b, ha, hb, fun e => hba e.symm, hPa, hPb, ?_⟩
  intro c hc hPc
  apply Classical.byContradiction; intro hne
  have := C_three n P a b c ha hb hc (fun e => hba e.symm) (fun e => hne (Or.inl e.symm))
    (fun e => hne (Or.inr e.symm)) hPa hPb hPc
  omega

section special
variable {n : Nat} {par : Nat → Nat} (hp : ∀ v, 0 < v → par v < v)
include hp

/-- The exceptional configuration: every isolate is in `D` and `D` has exactly one other vertex.
Then more than half of the vertices are leaves. -/
theorem special_case (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D)
    (hΔ : 3 ≤ maxDeg n par) (hX : C n (Xs n par D) = 0) (hI : 1 ≤ C n (IsI n par))
    (hE : C n (fun v => D v ∧ ¬ IsI n par v) ≤ 1) :
    n + 1 ≤ 2 * C n (fun v => deg n par v ≤ 1) := by
  have hn := n_pos_of hp hΔ
  have hXall : ∀ v, v < n → IsI n par v → D v := by
    intro v hv hIv
    apply Classical.byContradiction; intro hDv
    have := C_pos n (Xs n par D) v hv ⟨hIv, hDv⟩; omega
  obtain ⟨x0, hx0n, hx0⟩ := C_exists n _ hI
  obtain ⟨z, hx0z, hDz⟩ := hD x0 hx0n
  have hzn := (adj_lt hp hx0z).2
  have hzI : ¬ IsI n par z := IsI_nb_not hp hx0 hx0z
  have huniq : ∀ w, w < n → D w → ¬ IsI n par w → w = z :=
    fun w hw hDw hIw => C_eq_one_unique n _ hE hw hzn ⟨hDw, hIw⟩ ⟨hDz, hzI⟩
  have S1 : ∀ x, IsI n par x → Adj n par x z := by
    intro x hx
    obtain ⟨u, hxu, hDu⟩ := hD x (IsI_lt hp hx)
    have := huniq u (adj_lt hp hxu).2 hDu (IsI_nb_not hp hx hxu)
    subst this; exact hxu
  have hor : ∀ y, y < n → D y → IsI n par y ∨ y = z := by
    intro y hy hDy
    by_cases h : IsI n par y
    · exact Or.inl h
    · exact Or.inr (huniq y hy hDy h)
  -- (S2) every vertex outside `D` is a leaf
  have S2 : ∀ v, v < n → ¬ D v → deg n par v = 1 := by
    intro v hv hDv
    obtain ⟨d, hvd, hDd⟩ := hD v hv
    have hdn := (adj_lt hp hvd).2
    have hvz : v ≠ z := fun e => hDv (e ▸ hDz)
    have all_d : ∀ w, Adj n par v w → w = d := by
      intro w hvw
      apply Classical.byContradiction; intro hwd
      have hwn := (adj_lt hp hvw).2
      rcases hor d hdn hDd with hId | hdz
      · by_cases hDw : D w
        · rcases hor w hwn hDw with hIw | hwz
          · exact no_c4 hp hvd (S1 d hId) (adj_symm hp (S1 w hIw)) (adj_symm hp hvw) hvz (fun e => hwd e.symm)
          · subst hwz; exact no_c3 hp hvd (S1 d hId) (adj_symm hp hvw)
        · obtain ⟨d', hwd', hDd'⟩ := hD w hwn
          have hd'n := (adj_lt hp hwd').2
          have hvd' : v ≠ d' := fun e => hDv (e ▸ hDd')
          have hwz : w ≠ z := fun e => hDw (e ▸ hDz)
          have hwdd : w ≠ d := fun e => hDw (e ▸ hDd)
          by_cases hdd : d' = d
          · subst hdd; exact no_c3 hp hvw hwd' (adj_symm hp hvd)
          · rcases hor d' hd'n hDd' with hId' | hd'z
            · exact no_c5 hp hvw hwd' (S1 d' hId') (adj_symm hp (S1 d hId)) (adj_symm hp hvd)
                hvd' hvz hwz hwdd hdd
            · subst hd'z
              exact no_c4 hp hvw hwd' (adj_symm hp (S1 d hId)) (adj_symm hp hvd) hvz hwdd
      · subst hdz
        by_cases hDw : D w
        · rcases hor w hwn hDw with hIw | hwz
          · exact no_c3 hp hvw (S1 w hIw) (adj_symm hp hvd)
          · exact hwd hwz
        · obtain ⟨d', hwd', hDd'⟩ := hD w hwn
          have hd'n := (adj_lt hp hwd').2
          have hvd' : v ≠ d' := fun e => hDv (e ▸ hDd')
          have hwz : w ≠ d := fun e => hDw (e ▸ hDd)
          by_cases hdd : d' = d
          · subst hdd; exact no_c3 hp hvw hwd' (adj_symm hp hvd)
          · rcases hor d' hd'n hDd' with hId' | hd'z
            · exact no_c4 hp hvw hwd' (S1 d' hId') (adj_symm hp hvd) hvd' hwz
            · exact hdd hd'z
    have h1 : deg n par v ≤ 1 := C_le_one n _ (fun a b _ _ ha hb => by rw [all_d a ha, all_d b hb])
    have h2 : 1 ≤ deg n par v := C_pos n _ d hdn hvd
    omega
  -- counting
  have hcompl := C_compl n D
  have hDcount : C n D = C n (IsI n par) + 1 := by
    have hs := C_split n D (IsI n par)
    have e1 : C n (fun v => D v ∧ IsI n par v) = C n (IsI n par) :=
      C_congr n _ _ (fun v hv => ⟨fun h => h.2, fun h => ⟨hXall v hv h, h⟩⟩)
    have e2 : 1 ≤ C n (fun v => D v ∧ ¬ IsI n par v) := C_pos n _ z hzn ⟨hDz, hzI⟩
    omega
  have hdegz : 1 ≤ deg n par z := C_pos n _ x0 hx0n (adj_symm hp hx0z)
  -- double counting of edges between `D` and its complement
  have hswap := S_swap n n (fun d v => if D d ∧ ¬ D v ∧ Adj n par d v then 1 else 0)
  have rhs : S n (fun v => S n (fun d => if D d ∧ ¬ D v ∧ Adj n par d v then 1 else 0)) = C n (fun v => ¬ D v) := by
    apply S_congr; intro v hv
    change C n (fun d => D d ∧ ¬ D v ∧ Adj n par d v) = if ¬ D v then 1 else 0
    by_cases hDv : D v
    · rw [if_neg (fun h => h hDv)]; exact C_zero_of n _ (fun d _ h => h.2.1 hDv)
    · rw [if_pos hDv]
      have hle : C n (fun d => D d ∧ ¬ D v ∧ Adj n par d v) ≤ deg n par v :=
        C_le n _ _ (fun d _ h => adj_symm hp h.2.2)
      obtain ⟨d0, hvd0, hDd0⟩ := hD v hv
      have := C_pos n (fun d => D d ∧ ¬ D v ∧ Adj n par d v) d0 (adj_lt hp hvd0).2 ⟨hDd0, hDv, adj_symm hp hvd0⟩
      have := S2 v hv hDv; omega
  have lhs_pw : ∀ d, d < n →
      2 * (if IsI n par d then 1 else 0) + (if d = z then deg n par z else 0)
      ≤ C n (fun v => D d ∧ ¬ D v ∧ Adj n par d v) + (if d = z then C n (IsI n par) else 0) := by
    intro d hd
    have hsplit := C_split n (Adj n par d) D
    have e0 : deg n par d = C n (fun v => Adj n par d v ∧ D v) + C n (fun v => Adj n par d v ∧ ¬ D v) := hsplit
    by_cases hId : IsI n par d
    · have hdz : d ≠ z := fun e => hzI (e ▸ hId)
      rw [if_pos hId, if_neg hdz, if_neg hdz]
      have hD1 : C n (fun v => Adj n par d v ∧ D v) ≤ 1 :=
        C_le_one n _ (fun a b ha hb h1 h2 => by
          rw [huniq a ha h1.2 (IsI_nb_not hp hId h1.1), huniq b hb h2.2 (IsI_nb_not hp hId h2.1)])
      have e : C n (fun v => D d ∧ ¬ D v ∧ Adj n par d v) = C n (fun v => Adj n par d v ∧ ¬ D v) :=
        C_congr n _ _ (fun v _ => ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hXall d hd hId, h.2, h.1⟩⟩)
      rw [e]
      have := IsI_deg hp hId; omega
    · rw [if_neg hId]
      by_cases hdz : d = z
      · subst hdz
        rw [if_pos rfl, if_pos rfl]
        have e : C n (fun v => D d ∧ ¬ D v ∧ Adj n par d v) = C n (fun v => Adj n par d v ∧ ¬ D v) :=
          C_congr n _ _ (fun v _ => ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hDz, h.2, h.1⟩⟩)
        have e2 : C n (fun v => Adj n par d v ∧ D v) = C n (IsI n par) :=
          C_congr n _ _ (fun v hv => ⟨fun h => by
              rcases hor v hv h.2 with h' | h'
              · exact h'
              · exact absurd h'.symm (adj_ne hp h.1),
            fun h => ⟨adj_symm hp (S1 v h), hXall v hv h⟩⟩)
        rw [e]; omega
      · rw [if_neg hdz, if_neg hdz]; omega
  have hlhs := S_le n _ _ lhs_pw
  rw [S_add, S_add, S_mul_const, S_point n z _ hzn, S_point n z _ hzn] at hlhs
  change 2 * C n (IsI n par) + deg n par z
      ≤ S n (fun d => S n (fun v => if D d ∧ ¬ D v ∧ Adj n par d v then 1 else 0)) + C n (IsI n par) at hlhs
  rw [hswap, rhs] at hlhs
  -- leaves
  have hleaf : C n (fun v => ¬ D v) + (if deg n par z ≤ 1 then 1 else 0) ≤ C n (fun v => deg n par v ≤ 1) := by
    have h1 : C n (fun v => ¬ D v ∨ (v = z ∧ deg n par z ≤ 1)) ≤ C n (fun v => deg n par v ≤ 1) := by
      apply C_le; intro v hv h
      rcases h with h | ⟨e, h⟩
      · have := S2 v hv h; omega
      · subst e; exact h
    rw [C_or n _ _ (fun v _ h => by rcases h with ⟨hnd, e, _⟩; subst e; exact hnd hDz)] at h1
    by_cases hz1 : deg n par z ≤ 1
    · rw [if_pos hz1]
      rw [C_congr n (fun v => v = z ∧ deg n par z ≤ 1) (fun v => v = z) (fun v _ => by simp [hz1]),
        C_single n z hzn] at h1
      exact h1
    · rw [if_neg hz1]
      rw [C_zero_of n (fun v => v = z ∧ deg n par z ≤ 1) (fun v _ h => hz1 h.2)] at h1
      omega
  by_cases hz1 : deg n par z ≤ 1
  · rw [if_pos hz1] at hleaf; omega
  · rw [if_neg hz1] at hleaf; omega

/-- The case `Δ ≤ 2` with an isolate: the tree is the path on three vertices. -/
theorem small_case (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D) (hn : 3 ≤ n)
    (hΔ : maxDeg n par ≤ 2) (x0 : Nat) (hx0n : x0 < n) (hx0 : IsI n par x0) :
    C n (IsI n par) + upperMedian n par ≤ C n D := by
  have hdx := IsI_deg hp hx0
  obtain ⟨y, hy, hxy⟩ := C_exists n _ (deg_pos hp (by omega) hx0n)
  have hdy := deg_pos hp (by omega) hy
  have hdy' := IsI_nb hp hx0 hxy
  have hdy'' := deg_le_max hp hy
  have hΔ2 : maxDeg n par = 2 := by omega
  obtain ⟨a, b, ha, hb, hab, hxa, hxb, hall⟩ := C_eq_two n _ (show deg n par x0 = 2 by omega)
  have hda : deg n par a = 1 := by
    have := deg_pos hp (by omega) ha; have := IsI_nb hp hx0 hxa; have := deg_le_max hp ha; omega
  have hdb : deg n par b = 1 := by
    have := deg_pos hp (by omega) hb; have := IsI_nb hp hx0 hxb; have := deg_le_max hp hb; omega
  have nba : ∀ w, Adj n par a w → w = x0 := fun w h =>
    C_eq_one_unique n _ (by unfold deg at hda; omega) (adj_lt hp h).2 hx0n h (adj_symm hp hxa)
  have nbb : ∀ w, Adj n par b w → w = x0 := fun w h =>
    C_eq_one_unique n _ (by unfold deg at hdb; omega) (adj_lt hp h).2 hx0n h (adj_symm hp hxb)
  let Sx : Nat → Prop := fun v => v = x0 ∨ v = a ∨ v = b
  have closed : ∀ u w, Sx u → Adj n par u w → Sx w := by
    intro u w hu huw
    rcases hu with e | e | e <;> subst e
    · rcases hall w (adj_lt hp huw).2 huw with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl (nba w huw)
    · exact Or.inl (nbb w huw)
  have root : ∀ y, y < n → Sx y → Sx 0 := by
    intro y
    induction y using Nat.strongRecOn with
    | ind y ih =>
      intro hy hSy
      by_cases h0 : y = 0
      · subst h0; exact hSy
      · have hpy := hp y (by omega)
        exact ih (par y) hpy (by omega) (closed y (par y) hSy (adj_par hp hy (by omega)))
  have h0 : Sx 0 := root x0 hx0n (Or.inl rfl)
  have allS : ∀ v, v < n → Sx v := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro hv
      by_cases hv0 : v = 0
      · subst hv0; exact h0
      · have hpv := hp v (by omega)
        exact closed (par v) v (ih (par v) hpv (by omega)) (adj_symm hp (adj_par hp hv (by omega)))
  have hn3 : n ≤ 3 := by
    have h1 : C n (fun _ => True) ≤ C n Sx := C_le n _ _ (fun v hv _ => allS v hv)
    have h2 := C_or_le n (fun v => v = x0) (fun v => v = a ∨ v = b)
    have h3 := C_or_le n (fun v => v = a) (fun v => v = b)
    rw [C_true] at h1
    rw [C_single n x0 hx0n] at h2
    rw [C_single n a ha, C_single n b hb] at h3
    change n ≤ C n (fun v => v = x0 ∨ v = a ∨ v = b) at h1
    omega
  have hI1 : C n (IsI n par) ≤ 1 := C_le_one n _ (fun u w hu hw hIu hIw => by
    have du := IsI_deg hp hIu; have dw := IsI_deg hp hIw
    rcases allS u hu with e | e | e <;> rcases allS w hw with f | f | f <;> subst e <;> subst f <;> omega)
  have hm : upperMedian n par ≤ 1 := by
    apply upperMedian_le_one hp
    have := C_two n (fun v => deg n par v ≤ 1) a b ha hb hab (by omega) (by omega)
    omega
  have := tds_two hp hD (by omega)
  omega

end special

/-! ## The theorem -/

/-- **Graffiti.pc Conjecture 377** (Written on the Wall II, 18 February 2009).
For every tree `T` on `n ≥ 3` vertices and every total dominating set `D` of `T`,
`|D| ≥ (number of isolates of ⟨M⟩) + (upper median of the degree sequence)`,
where `M` is the set of maximum-degree vertices. Hence `γ_t(T) ≥ iso(⟨M⟩) + upper median(T)`.

The tree has vertex set `{0, …, n-1}`, and each vertex `v ≥ 1` is joined to `par v < v`. -/
theorem wowii377 (n : Nat) (par : Nat → Nat) (hn : 3 ≤ n) (hp : ∀ v, 0 < v → par v < v)
    (D : Nat → Prop) [DecidablePred D] (hD : IsTDS n par D) :
    C n (IsI n par) + upperMedian n par ≤ C n D := by
  have hm2 := upperMedian_le_two hp (n := n) hn
  have hD2 := tds_two hp hD (by omega)
  by_cases hI : C n (IsI n par) = 0
  · omega
  obtain ⟨x0, hx0n, hx0⟩ := C_exists n (IsI n par) (by omega)
  by_cases hΔ : 3 ≤ maxDeg n par
  · have hmain := main_bound hp D hD hΔ
    by_cases hX : 1 ≤ C n (Xs n par D)
    · omega
    · have hX0 : C n (Xs n par D) = 0 := by omega
      have hs := C_split n D (IsI n par)
      have hsI := C_split n (IsI n par) D
      have e : C n (fun v => IsI n par v ∧ D v) = C n (fun v => D v ∧ IsI n par v) :=
        C_congr n _ _ (fun v _ => And.comm)
      change C n (IsI n par) = C n (fun v => IsI n par v ∧ D v) + C n (Xs n par D) at hsI
      by_cases hE : 2 ≤ C n (fun v => D v ∧ ¬ IsI n par v)
      · omega
      · have := special_case hp D hD hΔ hX0 (by omega) (by omega)
        have := upperMedian_le_one hp this
        omega
  · exact small_case hp D hD hn (by omega) x0 hx0n hx0

end G377
