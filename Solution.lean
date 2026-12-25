module
public import Std
@[expose] public section
namespace Roots
abbrev Map := Nat → Nat
structure Path (N : Nat) (f : Map) : Prop where
  bound : ∀ i, f i ≤ N
  step : ∀ i, f i ≤ f (i+1) ∧ f (i+1) ≤ f i + 1
  stop : ∀ i, N ≤ i → f i = f N
def sq (f : Map) : Map := fun i => f (f i)
def Root (N : Nat) (g f : Map) : Prop := Path N f ∧ sq f = g
def Side (m : Nat) (f : Map) : Prop :=
  Path m f ∧ f 0 = 0 ∧ ∀ i, 0 < i → f i < i
def proj (a b : Nat) : Map := fun i => max a (min i b)
def Lists {α : Type} (P : α → Prop) (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ P x
def Size {α : Type} (P : α → Prop) (k : Nat) : Prop :=
  ∃ xs, Lists P xs ∧ xs.length = k
def D : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => D (n + 1) + D n
variable {N : Nat} {f : Map}
end Roots
namespace Roots
def ones (w : List Bool) : Nat := w.count true
def cost (w : List Bool) : Nat := w.length + ones w
def tiles : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => [[false]]
  | n+2 => (tiles (n+1)).map (false :: ·) ++ (tiles n).map (true :: ·)
end Roots
namespace Roots
def edge (f : Map) (i : Nat) : Bool := decide (f i < f (i+1))
def accept (g : Map) : Nat → List Bool → Bool
  | 0, w => w.isEmpty
  | _+1, [] => false
  | n+1, false :: w => !(edge g n) && accept g n w
  | n+1, true :: w => accept g n (w ++ [edge g n])
def good (m : Nat) (g : Map) :=
  (tiles (m - g m)).filter (accept g m)
def mult (m : Nat) (g : Map) := (good m g).length
end Roots
namespace Roots
def tick : Bool → List Bool → Option (List Bool)
  | _, [] => none
  | true, false :: _ => none
  | false, false :: w => some w
  | b, true :: w => some (w ++ [b])
def spin : Nat → List Bool → Option (List Bool)
  | 0, w => some w
  | n+1, w => (tick true w).bind (spin n)
def scan : List Nat → List Bool → Bool
  | [], w => w.isEmpty
  | x :: xs, w =>
    match (spin x w).bind (tick false) with
    | none => false
    | some v => scan xs v
def runMult (xs : List Nat) : Nat :=
  ((tiles xs.length).filter (scan xs)).length
def cap (c : Nat) := (c+1)/2
def clip : List Nat → List Nat
  | [] => []
  | x :: xs => min x (cap (xs.length+1)) :: clip xs
def Valid : List Nat → Prop
  | [] => True
  | x :: xs => ( (xs.length+1)%2 = 0 ∨ x < cap (xs.length+1) ) ∧ Valid xs
def holes : List Nat → Nat
  | [] => 0
  | x :: xs => holes xs + (if x = cap (xs.length+1) then 1 else 0)
def layer (c t : Nat) (g : Map) : Prop := Side (c+t) g ∧ g (c+t) = t
end Roots
namespace Roots
def delta (f : Nat → Int) (n : Nat) := f (n+1) - f n
def diffs : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | k+1, f => diffs k (delta f)
def Poly (d s : Nat) (a : Nat → Nat) : Prop :=
  ∀ n, s ≤ n → diffs (d+1) (fun n => (a n : Int)) n = 0
end Roots
namespace Roots
variable {α β : Type}
variable {P Q : α → Prop} {k l : Nat}
def crossSum (N : Nat) (a b : Nat → Nat) : Nat :=
  ((List.range (N + 1)).map fun l =>
    ((List.range (N - l + 1)).map fun r => a l * b r).sum).sum
def convolution (N : Nat) (a : Nat → Nat) : Nat := crossSum N a a
end Roots
namespace Roots
def ways : Nat → Nat → Nat
  | 0 => fun n => if n = 0 then 1 else 0
  | h + 1 => fun n => ((List.range (n+1)).map (ways h)).sum
def shifted (h s t : Nat) : Nat := if s ≤ t then ways h (t-s) else 0
end Roots
namespace Roots
def grow (m x : Nat) (f : Map) : Map :=
  fun i => f (min i m) + min x (i - (m+1))
def fromRuns : List Nat → Map
  | [] => fun _ => 0
  | x :: xs => grow (xs.length + xs.sum) x (fromRuns xs)
end Roots
namespace Roots
def join (N l r : Nat) (u v : Map) : Map := fun i =>
  if i < l then l - u (l - i)
  else if i ≤ N-r then i
  else N-r + v (i - (N-r))
variable {N l r l' r' : Nat} {u v u' v' g : Map}
end Roots
namespace Roots
def SR (m : Nat) (g f : Map) : Prop := Side m f ∧ sq f = g
end Roots
namespace Roots
def riseAt (n : Nat) (f : Map) : Map :=
  fun i => f i + if n < i then 1 else 0
def sides : Nat → List Map
  | 0 => [fun _ => 0]
  | 1 => [fun _ => 0]
  | n+2 =>
    let xs := sides (n+1)
    xs ++ xs.map (riseAt (n+1))
def sideCount (test : Nat → Bool) (m : Nat) : Nat :=
  ((sides m).filter (fun u => test (mult m u))).length
end Roots
namespace Roots
def cut (f : Map) (a : Nat) : Nat → List Bool
  | 0 => []
  | d+1 => edge f (a+d) :: cut f a d
def code (m : Nat) (f : Map) := cut f (f m) (m - f m)
def Step (f : Map) (i : Nat) := f i ≤ f (i+1) ∧ f (i+1) ≤ f i + 1
structure Witness (m : Nat) (g f : Map) : Prop where
  base : f 0 = 0
  inc : ∀ i, i < m → Step f i
  below : ∀ i, i < m → f (i+1) ≤ i
  hit : ∀ i, i ≤ m → f (f i) = g i
variable {m n : Nat} {g f h : Map}
def pending (b z : Bool) (w : List Bool) := if b then w ++ [z] else w
end Roots
namespace Roots
def patterns : Nat → List (List Nat)
  | 0 => [[]]
  | c+1 => (List.range (cap (c+1)+1)).flatMap fun x => (patterns c).map (x :: ·)
def cutoff : Nat → Nat
  | 0 => 0
  | c+1 => cutoff c + (c+1)/2
def selected (c : Nat) (test : Nat → Bool) :=
  (patterns c).filter fun p => test (runMult p)
def layerCount (c : Nat) (test : Nat → Bool) (t : Nat) :=
  ((selected c test).map fun p => shifted (holes p) p.sum t).sum
def inLayer (c t : Nat) (test : Nat → Bool) (g : Map) :=
  layer c t g ∧ ∃ k, Size (SR (c+t) g) k ∧ test k = true
end Roots
namespace Roots
def top : Nat → List Nat
  | 0 => []
  | c+1 => ((c+1)/2) :: top c
def startWord (c : Nat) : List Bool :=
  List.replicate (c/2) true ++ if c%2 = 0 then [] else [false]
end Roots
namespace Roots
def Hottest (c : Nat) (p : List Nat) : Prop :=
  p.length = c ∧ clip p = p ∧ 0 < runMult p ∧ holes p = c/2
def alpha (c : Nat) : Nat := if c%2 = 0 then 1 else c/2 + 1
end Roots
namespace Roots
abbrev Word := List Bool
abbrev bars (k : Nat) : Word := List.replicate k true
def single (a b : Nat) : Word := bars a ++ false :: bars b
def double (a b c : Nat) : Word := bars a ++ false :: single b c
def block (x : Nat) (w : Word) := (spin x w).bind (tick false)
end Roots
namespace Roots
def Near (c : Nat) (p : List Nat) : Prop :=
  p.length = c ∧ clip p = p ∧ 1 < runMult p ∧ holes p + 1 = c/2
def NearTest (c : Nat) (f : Nat → Bool) (p : List Nat) :=
  Near c p ∧ f (runMult p) = true
def familyA (k i : Nat) := (i+1) :: 0 :: k :: top (2*k)
def familyB (k i : Nat) := 0 :: (k-i) :: i :: top (2*k)
end Roots
namespace Roots
abbrev RunsPair := List Nat × List Nat
def fits (p q : List Nat) (n : Nat) (z : RunsPair) : Prop :=
  clip z.1 = p ∧ clip z.2 = q ∧ z.1.sum + z.2.sum ≤ p.sum + q.sum + n
def extendPair (x : Nat) (z : RunsPair) : RunsPair := (x :: z.1, z.2)
end Roots
namespace Roots
def distinct (N : Nat) (g : Map) : Prop := ∃ f, Root N g f
def uniqueRoot (N : Nat) (g : Map) : Prop :=
  ∃ f, Root N g f ∧ ∀ y, Root N g y → y = f
def sideDistinct (mult : Nat → Map → Nat) (m : Nat) (u : Map) : Prop :=
  Side m u ∧ 0 < mult m u
def sideUnique (mult : Nat → Map → Nat) (m : Nat) (u : Map) : Prop :=
  Side m u ∧ mult m u = 1
variable {mult : Nat → Map → Nat}
  (sm : ∀ {m : Nat} {g : Map}, Side m g → Size (SR m g) (mult m g))
def exactRoots (N k : Nat) (g : Map) : Prop := Size (Root N g) k
def sideExact (mult : Nat → Map → Nat) (m i : Nat) (u : Map) : Prop :=
  Side m u ∧ mult m u = i
def pairTarget (mult : Nat → Map → Nat) (N i j : Nat) (g : Map) : Prop :=
  ∃ l r u v, l + r ≤ N ∧ sideExact mult l i u ∧ sideExact mult r j v ∧ g = join N l r u v
def exactCensus (N k : Nat) (a : Nat → Nat → Nat) : Nat :=
  ((List.range k).map fun d =>
    if d + 1 ∣ k then crossSum N (fun m => a m (d + 1)) (fun m => a m (k / (d + 1)))
    else 0).sum
end Roots
namespace Roots
def ramp (c t : Nat) : Map := fun i => min (i-c) t
def rises : Nat → List Bool → Prop
  | 0, _ => True
  | _+1, [] => True
  | _+1, false :: _ => False
  | t+1, true :: w => rises t w
def rampCount (c t : Nat) : Nat :=
  if 2*t ≤ c then D (c-2*t) else if c%2 = 0 then 1 else 0
def gapTarget (m : Nat) : Map := fun i => if i < m then 0 else 1
end Roots
namespace Roots
def distinctCount (N : Nat) := convolution N (sideCount (fun k => decide (0 < k)))
def uniqueCount (N : Nat) := convolution N (sideCount (fun k => decide (k = 1)))
def distribution (N k : Nat) :=
  exactCensus N k (fun m i => sideCount (fun t => decide (t = i)) m)
variable {N m k a b l r : Nat} {u v g : Map}
def defect (N : Nat) (g : Map) := g 0 + (N - g N)
end Roots
namespace Roots
def Full (a b t : Nat) (test : Nat → Bool) (g : Map) : Prop :=
  Path (a+b+t) g ∧ g 0 = a ∧ g (a+b+t) = a+t ∧
  ∃ k, Size (Root (a+b+t) g) k ∧ test k = true
def Raw (a b t : Nat) (test : Nat → Bool) (z : List Nat × List Nat) : Prop :=
  z.1.length = a ∧ z.2.length = b ∧ z.1.sum + z.2.sum ≤ t ∧
  test (runMult z.1 * runMult z.2) = true
def assemble (a b t : Nat) (z : List Nat × List Nat) : Map :=
  join (a+b+t) (a+z.1.sum) (b+z.2.sum) (fromRuns z.1) (fromRuns z.2)
end Roots
namespace Roots
abbrev Pair := List Nat × List Nat
def pool (a b : Nat) :=
  (patterns a).flatMap fun p => (patterns b).map (Prod.mk p)
def pairs (a b : Nat) (test : Nat → Bool) :=
  (pool a b).filter fun z => test (runMult z.1 * runMult z.2)
def deg (z : Pair) := holes z.1 + holes z.2
def baseSum (z : Pair) := z.1.sum + z.2.sum
def fullCount (a b : Nat) (test : Nat → Bool) (t : Nat) :=
  ((pairs a b test).map fun z => shifted (deg z + 1) (baseSum z) t).sum
end Roots
namespace Roots
def positiveCount (a b : Nat) := fullCount a b (fun k => decide (0 < k))
def multiCount (a b : Nat) := fullCount a b (fun k => decide (1 < k))
end Roots
namespace Roots
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binomial n k + binomial n (k+1)
end Roots
namespace Roots
def beta (c : Nat) (f : Nat → Bool) :=
  if c < 2 then 0 else if c%2 = 0 then (if f 2 then 1 else 0)
  else (if f 3 then 1 else 0) + (if f 2 then c-3 else 0)
def correction (a b : Nat) (f : Nat → Bool) :=
  beta a f * alpha b + alpha a * beta b f
end Roots
namespace Roots
def exampleEight (j : Nat) : Map :=
  fun i => if i < 3 then 0 else if i < j then 1 else 2
def flipEight : Map
  | 1 => 2
  | 2 => 1
  | 3 => 6
  | 6 => 3
  | 4 => 7
  | 7 => 4
  | i => i
end Roots
namespace Roots
abbrev zeros (j : Nat) : Word := List.replicate j false
def readQ : Word → Word → Bool
  | [], w => w.isEmpty
  | _ :: _, [] => false
  | z :: r, false :: w => !z && readQ r w
  | z :: r, true :: w => readQ r (w ++ [z])
end Roots
namespace Roots
def Remainder (n j : Nat) (z v : Word) :=
  cost v = n ∧ ∃ p q : Word, v = p ++ q ∧ p.length = j ∧
    readQ z (q ++ zeros (ones p) ++ [true]) = true
end Roots
namespace Roots
def SharpWord (n : Nat) (w : Word) : Prop :=
  ∃ j r : Nat, j ≤ (n+1)/2 ∧ (r=0 ∨ n-j ≤ 1) ∧
    w = zeros j ++ true :: (zeros (n-j) ++ (bars r ++ zeros 2))
end Roots
namespace Roots
def sample (m : Nat) :=
  (sideCount (fun k => decide (0 < k)) m,
   sideCount (fun k => decide (k = 1)) m)
def exampleTarget : Map := fun i => if i < 4 then 0 else 1
end Roots

/- Roots.Basic -/
namespace Roots
variable {N : Nat} {f : Map}
theorem Path.diff (p : Path N f) {i j : Nat} (h : i ≤ j) :
    f i ≤ f j ∧ f j + i ≤ f i + j := by
  induction h with
  | refl => omega
  | @step j hj ih => have := p.step j; simp only [Nat.succ_eq_add_one]; omega
theorem Path.square (p : Path N f) : Path N (sq f) := by
  refine ⟨fun i => p.bound _, fun i => ?_, fun i h => ?_⟩
  · have hs := p.step i
    have := p.diff hs.1
    unfold sq
    omega
  · simp only [sq, p.stop i h]
theorem Path.fixed_sq (p : Path N f) (i : Nat) : sq f i = i ↔ f i = i := by
  unfold sq
  constructor
  · intro h
    rcases Nat.le_total i (f i) with le | le
    · have := p.diff le; omega
    · have := p.diff le; omega
  · intro h; rw [h, h]
end Roots

/- Roots.Closure -/
namespace Roots
theorem Path.comp {N : Nat} {f g : Map} (p : Path N f) (q : Path N g) :
    Path N (f ∘ g) := by
  refine ⟨fun i => p.bound _, fun i => ?_, fun i h => ?_⟩
  · have hs := q.step i
    have := p.diff hs.1
    simp only [Function.comp_apply]
    omega
  · simp only [Function.comp_apply, q.stop i h]
end Roots

/- Roots.Tiles -/
namespace Roots
theorem cost_false (w : List Bool) : cost (false :: w) = cost w + 1 := by
  simp [cost, ones, Nat.add_right_comm]
theorem cost_true (w : List Bool) : cost (true :: w) = cost w + 2 := by
  simp [cost, ones]
  omega
theorem cost_zero_iff (w : List Bool) : cost w = 0 ↔ w = [] := by
  cases w <;> simp [cost, ones]
theorem nodup_prepend (b : Bool) {ws : List (List Bool)} (h : ws.Nodup) :
    (ws.map (b :: ·)).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun hne e => hne (List.cons.inj e).2) h
theorem tiles_lists (n : Nat) : Lists (fun w => cost w = n) (tiles n) := by
  induction n using D.induct with
  | case1 => simp [Lists, tiles, cost_zero_iff]
  | case2 =>
    refine ⟨by simp [tiles], fun w => ?_⟩
    match w with
    | [] => simp [tiles, cost, ones]
    | false :: w => simp [tiles, cost_false, cost_zero_iff]
    | true :: w => simp [tiles, cost_true]
  | case3 n ih₁ ih₀ =>
    rw [tiles]
    constructor
    · refine List.nodup_append.mpr ⟨nodup_prepend _ ih₁.1, nodup_prepend _ ih₀.1, ?_⟩
      intro a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      simp
    · intro w
      match w with
      | [] => simp [cost, ones]
      | false :: w => simp [List.mem_map, cost_false, ih₁.2]
      | true :: w => simp [List.mem_map, cost_true, ih₀.2]
theorem tiles_length (n : Nat) : (tiles n).length = D n := by
  induction n using D.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih₁ ih₀ => rw [tiles, List.length_append, List.length_map, List.length_map, ih₁, ih₀, D]
theorem D_pos (n : Nat) : 0 < D n := by
  induction n using D.induct with
  | case1 => decide
  | case2 => decide
  | case3 n ih₁ _ => rw [D]; omega
theorem D_step (n : Nat) : D n ≤ D (n+1) := by
  cases n with
  | zero => decide
  | succ n => exact Nat.le_add_right _ _
theorem D_lt {a b : Nat} (h : a < b) (hb : 2 ≤ b) : D a < D b := by
  have mono : ∀ i j : Nat, i ≤ j → D i ≤ D j := by
    intro i j hij
    induction hij with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (D_step j)
  match b with
  | 0 | 1 => omega
  | n+2 =>
    have := mono a (n+1) (by omega)
    rw [D.eq_3]
    have := D_pos n
    omega
theorem D_mul_strict (a b : Nat) :
    D (a+1) * D (b+1) < D (a+1+(b+1)) := by
  induction b using D.induct with
  | case1 =>
    rw [show D (0+1) = 1 from rfl, Nat.mul_one]
    exact D_lt (by omega) (by omega)
  | case2 =>
    rw [show D (1+1) = 1+1 from rfl, Nat.mul_add, Nat.mul_one, D.eq_3 (a+1)]
    have := D_lt (a := a+1) (b := a+1+1) (by omega) (by omega)
    omega
  | case3 b ih₁ ih₀ =>
    change _ < D (a+1+(b+1)+2)
    rw [D.eq_3 (b+1), Nat.mul_add, D.eq_3 (a+1+(b+1))]
    exact Nat.add_lt_add ih₁ ih₀
theorem D_mul (a b : Nat) : D a * D b ≤ D (a+b) := by
  match a, b with
  | 0, b => simp [D]
  | a, 0 => simp [D]
  | a+1, b+1 => exact Nat.le_of_lt (D_mul_strict a b)
theorem D_mul_eq (a b : Nat) : D a * D b = D (a+b) ↔ a=0 ∨ b=0 := by
  match a, b with
  | 0, b => simp [D]
  | a, 0 => simp [D]
  | a+1, b+1 => simp [Nat.ne_of_lt (D_mul_strict a b)]
end Roots

/- Roots.Queue -/
namespace Roots
end Roots

/- Roots.Runs -/
namespace Roots
end Roots

/- Roots.Clip -/
namespace Roots
theorem clip_length (xs : List Nat) : (clip xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [clip, ih]
theorem clip_valid {xs : List Nat} (h : Valid xs) : Valid (clip xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [Valid] at h
    rw [clip, Valid, clip_length]
    exact ⟨h.1.imp_right (by omega), ih h.2⟩
theorem holes_le {xs : List Nat} (h : Valid xs) : holes xs ≤ xs.length / 2 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [Valid] at h
    have := ih h.2
    rw [holes, List.length_cons]
    split <;> omega
theorem first_flat (w : List Bool) :
    (∃ k, w = List.replicate k true) ∨
    (∃ k u, w = List.replicate k true ++ false :: u) := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons a w ih =>
    cases a with
    | false => exact .inr ⟨0, w, rfl⟩
    | true =>
      rcases ih with ⟨k, rfl⟩ | ⟨k, u, rfl⟩
      · exact .inl ⟨k+1, List.replicate_succ.symm⟩
      · exact .inr ⟨k+1, u, by rw [List.replicate_succ, List.cons_append]⟩
theorem cost_initial (k : Nat) (w : List Bool) :
    cost (List.replicate k true ++ w) = 2*k + cost w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, cost_true, ih]
    omega
theorem spin_pure (k x : Nat) :
    spin x (List.replicate (k+1) true) = some (List.replicate (k+1) true) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [spin, List.replicate_succ, tick, Option.bind_some, ← List.replicate_succ',
      ← List.replicate_succ]
    exact ih
theorem spin_fails {k x : Nat} (h : k < x) (u : List Bool) :
    spin x (List.replicate k true ++ false :: u) = none := by
  induction k generalizing x u with
  | zero =>
    cases x with
    | zero => omega
    | succ x => rfl
  | succ k ih =>
    cases x with
    | zero => omega
    | succ x =>
      rw [List.replicate_succ, List.cons_append, spin, tick, Option.bind_some,
        List.append_assoc, List.cons_append]
      exact ih (by omega) _
theorem spin_at_cap {w : List Bool} {c : Nat} (hw : cost w = c) (hc : 0 < c)
    (x : Nat) :
    spin x w = spin (min x (cap c)) w ∧
    (spin x w ≠ none → c%2 = 0 ∨ x < cap c) := by
  rcases first_flat w with ⟨k, rfl⟩ | ⟨k, u, rfl⟩
  · have hv := cost_initial k []
    rw [List.append_nil, hw, show cost [] = 0 from rfl] at hv
    cases k with
    | zero => omega
    | succ k =>
      rw [spin_pure, spin_pure]
      exact ⟨rfl, fun _ => .inl (by omega)⟩
  · rw [cost_initial, cost_false] at hw
    by_cases hx : x < cap c
    · rw [Nat.min_eq_left (Nat.le_of_lt hx)]
      exact ⟨rfl, fun _ => .inr hx⟩
    · have hk : k < cap c := by unfold cap; omega
      have hlt : k < x := by omega
      rw [Nat.min_eq_right (by omega), spin_fails hlt, spin_fails hk]
      simp
theorem spin_charge {x : Nat} {w v : List Bool} (h : spin x w = some v) :
    cost v = cost w := by
  induction x generalizing w with
  | zero => exact congrArg cost (Option.some.inj h).symm
  | succ x ih =>
    match w with
    | [] => simp [spin, tick] at h
    | false :: w => simp [spin, tick] at h
    | true :: w =>
      rw [spin, tick, Option.bind_some] at h
      rw [ih h, cost_true]
      simp [cost, ones, List.count_append]
      omega
theorem flat_charge {v u : List Bool} (h : tick false v = some u) :
    cost u + 1 = cost v := by
  match v with
  | [] => simp [tick] at h
  | false :: w =>
    rw [tick] at h
    rw [← Option.some.inj h, cost_false]
  | true :: w =>
    rw [tick] at h
    rw [← Option.some.inj h, cost_true]
    simp [cost, ones, List.count_append]
    omega
theorem scan_clip_valid (xs : List Nat) (w : List Bool) (hw : cost w = xs.length) :
    scan xs w = scan (clip xs) w ∧ (scan xs w = true → Valid xs) := by
  induction xs generalizing w with
  | nil => exact ⟨rfl, fun _ => trivial⟩
  | cons x xs ih =>
    rw [List.length_cons] at hw
    obtain ⟨same, ok⟩ := spin_at_cap hw (by omega) x
    rw [scan, clip, scan, ← same, Valid]
    cases h : spin x w with
    | none => simp
    | some v =>
      have first := ok (by rw [h]; simp)
      rw [Option.bind_some]
      cases ht : tick false v with
      | none => simp
      | some u =>
        have := spin_charge h
        have := flat_charge ht
        obtain ⟨eq, rest⟩ := ih u (by omega)
        exact ⟨eq, fun ha => ⟨first, rest ha⟩⟩
theorem runMult_clip (xs : List Nat) : runMult xs = runMult (clip xs) := by
  unfold runMult
  rw [clip_length]
  apply congrArg List.length
  apply List.filter_congr
  exact fun w hw => (scan_clip_valid xs w (((tiles_lists _).2 w).mp hw)).1
theorem runMult_valid {xs : List Nat} (h : 0 < runMult xs) : Valid xs := by
  obtain ⟨w, hw⟩ := List.length_pos_iff_exists_mem.mp h
  obtain ⟨ht, ha⟩ := List.mem_filter.mp hw
  exact (scan_clip_valid xs w (((tiles_lists _).2 w).mp ht)).2 ha
end Roots

/- Roots.Differences -/
namespace Roots
theorem diffs_move (k : Nat) {f g : Nat → Int} {m n : Nat}
    (e : ∀ i, f (m+i) = g (n+i)) : diffs k f m = diffs k g n := by
  induction k generalizing f g with
  | zero => exact e 0
  | succ k ih =>
    apply ih (f := delta f) (g := delta g)
    intro i
    unfold delta
    rw [Nat.add_assoc, Nat.add_assoc n, e (i+1), e i]
theorem diffs_zero (k n : Nat) : diffs k (fun _ => 0) n = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hz : delta (fun _ => 0) = fun _ => 0 := by funext i; rfl
    rw [diffs, hz, ih]
theorem diffs_add (k : Nat) (f g : Nat → Int) (n : Nat) :
    diffs k (fun i => f i + g i) n = diffs k f n + diffs k g n := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have ha : delta (fun i => f i + g i) = fun i => delta f i + delta g i := by
      funext i
      simp only [delta]
      omega
    rw [diffs, ha, ih]
    rfl
theorem ways_vanish (ways : Nat → Nat → Nat)
    (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0)
    (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum)
    {h k n : Nat} (hh : h ≤ k) (hn : 0 < n) :
    diffs k (fun i => (ways h i : Int)) n = 0 := by
  have base {n : Nat} (hn : 0 < n) (j : Nat) : diffs j (fun i => (ways 0 i : Int)) n = 0 := by
    refine (diffs_move j (g := fun _ => 0) (n := n) ?_).trans (diffs_zero j n)
    intro i
    simp only [h0, ite_eq_right (show n+i ≠ 0 by omega), Int.ofNat_zero]
  induction k generalizing h n with
  | zero =>
    obtain rfl : h = 0 := by omega
    exact base hn 0
  | succ k ih =>
    cases h with
    | zero => exact base hn _
    | succ h =>
      rw [diffs]
      have e (i : Nat) :
          delta (fun j => (ways (h+1) j : Int)) (n+i) = (ways h ((n+1)+i) : Int) := by
        simp only [delta, hs]
        rw [List.range_succ, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton, show n+1+i = n+i+1 by omega]
        omega
      rw [diffs_move k (g := fun j => (ways h j : Int)) (n := n+1) e]
      apply ih (by omega) (by omega)
theorem poly_shifted (ways : Nat → Nat → Nat)
    (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0)
    (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum)
    {h s d b : Nat} (hh : h ≤ d+1) (hb : s < b) :
    Poly d b (fun t => if s ≤ t then ways h (t-s) else 0) := by
  intro n hn
  refine (diffs_move (d+1) (g := fun i => (ways h i : Int)) (n := n-s) ?_).trans
    (ways_vanish ways h0 hs hh (by omega))
  intro i
  simp only [ite_eq_left (show s ≤ n+i by omega), show n+i-s = n-s+i by omega]
theorem poly_sum {α : Type} (xs : List α) (a : α → Nat → Nat) {d b : Nat}
    (p : ∀ i, i ∈ xs → Poly d b (a i)) :
    Poly d b (fun t => (xs.map (fun i => a i t)).sum) := by
  induction xs with
  | nil =>
    intro n _
    simp only [List.map_nil, List.sum_nil, Int.ofNat_zero]
    exact diffs_zero _ _
  | cons x xs ih =>
    intro n hn
    have hx := p x (by simp) n hn
    have ht := ih (fun i hi => p i (List.mem_cons_of_mem x hi)) n hn
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    rw [diffs_add, hx, ht, Int.add_zero]
theorem ways_leading (ways : Nat → Nat → Nat)
    (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0)
    (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum)
    {h d : Nat} (hh : h ≤ d) (n : Nat) :
    diffs d (fun i => (ways (h+1) i : Int)) n = if h = d then 1 else 0 := by
  induction d generalizing h n with
  | zero =>
    obtain rfl : h = 0 := by omega
    have w (m : Nat) : ways 1 m = 1 := by
      rw [hs 0]
      induction m with
      | zero => simp [h0]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, h0, ih]
        simp
    simp [diffs, w]
  | succ d ih =>
    rw [diffs]
    have e (i : Nat) :
        delta (fun j => (ways (h+1) j : Int)) (n+i) = (ways h ((n+1)+i) : Int) := by
      simp only [delta, hs]
      rw [List.range_succ, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, show n+1+i = n+i+1 by omega]
      omega
    rw [diffs_move d (g := fun j => (ways h j : Int)) (n := n+1) e]
    cases h with
    | zero =>
      rw [ways_vanish ways h0 hs (Nat.zero_le _) (by omega)]
      simp
    | succ h =>
      simp only [ih (show h ≤ d by omega), Nat.add_right_cancel_iff]
theorem leading_count {α : Type} (xs : List α) (h s : α → Nat) {d b : Nat}
    (bd : ∀ i, i ∈ xs → h i ≤ d ∧ s i ≤ b)
    (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0)
    (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum)
    (n : Nat) (hn : b ≤ n) :
    diffs d (fun t =>
      (((xs.map (fun i => if s i ≤ t then ways (h i + 1) (t-s i) else 0)).sum : Nat) : Int)) n =
    ((xs.filter (fun i => h i == d)).length : Int) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Int.ofNat_zero]
    exact diffs_zero _ _
  | cons x xs ih =>
    obtain ⟨hx, bx⟩ := bd x (by simp)
    have hd : diffs d (fun i => ((if s x ≤ i then ways (h x+1) (i-s x) else 0 : Nat) : Int)) n =
        if h x = d then 1 else 0 := by
      refine (diffs_move d (g := fun j => (ways (h x+1) j : Int)) (n := n-s x) ?_).trans
        (ways_leading ways h0 hs hx _)
      intro i
      simp only [ite_eq_left (show s x ≤ n+i by omega), show n+i-s x = n-s x+i by omega]
    have ht := ih (fun i hi => bd i (List.mem_cons_of_mem x hi))
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    rw [diffs_add, hd, ht, List.filter_cons]
    by_cases e : h x = d
    · simp [e, Int.add_comm]
    · simp [e]
theorem leading_sum {α : Type} (xs : List α) (h s : α → Nat) {d b : Nat}
    (bd : ∀ i, i ∈ xs → h i ≤ d ∧ s i ≤ b)
    (top : ∃ i, i ∈ xs ∧ h i = d)
    (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0)
    (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum)
    (n : Nat) (hn : b ≤ n) :
    0 < diffs d (fun t =>
      (((xs.map (fun i => if s i ≤ t then ways (h i + 1) (t-s i) else 0)).sum : Nat) : Int)) n := by
  rw [leading_count xs h s bd ways h0 hs n hn]
  have pos : 0 < (xs.filter (fun i => h i == d)).length := by
    simpa only [List.length_pos_iff_exists_mem, List.mem_filter, beq_iff_eq] using top
  omega
theorem strengthened_poly_sum {α : Type} (xs : List α) (h s : α → Nat) {d b : Nat}
    (bd : ∀ i, i ∈ xs → h i ≤ d ∧ s i ≤ b)
    (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0)
    (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) :
    Poly d b (fun t => (xs.map (fun i => if s i ≤ t then ways (h i+1) (t-s i) else 0)).sum) := by
  intro n hn
  have bd' : ∀ i, i ∈ xs → h i ≤ d+1 ∧ s i ≤ b := by
    intro i hi
    have := bd i hi
    omega
  rw [leading_count xs h s bd' ways h0 hs n hn]
  have e : (xs.filter (fun i => h i == d+1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp [show h i ≠ d+1 by have := bd i hi; omega]
  simp [e]
end Roots

/- Roots.Count -/
namespace Roots
variable {α β : Type}
theorem Size.map {p : α → Prop} {q : β → Prop} {k : Nat}
    (h : Size p k) (f : α → β)
    (inj : ∀ x y, p x → p y → f x = f y → x = y)
    (iff : ∀ y, q y ↔ ∃ x, p x ∧ f x = y) : Size q k := by
  obtain ⟨xs, ⟨nd, mem⟩, len⟩ := h
  refine ⟨xs.map f, ⟨?_, ?_⟩, (List.length_map f).trans len⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    exact fun {x y} hx hy ne eq => ne (inj x y ((mem x).mp hx) ((mem y).mp hy) eq)
  · intro y
    simp only [List.mem_map, iff y, mem]
theorem length_rows (xs : List α) (ys : List β) :
    (xs.flatMap (fun x => ys.map (Prod.mk x))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem Size.prod {p : α → Prop} {q : β → Prop} {s t : Nat}
    (hp : Size p s) (hq : Size q t) :
    Size (fun z : α × β => p z.1 ∧ q z.2) (s * t) := by
  obtain ⟨xs, ⟨nx, mx⟩, rfl⟩ := hp
  obtain ⟨ys, ⟨ny, my⟩, rfl⟩ := hq
  refine ⟨_, ⟨?_, ?_⟩, length_rows xs ys⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ny
      exact fun _ _ ne h => ne (congrArg Prod.snd h)
    · apply List.Pairwise.imp_of_mem _ nx
      intro x x' _ _ ne a ha b hb
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact fun h => ne (congrArg Prod.fst h)
  · rintro ⟨x, y⟩
    simp [List.mem_flatMap, mx, my]
theorem length_incl {xs ys : List α} (nd : xs.Nodup)
    (h : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h a (by simp))
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have sub : ∀ x, x ∈ xs → x ∈ s ++ t := by
      intro x hx
      have hx' := h x (List.mem_cons_of_mem a hx)
      have ne : x ≠ a := by rintro rfl; exact fresh hx
      simpa only [List.mem_append, List.mem_cons, ne, false_or] using hx'
    have le := ih tail sub
    simp only [List.length_append, List.length_cons] at le ⊢
    omega
variable {P Q : α → Prop} {k l : Nat}
theorem Size.le (h : Size P k) (h' : Size Q l) (sub : ∀ x, P x → Q x) : k ≤ l := by
  obtain ⟨xs, ⟨nd, mx⟩, rfl⟩ := h
  obtain ⟨ys, ⟨_, my⟩, rfl⟩ := h'
  exact length_incl nd fun x hx => (my x).mpr (sub x ((mx x).mp hx))
theorem Size.unique (h : Size P k) (h' : Size P l) : k = l :=
  Nat.le_antisymm (h.le h' fun _ => id) (h'.le h fun _ => id)
theorem Size.pos_iff (h : Size P k) : 0 < k ↔ ∃ x, P x := by
  obtain ⟨xs, ⟨_, mem⟩, rfl⟩ := h
  simp only [List.length_pos_iff_exists_mem, mem]
theorem Size.one_iff (h : Size P k) :
    k = 1 ↔ ∃ x, P x ∧ ∀ y, P y → y = x := by
  constructor
  · obtain ⟨xs, ⟨_, mem⟩, rfl⟩ := h
    intro h1
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
    exact ⟨x, (mem x).mp (by simp), fun y hy => List.mem_singleton.mp ((mem y).mpr hy)⟩
  · rintro ⟨x, hx, un⟩
    apply h.unique
    refine ⟨[x], ⟨by simp, fun y => ?_⟩, rfl⟩
    rw [List.mem_singleton]
    exact ⟨fun e => e.symm ▸ hx, un y⟩
theorem Size.disjoint_sum (h : Size P k) (h' : Size Q l)
    (sep : ∀ x, P x → Q x → False) : Size (fun x => P x ∨ Q x) (k + l) := by
  obtain ⟨xs, ⟨nx, mx⟩, rfl⟩ := h
  obtain ⟨ys, ⟨ny, my⟩, rfl⟩ := h'
  refine ⟨xs ++ ys, ⟨?_, ?_⟩, List.length_append⟩
  · refine List.nodup_append.mpr ⟨nx, ny, ?_⟩
    rintro x hx _ hy rfl
    exact sep x ((mx x).mp hx) ((my x).mp hy)
  · intro x
    simp only [List.mem_append, mx, my]
theorem Size.iff_of (h : Size P k) (e : ∀ x, Q x ↔ P x) : Size Q k := by
  obtain ⟨xs, ⟨nd, mem⟩, len⟩ := h
  exact ⟨xs, ⟨nd, fun x => (mem x).trans (e x).symm⟩, len⟩
theorem Size.indexed (n : Nat) (p : Nat → α → Prop) (a : Nat → Nat)
    (s : ∀ i, i < n → Size (p i) (a i))
    (u : ∀ i j, i < n → j < n → ∀ x, p i x → p j x → i = j) :
    Size (fun x => ∃ i, i < n ∧ p i x) ((List.range n).map a).sum := by
  induction n with
  | zero =>
    exact ⟨[], ⟨by simp, by simp⟩, by simp⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have prev := ih (fun i hi => s i (by omega))
      (fun i j hi hj => u i j (by omega) (by omega))
    have sep : ∀ x, (∃ i, i < n ∧ p i x) → p n x → False := by
      rintro x ⟨i, hi, pi⟩ pn
      have := u i n (by omega) (by omega) x pi pn
      omega
    apply (prev.disjoint_sum (s n (by omega)) sep).iff_of
    intro x
    constructor
    · rintro ⟨i, hi, pi⟩
      by_cases lt : i < n
      · exact .inl ⟨i, lt, pi⟩
      · have e : i = n := by omega
        exact .inr (e ▸ pi)
    · rintro (⟨i, hi, pi⟩ | pn)
      · exact ⟨i, by omega, pi⟩
      · exact ⟨n, by omega, pn⟩
theorem size_crossSum (N : Nat) (join : Nat → Nat → Nat → Map → Map → Map)
    (A C B : Nat → Map → Prop) (a b : Nat → Nat)
    (s : ∀ m, Size (A m) (a m)) (t : ∀ m, Size (C m) (b m))
    (equiv : ∀ g, B N g ↔ ∃ l r u v, l + r ≤ N ∧ A l u ∧ C r v ∧ g = join N l r u v)
    (inj : ∀ {l r u v l' r' u' v'}, l + r ≤ N → A l u → C r v →
      l' + r' ≤ N → A l' u' → C r' v' →
      join N l r u v = join N l' r' u' v' → l = l' ∧ r = r' ∧ u = u' ∧ v = v') :
    Size (B N) (crossSum N a b) := by
  let cell (l r : Nat) (g : Map) := ∃ u v, A l u ∧ C r v ∧ g = join N l r u v
  let row (l : Nat) (g : Map) := ∃ r, r < N - l + 1 ∧ cell l r g
  let total (l : Nat) := ((List.range (N - l + 1)).map fun r => a l * b r).sum
  have cells : ∀ l r, l + r ≤ N → Size (cell l r) (a l * b r) := by
    intro l r hlr
    apply ((s l).prod (t r)).map (fun z => join N l r z.1 z.2)
    · rintro ⟨u, v⟩ ⟨u', v'⟩ ⟨hu, hv⟩ ⟨hu', hv'⟩ he
      obtain ⟨_, _, eu, ev⟩ := inj hlr hu hv hlr hu' hv' he
      exact Prod.ext eu ev
    · intro g
      constructor
      · rintro ⟨u, v, hu, hv, e⟩
        exact ⟨(u, v), ⟨hu, hv⟩, e.symm⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, e⟩
        exact ⟨u, v, hu, hv, e.symm⟩
  have rows : ∀ l, l < N + 1 → Size (row l) (total l) := by
    intro l hl
    apply Size.indexed (N - l + 1) (cell l) (fun r => a l * b r)
      (fun r hr => cells l r (by omega))
    rintro i j hi hj g ⟨u, v, hu, hv, e⟩ ⟨u', v', hu', hv', e'⟩
    exact (inj (by omega) hu hv (by omega) hu' hv' (e.symm.trans e')).2.1
  have sep : ∀ i j, i < N + 1 → j < N + 1 → ∀ g, row i g → row j g → i = j := by
    rintro i j hi hj g ⟨r, hr, u, v, hu, hv, e⟩ ⟨r', hr', u', v', hu', hv', e'⟩
    exact (inj (by omega) hu hv (by omega) hu' hv' (e.symm.trans e')).1
  apply (Size.indexed (N + 1) row total rows sep).iff_of
  intro g
  rw [equiv]
  constructor
  · rintro ⟨l, r, u, v, hlr, hu, hv, e⟩
    exact ⟨l, by omega, r, by omega, u, v, hu, hv, e⟩
  · rintro ⟨l, hl, r, hr, u, v, hu, hv, e⟩
    exact ⟨l, r, u, v, by omega, hu, hv, e⟩
theorem size_convolution (N : Nat) (join : Nat → Nat → Nat → Map → Map → Map)
    (A B : Nat → Map → Prop) (a : Nat → Nat) (s : ∀ m, Size (A m) (a m))
    (equiv : ∀ g, B N g ↔ ∃ l r u v, l + r ≤ N ∧ A l u ∧ A r v ∧ g = join N l r u v)
    (inj : ∀ {l r u v l' r' u' v'}, l + r ≤ N → A l u → A r v →
      l' + r' ≤ N → A l' u' → A r' v' →
      join N l r u v = join N l' r' u' v' → l = l' ∧ r = r' ∧ u = u' ∧ v = v') :
    Size (B N) (convolution N a) :=
  size_crossSum N join A A B a a s s equiv inj
end Roots

/- Roots.Patterns -/
namespace Roots
theorem ways_zero (t : Nat) : ways 0 t = if t = 0 then 1 else 0 := by
  rw [ways]
theorem ways_succ (h t : Nat) :
    ways (h+1) t = ((List.range (t+1)).map (ways h)).sum := by
  rw [ways]
theorem clipped_length (xs : List Nat) : (clip xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [clip, List.length_cons, ih]
theorem clipped_sum_le (xs : List Nat) : (clip xs).sum ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [clip, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.min_le_left _ _) ih
theorem clip_cons_iff {x y : Nat} {p xs : List Nat} :
    clip (y :: xs) = x :: p ↔ min y (cap (p.length + 1)) = x ∧ clip xs = p := by
  rw [clip, List.cons.injEq]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨by rw [clipped_length]; exact h, rfl⟩
  · rintro ⟨h, rfl⟩
    rw [clipped_length] at h
    exact ⟨h, rfl⟩
theorem excess_fibre (p : List Nat) (hp : clip p = p) (n : Nat) :
    Size (fun xs : List Nat => clip xs = p ∧ xs.sum = p.sum + n) (ways (holes p) n) := by
  induction p generalizing n with
  | nil =>
    cases n with
    | zero =>
      refine ⟨[[]], ⟨by simp, ?_⟩, rfl⟩
      intro xs
      cases xs <;> simp [clip]
    | succ n =>
      refine ⟨[], ⟨by simp, ?_⟩, rfl⟩
      intro xs
      cases xs <;> simp [clip]
  | cons x p ih =>
    obtain ⟨hx, hp⟩ := clip_cons_iff.mp hp
    by_cases eq : x = cap (p.length + 1)
    · rw [holes, ite_eq_left eq, ways_succ]
      let cell (i : Nat) (ys : List Nat) :=
        ∃ xs : List Nat, (clip xs = p ∧ xs.sum = p.sum + i) ∧ (x + (n-i)) :: xs = ys
      have cnt : ∀ i, i < n+1 → Size (cell i) (ways (holes p) i) := by
        intro i _
        apply (ih hp i).map (List.cons (x + (n-i)))
        · exact fun _ _ _ _ e => (List.cons.inj e).2
        · exact fun _ => Iff.rfl
      have sep : ∀ i j, i < n+1 → j < n+1 → ∀ ys, cell i ys → cell j ys → i = j := by
        rintro i j _ _ ys ⟨xs, ⟨_, si⟩, rfl⟩ ⟨zs, ⟨_, sj⟩, e⟩
        have := (List.cons.inj e).2
        subst zs
        omega
      apply (Size.indexed (n+1) cell (ways (holes p)) cnt sep).iff_of
      intro ys
      constructor
      · rintro ⟨c, s⟩
        cases ys with
        | nil => simp [clip] at c
        | cons y xs =>
          obtain ⟨hy, hxs⟩ := clip_cons_iff.mp c
          have le := clipped_sum_le xs
          rw [hxs] at le
          simp only [List.sum_cons] at s
          exact ⟨xs.sum - p.sum, by omega, xs, ⟨hxs, by omega⟩, by congr 1; omega⟩
      · rintro ⟨i, hi, xs, ⟨c, s⟩, rfl⟩
        refine ⟨clip_cons_iff.mpr ⟨by omega, c⟩, ?_⟩
        simp only [List.sum_cons]
        omega
    · rw [holes, ite_eq_right eq, Nat.add_zero]
      apply (ih hp n).map (List.cons x)
      · exact fun _ _ _ _ e => (List.cons.inj e).2
      · intro ys
        constructor
        · rintro ⟨c, s⟩
          cases ys with
          | nil => simp [clip] at c
          | cons y xs =>
            obtain ⟨hy, hxs⟩ := clip_cons_iff.mp c
            simp only [List.sum_cons] at s
            exact ⟨xs, ⟨hxs, by omega⟩, by congr 1; omega⟩
        · rintro ⟨xs, ⟨c, s⟩, rfl⟩
          refine ⟨clip_cons_iff.mpr ⟨hx, c⟩, ?_⟩
          simp only [List.sum_cons, s, Nat.add_assoc]
theorem clip_fibre (p : List Nat) (hp : clip p = p) (t : Nat) :
    Size (fun xs : List Nat => clip xs = p ∧ xs.sum = t) (shifted (holes p) p.sum t) := by
  unfold shifted
  split
  · rename_i h
    have f := excess_fibre p hp (t - p.sum)
    rw [Nat.add_sub_of_le h] at f
    exact f
  · rename_i h
    refine ⟨[], ⟨by simp, ?_⟩, rfl⟩
    intro xs
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨c, s⟩
    have le := clipped_sum_le xs
    rw [c, s] at le
    exact h le
end Roots

/- Roots.Layers -/
namespace Roots
theorem grow_layer {m x : Nat} {f : Map} (p : Side m f) :
    Side (m+1+x) (grow m x f) := by
  obtain ⟨h, h0, lt⟩ := p
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
  · have := h.bound (min i m)
    unfold grow
    omega
  · have := h.diff (i := min i m) (j := min (i+1) m) (by omega)
    unfold grow
    omega
  · unfold grow
    rw [Nat.min_eq_right (show m ≤ i by omega), Nat.min_eq_right (show m ≤ m+1+x by omega)]
    omega
  · simp [grow, h0]
  · have hh : f (min i m) ≤ min i m := by
      by_cases hz : min i m = 0
      · simp [hz, h0]
      · have := lt (min i m) (by omega)
        omega
    unfold grow
    by_cases hl : i ≤ m
    · rw [Nat.min_eq_left hl]
      have := lt i hi
      omega
    · omega
theorem layer_runs (xs : List Nat) : layer xs.length xs.sum (fromRuns xs) := by
  induction xs with
  | nil =>
    exact ⟨⟨⟨fun _ => Nat.zero_le _, fun _ => ⟨Nat.le_refl _, Nat.zero_le _⟩,
      fun _ _ => rfl⟩, rfl, fun _ h => h⟩, rfl⟩
  | cons x xs ih =>
    simp only [layer, fromRuns, List.length_cons, List.sum_cons]
    rw [show xs.length + 1 + (x + xs.sum) = xs.length + xs.sum + 1 + x by omega]
    refine ⟨grow_layer ih.1, ?_⟩
    unfold grow
    rw [Nat.min_eq_right (show xs.length+xs.sum ≤ xs.length+xs.sum+1+x by omega), ih.2]
    omega
theorem grow_flat (m x : Nat) (f : Map) :
    grow m x f m = grow m x f (m+1) := by
  simp [grow]
theorem grow_rise {m x i : Nat} (f : Map) (hl : m < i) (hr : i < m+1+x) :
    grow m x f i < grow m x f (i+1) := by
  unfold grow
  rw [Nat.min_eq_right (show m ≤ i by omega), Nat.min_eq_right (show m ≤ i+1 by omega)]
  omega
theorem grow_inj {m n x y : Nat} {f g : Map}
    (hf : Side m f) (hg : Side n g) (hl : m+1+x = n+1+y)
    (he : grow m x f = grow n y g) : m = n ∧ x = y ∧ f = g := by
  have mn : m = n := by
    by_cases a : m < n
    · have hr := grow_rise (x := x) f a (by omega)
      rw [he, grow_flat] at hr
      omega
    by_cases b : n < m
    · have hr := grow_rise (x := y) g b (by omega)
      rw [← he, grow_flat] at hr
      omega
    omega
  subst n
  refine ⟨rfl, by omega, ?_⟩
  funext i
  have eq := congrFun he (min i m)
  simp only [grow, show min (min i m) m = min i m by omega,
    show min i m - (m+1) = 0 by omega, Nat.min_zero, Nat.add_zero] at eq
  rcases Nat.le_total i m with a|a
  · simpa [Nat.min_eq_left a] using eq
  · rw [hf.1.stop _ a, hg.1.stop _ a]
    simpa [Nat.min_eq_right a] using eq
theorem runs_inj {xs ys : List Nat} (hl : xs.length = ys.length)
    (hs : xs.sum = ys.sum) (he : fromRuns xs = fromRuns ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, List.sum_cons] at hl hs
      simp only [fromRuns] at he
      obtain ⟨_, eq, ht⟩ := grow_inj (layer_runs xs).1 (layer_runs ys).1 (by omega) he
      rw [eq, ih (by omega) (by omega) ht]
theorem last_flat {n : Nat} {g : Map} (hg : Side n g) (k : Nat) (hk : 0 < k) :
    ∃ i, i < k ∧ g i = g (i+1) ∧ g k + i + 1 = g i + k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hs := hg.1.step k
    by_cases h : g k = g (k+1)
    · exact ⟨k, by omega, h, by omega⟩
    have hp : 0 < k := by
      have := hg.2.2 (k+1) (by omega)
      omega
    obtain ⟨i, hi, hf, he⟩ := ih hp
    exact ⟨i, by omega, hf, by omega⟩
theorem trunc_side {n : Nat} {g : Map} (h : Side n g) (m : Nat) :
    Side m (fun i => g (min i m)) := by
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩
  · have := h.1.diff (i := 0) (j := min i m) (by omega)
    have := h.2.1
    omega
  · have := h.1.diff (i := min i m) (j := min (i+1) m) (by omega)
    omega
  · simp [Nat.min_eq_right hi]
  · simp [h.2.1]
  · change g (min i m) < i
    by_cases hz : min i m = 0
    · simpa [hz, h.2.1] using hi
    · have := h.2.2 (min i m) (by omega)
      omega
theorem runs_onto {c t : Nat} {g : Map} (h : layer c t g) :
    ∃ xs : List Nat, xs.length = c ∧ xs.sum = t ∧ fromRuns xs = g := by
  induction c generalizing t g with
  | zero =>
    have ht : t = 0 := by
      by_cases hp : t = 0
      · exact hp
      have := h.1.2.2 (0+t) (by omega)
      have := h.2
      omega
    subst t
    refine ⟨[], rfl, rfl, ?_⟩
    funext i
    exact ((h.1.1.stop i (Nat.zero_le _)).trans h.2).symm
  | succ c ih =>
    let n := c+1+t
    have hn : g n = t := h.2
    obtain ⟨m, hm, hf, he⟩ := last_flat h.1 n (by unfold n; omega)
    have hm' : c + g m = m := by unfold n at *; omega
    let f : Map := fun i => g (min i m)
    have pf : layer c (g m) f := by
      unfold layer
      rw [hm']
      exact ⟨trunc_side h.1 m, by simp [f]⟩
    obtain ⟨xs, hl, hs, hF⟩ := ih pf
    refine ⟨(n-(m+1)) :: xs, by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons, hs]
      omega
    · rw [fromRuns, hl, hs, hm', hF]
      funext i
      unfold grow f
      by_cases a : i ≤ m
      · simp [Nat.min_eq_left a, show i - (m+1) = 0 by omega]
      rw [Nat.min_eq_right (show m ≤ i by omega), Nat.min_self]
      by_cases b : i ≤ n
      · have := h.1.1.diff (i := m+1) (j := i) (by omega)
        have := h.1.1.diff b
        omega
      · have hh : g i = g n := h.1.1.stop i (show n ≤ i by omega)
        omega
theorem tick_accept (f : Map) (n : Nat) (w : List Bool) :
    accept f (n+1) w = (tick (edge f n) w).elim false (accept f n) := by
  match w with
  | [] => rfl
  | false :: w => cases h : edge f n <;> simp [accept, h, tick]
  | true :: w => rfl
theorem accept_prefix (f : Map) (m x n : Nat) (hn : n ≤ m) :
    accept (grow m x f) n = accept f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : edge (grow m x f) n = edge f n := by
      simp [edge, grow, Nat.min_eq_left hn, Nat.min_eq_left (show n ≤ m by omega),
        show n - (m+1) = 0 by omega, show n+1 - (m+1) = 0 by omega]
    funext w
    rw [tick_accept, eq, ih (by omega), tick_accept]
theorem accept_grow (f : Map) (m x n : Nat) (hn : n ≤ x) (w : List Bool) :
    accept (grow m x f) (m+1+n) w =
    ((spin n w).bind (tick false)).elim false (accept f m) := by
  induction n generalizing w with
  | zero =>
    have eq : edge (grow m x f) m = false := by
      simp [edge, grow_flat]
    rw [Nat.add_zero, tick_accept, eq, accept_prefix f m x m (by omega)]
    rfl
  | succ n ih =>
    have eq : edge (grow m x f) (m+1+n) = true := by
      exact decide_eq_true (grow_rise f (by omega) (by omega))
    rw [show m+1+n.succ = m+1+n+1 by omega, tick_accept, eq, spin]
    cases hic : tick true w with
    | none => rfl
    | some z => exact ih (by omega) z
theorem runs_scan (xs : List Nat) :
    accept (fromRuns xs) (xs.length+xs.sum) = scan xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, fromRuns]
    rw [show xs.length + 1 + (x + xs.sum) = xs.length+xs.sum+1+x by omega]
    funext w
    rw [accept_grow _ _ _ _ (by omega), ih, scan]
    cases (spin x w).bind (tick false) <;> rfl
theorem runs_mult (xs : List Nat) :
    mult (xs.length + xs.sum) (fromRuns xs) = runMult xs := by
  simp only [mult, good, (layer_runs xs).2, Nat.add_sub_cancel, runs_scan, runMult]
end Roots

/- Roots.Split -/
namespace Roots
variable {N l r l' r' : Nat} {u v u' v' g : Map}
theorem join_mid (_h : l+r ≤ N) (u v : Map) {i : Nat} (hl : l ≤ i) (hr : i ≤ N-r) :
    join N l r u v i = i := by
  simp [join, Nat.not_lt.mpr hl, hr]
theorem join_left (h : l+r ≤ N) (hu : u 0 = 0) (v : Map) {i : Nat} (hi : i ≤ l) :
    join N l r u v i = l - u (l-i) := by
  rcases Nat.eq_or_lt_of_le hi with e | lt
  · subst i
    rw [join_mid h _ _ (by omega) (by omega), Nat.sub_self, hu, Nat.sub_zero]
  · simp [join, lt]
theorem join_right (h : l+r ≤ N) (u : Map) (hv : v 0 = 0) {i : Nat} (hi : N-r ≤ i) :
    join N l r u v i = N-r + v (i - (N-r)) := by
  rcases Nat.eq_or_lt_of_le hi with e | lt
  · subst i
    rw [join_mid h _ _ (by omega) (by omega), Nat.sub_self, hv, Nat.add_zero]
  · simp [join, show ¬i < l by omega, Nat.not_le.mpr lt]
theorem join_path (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) :
    Path N (join N l r u v) := by
  have left := @join_left N l r u h hu.2.1 v
  have right := @join_right N l r v h u hv.2.1
  constructor
  · intro i
    by_cases hi : i ≤ l
    · rw [left hi]; omega
    by_cases hi' : N-r ≤ i
    · rw [right hi']; have := hv.1.bound (i-(N-r)); omega
    rw [join_mid h _ _ (by omega) (by omega)]
    omega
  · intro i
    by_cases hi : i < l
    · rw [left (show i ≤ l by omega), left (show i+1 ≤ l by omega)]
      have := hu.1.diff (show l-(i+1) ≤ l-i by omega)
      omega
    by_cases hi' : N-r ≤ i
    · rw [right hi', right (show N-r ≤ i+1 by omega)]
      have := hv.1.diff (show i-(N-r) ≤ i+1-(N-r) by omega)
      omega
    rw [join_mid h _ _ (show l ≤ i by omega) (by omega),
        join_mid h _ _ (show l ≤ i+1 by omega) (by omega)]
    omega
  · intro i hi
    rw [right (show N-r ≤ i by omega), right (show N-r ≤ N by omega),
        hv.1.stop _ (show r ≤ i-(N-r) by omega), hv.1.stop _ (show r ≤ N-(N-r) by omega)]
theorem join_sq (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) :
    sq (join N l r u v) = join N l r (sq u) (sq v) := by
  funext i
  have h0 : sq u 0 = 0 := by simp [sq, hu.2.1]
  have h1 : sq v 0 = 0 := by simp [sq, hv.2.1]
  change join N l r u v (join N l r u v i) = _
  by_cases hi : i ≤ l
  · rw [join_left h hu.2.1 _ hi, join_left h hu.2.1 _ (by omega), join_left h h0 _ hi]
    have := hu.1.bound (l-i)
    rw [show l - (l-u (l-i)) = u (l-i) by omega]
    rfl
  by_cases hi' : N-r ≤ i
  · rw [join_right h _ hv.2.1 hi', join_right h _ hv.2.1 (by omega), join_right h _ h1 hi',
        Nat.add_sub_cancel_left]
    rfl
  rw [join_mid h _ _ (show l ≤ i by omega) (by omega), join_mid h _ _ (by omega) (by omega),
      join_mid h _ _ (by omega) (by omega)]
theorem join_ends (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) :
    join N l r u v 0 = l - u l ∧ N - join N l r u v N = r - v r := by
  rw [join_left h hu.2.1 _ (Nat.zero_le _), join_right h _ hv.2.1 (Nat.sub_le N r),
      show N-(N-r) = r by omega, Nat.sub_zero]
  omega
theorem join_zero (h : l+r ≤ N) :
    join N l r (fun _ => 0) (fun _ => 0) = proj l (N-r) := by
  funext i
  simp only [join, proj, Nat.sub_zero, Nat.add_zero]
  split
  · omega
  split <;> omega
theorem join_fixed (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) (i : Nat) :
    join N l r u v i = i ↔ l ≤ i ∧ i ≤ N-r := by
  constructor
  · intro e
    constructor
    · by_cases hi : l ≤ i
      · exact hi
      rw [join_left h hu.2.1 _ (by omega)] at e
      have := hu.2.2 (l-i) (by omega)
      omega
    · by_cases hi : i ≤ N-r
      · exact hi
      rw [join_right h _ hv.2.1 (by omega)] at e
      have := hv.2.2 (i-(N-r)) (by omega)
      omega
  · exact fun ⟨hl, hr⟩ => join_mid h u v hl hr
theorem join_inj (h : l+r ≤ N) (hu : Side l u) (hv : Side r v)
    (h' : l'+r' ≤ N) (hu' : Side l' u') (hv' : Side r' v')
    (he : join N l r u v = join N l' r' u' v') :
    l = l' ∧ r = r' ∧ u = u' ∧ v = v' := by
  have intervals (i : Nat) : (l ≤ i ∧ i ≤ N-r) ↔ (l' ≤ i ∧ i ≤ N-r') := by
    rw [← join_fixed h hu hv, ← join_fixed h' hu' hv', he]
  have el : l = l' := by
    have := intervals l
    have := intervals l'
    omega
  have er : r = r' := by
    have := intervals (N-r)
    have := intervals (N-r')
    omega
  subst l' r'
  refine ⟨rfl, rfl, ?_, ?_⟩
  · funext i
    have same (j : Nat) (hj : j ≤ l) : u j = u' j := by
      have eq := congrFun he (l-j)
      rw [join_left h hu.2.1 _ (by omega), join_left h hu'.2.1 _ (by omega),
          show l-(l-j) = j by omega] at eq
      have := hu.1.bound j
      have := hu'.1.bound j
      omega
    rcases Nat.le_total i l with hi | hi
    · exact same i hi
    rw [hu.1.stop i hi, hu'.1.stop i hi, same l (by omega)]
  · funext i
    have eq := congrFun he (N-r+i)
    rw [join_right h _ hv.2.1 (by omega), join_right h _ hv'.2.1 (by omega),
        Nat.add_sub_cancel_left] at eq
    omega
theorem firstHit (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, pi⟩ := h
      exact ih i hi pi
    · exact ⟨n, hn, fun i hi pi => h ⟨i, hi, pi⟩⟩
theorem leftEnd (p : Path N g) :
    ∃ a, g a = a ∧ ∀ i, i < a → i < g i := by
  obtain ⟨a, ha, lt⟩ := firstHit (fun i => g i ≤ i) N (p.bound N)
  refine ⟨a, ?_, fun i hi => Nat.lt_of_not_ge (lt i hi)⟩
  change g a ≤ a at ha
  by_cases h : a = 0
  · omega
  have := p.diff (show a-1 ≤ a by omega)
  have := lt (a-1) (by omega)
  omega
theorem rightEnd (p : Path N g) :
    ∃ b, g b = b ∧ ∀ i, b < i → g i < i := by
  obtain ⟨r, hr, lt⟩ := firstHit (fun j => N-j ≤ g (N-j)) N (by omega)
  have rb : r ≤ N := by
    by_cases h : r ≤ N
    · exact h
    have := lt N (by omega)
    omega
  have strict (i : Nat) (hi : N-r < i) : g i < i := by
    by_cases h : i ≤ N
    · have := lt (N-i) (by omega)
      rwa [show N-(N-i) = i by omega, Nat.not_le] at this
    · have := p.bound i
      omega
  refine ⟨N-r, ?_, strict⟩
  have := strict (N-r+1) (by omega)
  have := p.step (N-r)
  omega
theorem leftSide (p : Path N g) (hl : g l = l) (lt : ∀ i, i < l → i < g i) :
    Side l (fun i => l - g (l-i)) := by
  refine ⟨⟨fun i => Nat.sub_le _ _, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    have := p.diff (show l-(i+1) ≤ l-i by omega)
    omega
  · intro i hi
    simp [Nat.sub_eq_zero_of_le hi]
  · simp [hl]
  · intro i hi
    by_cases h : l < i
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) h
    have := lt (l-i) (by omega)
    simp only
    omega
theorem rightSide {b : Nat} (p : Path N g) (hb : g b = b) (gt : ∀ i, b < i → g i < i) :
    Side (N-b) (fun i => g (b+i) - b) := by
  refine ⟨⟨fun i => Nat.sub_le_sub_right (p.bound _) b, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    have := p.diff (show b+i ≤ b+(i+1) by omega)
    omega
  · intro i hi
    rw [p.stop (b+i) (by omega), p.stop (b+(N-b)) (by omega)]
  · simp [hb]
  · intro i hi
    have := gt (b+i) (by omega)
    simp only
    omega
theorem path_split (p : Path N g) :
    ∃ l r u v, l+r ≤ N ∧ Side l u ∧ Side r v ∧ g = join N l r u v := by
  obtain ⟨l, hl, lt⟩ := leftEnd p
  obtain ⟨b, hb, gt⟩ := rightEnd p
  have hbl : l ≤ b := by
    by_cases h : l ≤ b
    · exact h
    have := lt b (by omega)
    omega
  have hbN := p.bound b
  have h : l+(N-b) ≤ N := by omega
  let u : Map := fun i => l - g (l-i)
  let v : Map := fun i => g (b+i) - b
  have hu : Side l u := leftSide p hl lt
  have hv : Side (N-b) v := rightSide p hb gt
  refine ⟨l, N-b, u, v, h, hu, hv, ?_⟩
  funext i
  by_cases hi : i ≤ l
  · rw [join_left h hu.2.1 _ hi]
    have := p.diff hi
    dsimp [u]
    rw [show l-(l-i) = i by omega]
    omega
  by_cases hi' : b ≤ i
  · rw [join_right h _ hv.2.1 (by omega), show N-(N-b) = b by omega]
    have := p.diff hi'
    dsimp [v]
    rw [show b+(i-b) = i by omega]
    omega
  rw [join_mid h _ _ (by omega) (by omega)]
  have := p.diff (show l ≤ i by omega)
  have := p.diff (show i ≤ b by omega)
  omega
end Roots

/- Roots.Fibres -/
namespace Roots
theorem Side.square {m : Nat} {u : Map} (h : Side m u) : Side m (sq u) := by
  refine ⟨h.1.square, by simp [sq, h.2.1], ?_⟩
  intro i hi
  have lt := h.2.2 i hi
  exact Nat.lt_of_le_of_lt (h.1.diff (Nat.le_of_lt lt)).1 lt
theorem zero_side (m : Nat) : Side m (fun _ => 0) := by
  exact ⟨⟨fun _ => Nat.zero_le _, fun _ => ⟨Nat.le_refl _, Nat.zero_le _⟩, fun _ _ => rfl⟩,
    rfl, fun _ hi => hi⟩
theorem root_join {N l r : Nat} {u v g : Map} (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) :
    Root N (join N l r u v) g ↔ ∃ x y, SR l u x ∧ SR r v y ∧ join N l r x y = g := by
  constructor
  · rintro ⟨p, e⟩
    obtain ⟨a, b, x, y, hab, hx, hy, rfl⟩ := path_split p
    rw [join_sq hab hx hy] at e
    obtain ⟨rfl, rfl, ex, ey⟩ := join_inj hab hx.square hy.square h hu hv e
    exact ⟨x, y, ⟨hx, ex⟩, ⟨hy, ey⟩, rfl⟩
  · rintro ⟨x, y, ⟨hx, ex⟩, ⟨hy, ey⟩, rfl⟩
    exact ⟨join_path h hx hy, by rw [join_sq h hx hy, ex, ey]⟩
theorem size_join {N l r s t : Nat} {u v : Map} (h : l+r ≤ N) (hu : Side l u) (hv : Side r v)
    (hs : Size (SR l u) s) (ht : Size (SR r v) t) :
    Size (Root N (join N l r u v)) (s*t) := by
  apply (hs.prod ht).map (fun z => join N l r z.1 z.2)
  · rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨hx, hy⟩ ⟨hx', hy'⟩ e
    obtain ⟨_, _, ex, ey⟩ := join_inj h hx.1 hy.1 h hx'.1 hy'.1 e
    exact Prod.ext ex ey
  · intro g
    rw [root_join h hu hv]
    constructor
    · rintro ⟨x, y, hx, hy, e⟩
      exact ⟨(x,y), ⟨hx, hy⟩, e⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
      exact ⟨x, y, hx, hy, e⟩
end Roots

/- Roots.Sides -/
namespace Roots
theorem small_side {n : Nat} (hn : n ≤ 1) (f : Map) :
    Side n f ↔ f = (fun _ => 0) := by
  constructor
  · rintro ⟨p, f0, lt⟩
    funext i
    have h : f n = 0 := by
      by_cases e : n = 0
      · exact e ▸ f0
      · have := lt n (by omega); omega
    by_cases hi : n ≤ i
    · exact (p.stop i hi).trans h
    · have e : i = 0 := by omega
      rw [e, f0]
  · rintro rfl
    exact ⟨⟨fun _ => Nat.zero_le _, fun _ => ⟨Nat.le_refl _, Nat.zero_le _⟩,
      fun _ _ => rfl⟩, rfl, fun _ h => h⟩
theorem side_last {n : Nat} (hn : 0 < n) (f : Map) :
    Side (n+1) f ↔ Side n f ∨ ∃ u, Side n u ∧ riseAt n u = f := by
  constructor
  · rintro ⟨p, f0, lt⟩
    let u : Map := fun i => f (min i n)
    have hu : Side n u := by
      refine ⟨⟨fun i => ?_, fun i => ?_, fun i h => ?_⟩, ?_, fun i h => ?_⟩
      · have := lt n hn
        have := (p.diff (Nat.min_le_right i n)).1
        unfold u
        omega
      · have := p.diff (i := min i n) (j := min (i+1) n) (by omega)
        unfold u
        omega
      · simp [u, Nat.min_eq_right h]
      · simp [u, f0]
      · exact Nat.lt_of_lt_of_le (lt _ (by omega)) (Nat.min_le_left _ _)
    have hs := p.step n
    by_cases flat : f (n+1) = f n
    · left
      have eq : u = f := by
        funext i
        by_cases h : i ≤ n
        · simp [u, Nat.min_eq_left h]
        · simp [u, Nat.min_eq_right (show n ≤ i by omega), p.stop i (by omega), flat]
      exact eq ▸ hu
    · refine Or.inr ⟨u, hu, ?_⟩
      funext i
      by_cases h : n < i
      · simp [riseAt, u, h, Nat.min_eq_right (show n ≤ i by omega), p.stop i h]
        omega
      · simp [riseAt, u, h, Nat.min_eq_left (show i ≤ n by omega)]
  · rintro (⟨p, f0, lt⟩ | ⟨u, ⟨p, u0, lt⟩, rfl⟩)
    · refine ⟨⟨fun i => Nat.le_succ_of_le (p.bound i), p.step, fun i h => ?_⟩, f0, lt⟩
      exact (p.stop i (by omega)).trans (p.stop _ (by omega)).symm
    · refine ⟨⟨fun i => ?_, fun i => ?_, fun i h => ?_⟩, ?_, fun i h => ?_⟩
      · have := p.bound i
        unfold riseAt
        split <;> omega
      · have := p.step i
        unfold riseAt
        split <;> split
        all_goals try omega
        have h : i = n := by omega
        subst i
        have := p.stop (n+1) (by omega)
        omega
      · simp [riseAt, show n < i by omega, p.stop i (by omega), p.stop (n+1) (by omega)]
      · simp [riseAt, u0]
      · unfold riseAt
        split
        · rw [p.stop i (by omega)]
          have := lt n hn
          omega
        · simpa using lt i h
theorem sides_lists (m : Nat) : Lists (Side m) (sides m) := by
  induction m using sides.induct with
  | case1 => simp [Lists, sides, small_side (n := 0) (by omega)]
  | case2 => simp [Lists, sides, small_side (n := 1) (by omega)]
  | case3 n ih =>
    rw [sides]
    constructor
    · refine List.nodup_append.mpr ⟨ih.1, ?_, ?_⟩
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ ih.1
        intro f g ne eq
        apply ne
        funext i
        exact Nat.add_right_cancel (congrFun eq i)
      · intro f hf g hg eq
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hg
        have hf' := ((ih.2 f).mp hf).1.stop (n+2) (by omega)
        have hu' := ((ih.2 u).mp hu).1.stop (n+2) (by omega)
        rw [eq] at hf'
        simp [riseAt, hu'] at hf'
    · intro f
      simp only [List.mem_append, List.mem_map, ih.2, side_last (Nat.zero_lt_succ n)]
theorem sides_length (m : Nat) : (sides m).length = 2 ^ (m-1) := by
  induction m using sides.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 n ih => simp [sides, ih, Nat.pow_succ, Nat.mul_two]
theorem sideCount_size (test : Nat → Bool) (m : Nat) :
    Size (fun u => Side m u ∧ test (mult m u) = true) (sideCount test m) := by
  refine ⟨(sides m).filter (fun u => test (mult m u)), ⟨(sides_lists m).1.filter _, ?_⟩, rfl⟩
  intro u
  simp only [List.mem_filter, (sides_lists m).2]
end Roots

/- Roots.Inverse -/
namespace Roots
theorem cut_length (f : Map) (a d : Nat) : (cut f a d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [cut, ih]
theorem cut_first (f : Map) (a d : Nat) :
    cut f a (d+1) = cut f (a+1) d ++ [edge f a] := by
  induction d with
  | zero => simp [cut]
  | succ d ih =>
    rw [cut, ih, cut, List.cons_append]
    rw [show a + (d+1) = a+1+d by omega]
variable {m n : Nat} {g f h : Map}
theorem Witness.prev (p : Witness (n+1) g f) : Witness n g f :=
  ⟨p.base, fun i hi => p.inc i (by omega), fun i hi => p.below i (by omega),
    fun i hi => p.hit i (by omega)⟩
theorem Witness.le (p : Witness m g f) {i : Nat} (hi : i ≤ m) : f i ≤ i := by
  cases i with
  | zero => exact Nat.le_of_eq p.base
  | succ i => have := p.below i (by omega); omega
theorem Witness.weight (p : Witness m g f) : cost (code m f) = m - g m := by
  have rise (a d : Nat) (hd : a+d ≤ m) :
      ones (cut f a d) + f a = f (a+d) := by
    induction d with
    | zero => simp [cut, ones]
    | succ d ih =>
      have hi := ih (by omega)
      have hh := p.inc (a+d) (by omega)
      unfold Step at hh
      simp only [← Nat.add_assoc, cut, ones, List.count_cons, edge, beq_iff_eq,
        decide_eq_true_eq] at hi ⊢
      split <;> omega
  have hm := p.le (Nat.le_refl m)
  have h := rise (f m) (m - f m) (by omega)
  rw [p.hit m (by omega), Nat.add_sub_of_le hm] at h
  unfold cost code
  rw [cut_length]
  omega
theorem code_congr (he : ∀ i, i ≤ m → f i = h i) (hm : f m ≤ m) :
    code m f = code m h := by
  have e (a d : Nat) (hd : a+d ≤ m) : cut f a d = cut h a d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [cut, cut, ih (by omega)]
      simp only [edge, he (a+d) (by omega), he (a+d+1) (by omega)]
  unfold code
  rw [← he m (by omega)]
  exact e _ _ (by omega)
theorem pending_inj (b z : Bool) {x y : List Bool} :
    pending b z x = pending b z y → x = y := by
  cases b <;> simp [pending]
theorem Witness.transition (p : Witness (n+1) g f) :
    ∃ w, code (n+1) f = edge f n :: w ∧
      code n f = pending (edge f n) (edge g n) w ∧ (edge f n = false → edge g n = false) := by
  have h := p.inc n (by omega)
  unfold Step at h
  have hb := p.below n (by omega)
  refine ⟨cut f (f (n+1)) (n - f (n+1)), ?_, ?_, ?_⟩
  · unfold code
    rw [show n+1 - f (n+1) = n - f (n+1) + 1 by omega, cut, Nat.add_sub_of_le hb]
  · by_cases hr : f n < f (n+1)
    · have h1 : f (n+1) = f n + 1 := by omega
      have hz : edge g n = edge f (f n) := by
        unfold edge
        rw [← p.hit n (by omega), ← p.hit (n+1) (by omega), h1]
      rw [hz, show edge f n = true by simp [edge, hr]]
      unfold code
      rw [show n - f n = n - f (n+1) + 1 by omega, cut_first, h1]
      rfl
    · have h0 : f (n+1) = f n := by omega
      simp [pending, edge, h0, code]
  · intro hf
    simp [edge] at hf
    have h0 : f (n+1) = f n := by omega
    simp [edge, ← p.hit n (by omega), ← p.hit (n+1) (by omega), h0]
theorem Witness.unique (p : Witness m g f) (q : Witness m g h)
    (he : code m f = code m h) : ∀ i, i ≤ m → f i = h i := by
  induction m with
  | zero =>
    intro i hi
    rw [show i = 0 by omega, p.base, q.base]
  | succ n ih =>
    obtain ⟨x,hx,hp,_⟩ := p.transition
    obtain ⟨y,hy,hq,_⟩ := q.transition
    rw [hx, hy, List.cons.injEq] at he
    have recu := ih p.prev q.prev (by rw [hp, hq, he.1, he.2])
    intro i hi
    by_cases hle : i ≤ n
    · exact recu i hle
    rw [show i = n+1 by omega]
    have a := p.inc n (by omega)
    have b := q.inc n (by omega)
    have e := recu n (by omega)
    have hz := he.1
    unfold Step at a b
    simp [edge] at hz
    omega
theorem Witness.extend (p : Witness n g f) (sg : Step g n)
    (b : Bool) (w : List Bool) (hw : code n f = pending b (edge g n) w)
    (hz : b = false → edge g n = false) :
    ∃ y, Witness (n+1) g y ∧ code (n+1) y = b :: w := by
  let k := f n + b.toNat
  let y : Map := fun i => if i ≤ n then f i else k
  have hy (i) (hi : i ≤ n) : y i = f i := ite_eq_left hi
  have ht : y (n+1) = k := ite_eq_right (by omega)
  have hm := p.le (Nat.le_refl n)
  have hk : k ≤ n ∧ f k = g (n+1) := by
    have ge := p.hit n (by omega)
    unfold Step at sg
    unfold k
    cases b with
    | false =>
      have hg := hz rfl
      simp [edge] at hg
      simp only [Bool.toNat_false, Nat.add_zero]
      omega
    | true =>
      change code n f = w ++ [edge g n] at hw
      have hl := congrArg List.length hw
      simp [code, cut_length] at hl
      have hb : f n < n := by omega
      unfold code at hw
      rw [show n - f n = n - f n - 1 + 1 by omega, cut_first] at hw
      have he : edge f (f n) = edge g n := by
        have hs := congrArg List.getLast? hw
        simpa using hs
      have si := p.inc _ hb
      unfold Step at si
      simp [edge] at he
      simp only [Bool.toNat_true]
      omega
  have he : edge y n = b := by
    simp only [edge, hy n (by omega), ht, k]
    cases b <;> simp
  have py : Witness (n+1) g y := by
    refine ⟨(hy 0 (by omega)).trans p.base, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hl : i < n
      · unfold Step
        rw [hy i (by omega), hy (i+1) (by omega)]
        exact p.inc i hl
      rw [show i=n by omega]
      unfold Step
      rw [hy n (by omega), ht]
      unfold k
      cases b <;> simp
    · intro i hi
      by_cases hl : i < n
      · rw [hy (i+1) (by omega)]
        exact p.below _ hl
      rw [show i=n by omega, ht]
      exact hk.1
    · intro i hi
      by_cases hl : i ≤ n
      · rw [hy i hl, hy (f i) (Nat.le_trans (p.le hl) hl)]
        exact p.hit _ hl
      rw [show i=n+1 by omega, ht, hy k hk.1, hk.2]
  obtain ⟨v,hv,heq,_⟩ := py.transition
  have hc := code_congr hy (py.prev.le (Nat.le_refl n))
  rw [heq, he, hw] at hc
  exact ⟨y, py, by rw [hv, he, pending_inj _ _ hc]⟩
theorem accept_iff (p : Path m g) (hg : g 0 = 0) (n : Nat) (w : List Bool) :
    accept g n w = true ↔ ∃ f, Witness n g f ∧ code n f = w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro hw
      have h : w = [] := by simpa [accept] using hw
      refine ⟨fun _ => 0, ⟨rfl, by simp, by simp, ?_⟩, h.symm⟩
      intro i hi
      rw [show i=0 by omega, hg]
    · rintro ⟨f, _, rfl⟩
      simp [code, cut, accept]
  | succ n ih =>
    constructor
    · intro ha
      match w with
      | [] => simp [accept] at ha
      | false :: v =>
        simp only [accept, Bool.and_eq_true, Bool.not_eq_true'] at ha
        obtain ⟨f,pf,hf⟩ := (ih v).mp ha.2
        exact pf.extend (p.step n) false v hf (fun _ => ha.1)
      | true :: v =>
        rw [accept] at ha
        obtain ⟨f,pf,hf⟩ := (ih _).mp ha
        exact pf.extend (p.step n) true v hf (by simp)
    · rintro ⟨f, pf, rfl⟩
      obtain ⟨x,hx,hq,hz⟩ := pf.transition
      have a := (ih _).mpr ⟨f,pf.prev,hq⟩
      rw [hx]
      cases e : edge f n with
      | false => simpa [accept, hz e] using (show accept g n x = true by simpa [pending,e] using a)
      | true => simpa [pending,e,accept] using a
theorem SR.witness (r : SR m g f) : Witness m g f := by
  refine ⟨r.1.2.1, fun i _ => r.1.1.step i, ?_, fun i _ => congrFun r.2 i⟩
  intro i _
  exact Nat.le_of_lt_succ (r.1.2.2 _ (by omega))
theorem Witness.close (p : Witness m g f) (pg : Path m g) :
    ∃ y, SR m g y ∧ code m y = code m f := by
  let y : Map := fun i => f (min i m)
  have e (i : Nat) (hi : i ≤ m) : y i = f i := by simp [y, Nat.min_eq_left hi]
  have past (i : Nat) (hi : m ≤ i) : y i = y m := by simp [y, Nat.min_eq_right hi]
  have py : Side m y := by
    refine ⟨⟨?_, ?_, past⟩, (e 0 (by omega)).trans p.base, ?_⟩
    · intro i
      exact Nat.le_trans (p.le (Nat.min_le_right i m)) (Nat.min_le_right i m)
    · intro i
      by_cases hi : i < m
      · rw [e i (by omega), e (i+1) hi]
        exact p.inc _ hi
      · rw [past i (by omega), past (i+1) (by omega)]
        omega
    · intro i hi
      by_cases h : i ≤ m
      · rw [e i h]
        cases i with
        | zero => omega
        | succ j => exact Nat.lt_succ_of_le (p.below j (by omega))
      · exact Nat.lt_of_le_of_lt (p.le (Nat.min_le_right i m)) (by omega)
  refine ⟨y, ⟨py, ?_⟩, code_congr e (py.1.bound _)⟩
  funext i
  have lim : f (min i m) ≤ m :=
    Nat.le_trans (p.le (Nat.min_le_right i m)) (Nat.min_le_right i m)
  change y (f (min i m)) = g i
  rw [e _ lim, p.hit _ (Nat.min_le_right i m)]
  rcases Nat.le_total i m with a|a
  · rw [Nat.min_eq_left a]
  · rw [Nat.min_eq_right a, pg.stop i a]
theorem code_injective (r : SR m g f) (s : SR m g h) (e : code m f = code m h) :
    f = h := by
  have a := r.witness.unique s.witness e
  funext i
  rcases Nat.le_total i m with hl|hl
  · exact a i hl
  rw [r.1.1.stop i hl, s.1.1.stop i hl, a m (by omega)]
theorem code_iff (p : Side m g) (w : List Bool) :
    w ∈ good m g ↔ ∃ f, SR m g f ∧ code m f = w := by
  rw [good, List.mem_filter, (tiles_lists _).2, accept_iff p.1 p.2.1]
  constructor
  · rintro ⟨_,f,hf,rfl⟩
    exact hf.close p.1
  · rintro ⟨f,r,rfl⟩
    exact ⟨r.witness.weight,f,r.witness,rfl⟩
theorem side_size (p : Side m g) : Size (SR m g) (mult m g) := by
  classical
  let xs := (sides m).filter fun f => decide (sq f = g)
  have sz : Size (SR m g) xs.length := by
    refine ⟨xs, ⟨List.Pairwise.filter _ (sides_lists _).1, fun x => ?_⟩, rfl⟩
    simp [xs, (sides_lists _).2, SR]
  have a : Size (fun w => w ∈ good m g) xs.length :=
    sz.map (code m) (fun _ _ => code_injective) (code_iff p)
  have b : Size (fun w => w ∈ good m g) (mult m g) :=
    ⟨good m g, ⟨List.Pairwise.filter _ (tiles_lists _).1, fun _ => Iff.rfl⟩, rfl⟩
  exact (a.unique b) ▸ sz
end Roots

/- Roots.Stability -/
namespace Roots
theorem patterns_lists (c : Nat) :
    Lists (fun p : List Nat => p.length = c ∧ clip p = p) (patterns c) := by
  induction c with
  | zero =>
    refine ⟨by simp [patterns], fun p => ?_⟩
    cases p <;> simp [patterns, clip]
  | succ c ih =>
    rw [patterns]
    constructor
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro x _
        exact List.pairwise_map.mpr (List.Pairwise.imp
          (fun ne e => ne (List.cons.inj e).2) ih.1)
      · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
        intro x y _ _ ne a ha b hb eq
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        exact ne (List.cons.inj eq).1
    · intro p
      cases p with
      | nil => simp
      | cons x xs =>
        simp [List.mem_flatMap, ih.2, clip]
        constructor
        · rintro ⟨a,b,d⟩
          simp only [b]
          exact ⟨trivial, by omega, d⟩
        · rintro ⟨a,b,d⟩
          rw [a] at b
          exact ⟨by omega,a,d⟩
theorem clip_twice (xs : List Nat) : clip (clip xs) = clip xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [clip, clip_length, ih, Nat.min_assoc]
theorem sum_bound {p : List Nat} (hc : clip p = p) (hv : Valid p) :
    p.sum ≤ cutoff p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [clip, List.cons.injEq, cap] at hc
    simp only [Valid, cap] at hv
    have := ih hc.2 hv.2
    rw [List.sum_cons,List.length_cons,cutoff]
    omega
theorem sizeBy {α β : Type} (idx : List α) (nd : idx.Nodup)
    (f : β → α) (P : β → Prop) (a : α → Nat)
    (pieces : ∀ i, i ∈ idx → Size (fun x => f x = i ∧ P x) (a i)) :
    Size (fun x => f x ∈ idx ∧ P x) (idx.map a).sum := by
  induction idx with
  | nil => exact ⟨[],⟨by simp,by simp⟩,rfl⟩
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have s := pieces i (by simp)
    have t := ih tail (fun j hj => pieces j (by simp [hj]))
    rw [List.map_cons, List.sum_cons]
    apply (s.disjoint_sum t ?_).iff_of
    · intro x
      simp [or_and_right]
    · rintro x ⟨h,_⟩ ⟨hx,_⟩
      exact fresh (h ▸ hx)
theorem run_count (c t : Nat) (test : Nat → Bool) :
    Size (fun xs : List Nat => xs.length = c ∧ xs.sum = t ∧ test (runMult xs) = true)
      (layerCount c test t) := by
  have s := sizeBy (selected c test) ((patterns_lists c).1.filter _) clip
    (fun xs => xs.sum = t) (fun p => shifted (holes p) p.sum t)
    (fun p hp => clip_fibre p (((patterns_lists c).2 p).mp (List.mem_filter.mp hp).1).2 t)
  apply s.iff_of
  intro xs
  simp only [selected,List.mem_filter,(patterns_lists c).2,clip_twice,clip_length,
    ← runMult_clip xs, and_true]
  simp [and_comm,and_left_comm]
theorem layer_formula (c t : Nat) (test : Nat → Bool) :
    Size (inLayer c t test) (layerCount c test t) := by
  apply (run_count c t test).map fromRuns
  · rintro x y ⟨ex,tx,_⟩ ⟨ey,ty,_⟩ he
    exact runs_inj (ex.trans ey.symm) (tx.trans ty.symm) he
  · intro g
    constructor
    · rintro ⟨h,k,s,hk⟩
      obtain ⟨xs,rfl,rfl,rfl⟩ := runs_onto h
      refine ⟨xs, ⟨rfl,rfl,?_⟩,rfl⟩
      rw [← runs_mult, (side_size h.1).unique s]
      exact hk
    · rintro ⟨xs,⟨rfl,rfl,hx⟩,rfl⟩
      have h := layer_runs xs
      exact ⟨h,_,side_size h.1,by rwa [runs_mult]⟩
theorem stable (c : Nat) (test : Nat → Bool) (ht : test 0 = false) :
    Poly (c/2 - 1) (cutoff c + 1) (layerCount c test) := by
  apply poly_sum (selected c test) (fun p => shifted (holes p) p.sum)
  intro p hp
  obtain ⟨hm,he⟩ := List.mem_filter.mp hp
  obtain ⟨hl,hc⟩ := ((patterns_lists c).2 p).mp hm
  have pos : 0 < runMult p := by
    apply Nat.pos_of_ne_zero; intro e
    rw [e,ht] at he
    contradiction
  have hv := runMult_valid pos
  have := holes_le hv
  have hb := sum_bound hc hv
  rw [hl] at hb
  exact poly_shifted ways ways_zero ways_succ (by omega) (by omega)
end Roots

/- Roots.Top -/
namespace Roots
theorem top_length (c : Nat) : (top c).length = c := by
  induction c with
  | zero => rfl
  | succ c ih => simp [top, ih]
theorem top_sum (c : Nat) : (top c).sum = cutoff c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [top, List.sum_cons, ih, cutoff, Nat.add_comm]
theorem top_clip (c : Nat) : clip (top c) = top c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [top, clip, top_length, ih, cap, Nat.min_eq_left (by omega)]
theorem top_holes (c : Nat) : holes (top c) = c/2 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [top, holes, ih, top_length, cap]
    split <;> omega
theorem initial_charge (k : Nat) (w : List Bool) :
    cost (List.replicate k true ++ w) = 2*k + cost w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, cost_true, ih]
    omega
theorem start_charge (c : Nat) : cost (startWord c) = c := by
  rw [startWord, initial_charge]
  split
  · rw [show cost [] = 0 from rfl]; omega
  · rw [show cost [false] = 1 from rfl]; omega
theorem spin_prefix (k : Nat) (w extra : List Bool) (hlen : k ≤ w.length)
    (h : spin k (w ++ extra) ≠ none) :
    ∃ u, w = List.replicate k true ++ u := by
  induction k generalizing w extra with
  | zero => exact ⟨w, rfl⟩
  | succ k ih =>
    match w with
    | [] => simp at hlen
    | false :: w => exact False.elim (h rfl)
    | true :: w =>
      rw [List.cons_append, spin, tick, Option.bind_some, List.append_assoc] at h
      rw [List.length_cons] at hlen
      obtain ⟨u, hu⟩ := ih w _ (by omega) h
      exact ⟨u, by rw [List.replicate_succ, List.cons_append, hu]⟩
theorem start_forced {c : Nat} {w : List Bool}
    (hw : cost w = c) (h : spin (c/2) w ≠ none) : w = startWord c := by
  have bound : c/2 ≤ w.length := by
    have : ones w ≤ w.length := List.count_le_length
    unfold cost at hw
    omega
  obtain ⟨u, rfl⟩ := spin_prefix _ w [] bound (by rwa [List.append_nil])
  rw [initial_charge] at hw
  unfold startWord
  congr 1
  match u with
  | [] =>
    rw [show cost [] = 0 from rfl] at hw
    rw [ite_eq_left (by omega)]
  | false :: u =>
    rw [cost_false] at hw
    have he : u = [] := List.length_eq_zero_iff.mp (by unfold cost at hw; omega)
    rw [he, ite_eq_right (by omega)]
  | true :: u => rw [cost_true] at hw; omega
theorem spin_turn (k : Nat) (u : List Bool) :
    spin k (List.replicate k true ++ u) = some (u ++ List.replicate k true) := by
  induction k generalizing u with
  | zero => simp [spin]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, spin, tick, Option.bind_some,
      List.append_assoc, ih, List.append_assoc, List.singleton_append]
theorem start_step (c : Nat) :
    (spin ((c+1)/2) (startWord (c+1))).bind (tick false) = some (startWord c) := by
  rw [startWord, startWord, spin_turn, Option.bind_some]
  by_cases hc : c%2 = 0
  · rw [ite_eq_left hc, ite_eq_right (by omega), List.append_nil, List.singleton_append, tick,
      show (c+1)/2 = c/2 by omega]
  · rw [ite_eq_right hc, ite_eq_left (by omega), List.nil_append, show (c+1)/2 = c/2+1 by omega,
      List.replicate_succ, tick]
theorem start_accept (c : Nat) : scan (top c) (startWord c) = true := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [top, scan, start_step]
    exact ih
theorem top_mult (c : Nat) : runMult (top c) = 1 := by
  have sz : Size (fun w => cost w = c ∧ scan (top c) w = true) (runMult (top c)) := by
    unfold runMult
    rw [top_length]
    exact ⟨_, ⟨List.Pairwise.filter _ (tiles_lists c).1,
      fun w => by rw [List.mem_filter, (tiles_lists c).2]⟩, rfl⟩
  apply sz.one_iff.mpr
  refine ⟨startWord c, ⟨start_charge c, start_accept c⟩, ?_⟩
  rintro w ⟨hw, ha⟩
  apply start_forced hw
  cases c with
  | zero => simp [spin]
  | succ c =>
    intro hn
    simp [top, scan, hn] at ha
theorem spin_injective {x : Nat} {u w v : List Bool}
    (hu : spin x u = some v) (hw : spin x w = some v) : u = w := by
  induction x generalizing u w with
  | zero => exact Option.some.inj (hu.trans hw.symm)
  | succ x ih =>
    match u with
    | [] => simp [spin, tick] at hu
    | false :: u => simp [spin, tick] at hu
    | true :: u =>
      match w with
      | [] => simp [spin, tick] at hw
      | false :: w => simp [spin, tick] at hw
      | true :: w =>
        rw [spin, tick, Option.bind_some] at hu hw
        exact congrArg (true :: ·) (List.append_cancel_right (ih hu hw))
theorem even_forced {p : List Nat} {w : List Bool} (hv : Valid p)
    (he : p.length % 2 = 0) (hh : holes p = p.length / 2)
    (hw : cost w = p.length) (ha : scan p w = true) :
    w = List.replicate (p.length/2) true := by
  have hs : spin (p.length/2) w ≠ none := by
    cases p with
    | nil => simp [spin]
    | cons x xs =>
      rw [Valid] at hv
      have hle := holes_le hv.2
      rw [List.length_cons] at he ⊢
      rw [holes, List.length_cons] at hh
      have hx : x = (xs.length+1)/2 := by
        unfold cap at hh
        split at hh <;> omega
      intro hn
      simp [scan, hx, hn] at ha
  rw [start_forced hw hs, startWord, ite_eq_left he, List.append_nil]
theorem odd_forced {x : Nat} {xs : List Nat} {w : List Bool}
    (hv : Valid (x :: xs)) (ho : (x :: xs).length % 2 ≠ 0)
    (hh : holes (x :: xs) = (x :: xs).length / 2)
    (hw : cost w = (x :: xs).length) (ha : scan (x :: xs) w = true) :
    spin x w = some (false :: List.replicate (xs.length/2) true) := by
  rw [List.length_cons] at ho hw
  rw [Valid] at hv
  rw [holes, List.length_cons] at hh
  have hx : x ≠ cap (xs.length+1) := by omega
  rw [ite_eq_right hx] at hh
  rw [scan] at ha
  cases hs : spin x w with
  | none => simp [hs] at ha
  | some v =>
    rw [hs, Option.bind_some] at ha
    cases ht : tick false v with
    | none => simp [ht] at ha
    | some u =>
      rw [ht] at ha
      have := spin_charge hs
      have := flat_charge ht
      have hu := even_forced (w := u) hv.2 (by omega) (by omega) (by omega) ha
      rw [hu] at ht
      match v with
      | [] => simp [tick] at ht
      | false :: v =>
        rw [tick] at ht
        rw [Option.some.inj ht]
      | true :: v =>
        rw [tick] at ht
        have hmem : false ∈ List.replicate (xs.length / 2) true := by
          rw [← Option.some.inj ht]
          simp
        simp at hmem
theorem max_holes_unique {p : List Nat} (hp : clip p = p) (hm : 0 < runMult p)
    (hh : holes p = p.length / 2) : runMult p = 1 := by
  have hv := clip_valid (runMult_valid hm)
  rw [hp] at hv
  have sz : Size (fun w => cost w = p.length ∧ scan p w = true) (runMult p) :=
    ⟨_, ⟨List.Pairwise.filter _ (tiles_lists p.length).1,
      fun w => by rw [List.mem_filter, (tiles_lists p.length).2]⟩, rfl⟩
  obtain ⟨w, hw, ha⟩ := sz.pos_iff.mp hm
  apply sz.one_iff.mpr
  refine ⟨w, ⟨hw, ha⟩, ?_⟩
  rintro u ⟨hu, hb⟩
  by_cases he : p.length % 2 = 0
  · exact (even_forced hv he hh hu hb).trans (even_forced hv he hh hw ha).symm
  · cases p with
    | nil => simp at he
    | cons x xs =>
      exact spin_injective (odd_forced hv he hh hu hb) (odd_forced hv he hh hw ha)
end Roots

/- Roots.LeadingSide -/
namespace Roots
theorem run_pos (p : List Nat) :
    0 < runMult p ↔ ∃ w, cost w = p.length ∧ scan p w = true := by
  simp only [runMult, List.length_pos_iff_exists_mem, List.mem_filter, (tiles_lists _).2]
theorem spin_to_false {k x : Nat} {v : List Bool} (hx : x ≤ k)
    (h : spin x (List.replicate k true ++ [false]) = some (false :: v)) :
    x = k := by
  have splitAt : List.replicate k true =
      List.replicate x true ++ List.replicate (k-x) true := by
    rw [List.replicate_append_replicate, Nat.add_sub_of_le hx]
  rw [splitAt, List.append_assoc, spin_turn] at h
  cases e : k-x with
  | zero => omega
  | succ a => simp [e, List.replicate_succ] at h
theorem tail_saturated {x : Nat} {xs : List Nat}
    (hv : Valid (x :: xs)) (hh : holes (x :: xs) = (x :: xs).length/2) :
    holes xs = xs.length / 2 := by
  rw [Valid] at hv
  have := holes_le hv.2
  rw [holes, List.length_cons] at hh
  split at hh <;> omega
theorem start_determines {p : List Nat} (hv : Valid p)
    (hh : holes p = p.length/2) (ha : scan p (startWord p.length) = true) :
    p = top p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have tail := tail_saturated hv hh
    have head : x = (xs.length+1)/2 := by
      by_cases he : (xs.length+1)%2 = 0
      · rw [holes, List.length_cons, cap] at hh
        split at hh <;> omega
      · have hs := odd_forced hv he hh (start_charge _) ha
        rw [List.length_cons, startWord, ite_eq_right he] at hs
        rw [Valid, cap] at hv
        exact spin_to_false (by omega) hs
    rw [Valid] at hv
    rw [List.length_cons, scan, head, start_step] at ha
    rw [List.length_cons, top, head, ← ih hv.2 tail ha]
theorem hottest_even {c : Nat} (he : c%2 = 0) (p : List Nat) :
    Hottest c p ↔ p = top c := by
  constructor
  · rintro ⟨rfl, _, hp, hh⟩
    have hv := runMult_valid hp
    obtain ⟨w, hw, ha⟩ := (run_pos p).mp hp
    exact start_determines hv hh (by
      rw [startWord, ite_eq_left he, List.append_nil, ← even_forced hv he hh hw ha]
      exact ha)
  · rintro rfl
    exact ⟨top_length _, top_clip _, by rw [top_mult]; decide, top_holes _⟩
theorem odd_accept {c x : Nat} (he : c%2 = 0) (hx : x ≤ c/2) :
    0 < runMult (x :: top c) := by
  apply (run_pos _).mpr
  refine ⟨List.replicate x true ++ false :: List.replicate (c/2-x) true, ?_, ?_⟩
  · have ht := initial_charge (c/2-x) []
    rw [List.append_nil, show cost [] = 0 from rfl] at ht
    rw [List.length_cons, top_length, initial_charge, cost_false]
    omega
  · rw [scan, spin_turn, Option.bind_some, List.cons_append, tick,
      List.replicate_append_replicate, Nat.sub_add_cancel hx]
    have ha := start_accept c
    rw [startWord, ite_eq_left he, List.append_nil] at ha
    exact ha
theorem hottest_odd {c : Nat} (he : c%2 = 0) (p : List Nat) :
    Hottest (c+1) p ↔ ∃ x, x < c/2+1 ∧ x :: top c = p := by
  constructor
  · rintro ⟨hl, _, hp, hh⟩
    match p with
    | [] => simp at hl
    | x :: xs =>
      have hv := runMult_valid hp
      obtain ⟨w, hw, ha⟩ := (run_pos _).mp hp
      rw [← hl] at hh
      have hs := odd_forced hv (by omega) hh hw ha
      have ht := tail_saturated hv hh
      rw [scan, hs, Option.bind_some, tick] at ha
      rw [List.length_cons] at hl
      rw [Valid, cap] at hv
      have hx : x < c/2+1 := by omega
      have hxs : xs = top xs.length := by
        apply start_determines hv.2 ht
        rw [startWord, ite_eq_left (by omega), List.append_nil]
        exact ha
      rw [show xs.length = c by omega] at hxs
      exact ⟨x,hx,by rw [hxs]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by rw [List.length_cons, top_length], ?_, odd_accept he (by omega), ?_⟩
    · rw [clip, top_length, top_clip, cap, Nat.min_eq_left (by omega)]
    · rw [holes, top_length, top_holes, cap, ite_eq_right (by omega)]
      omega
theorem hottest_size (c : Nat) : Size (Hottest c) (alpha c) := by
  unfold alpha
  by_cases he : c%2 = 0
  · rw [ite_eq_left he]
    exact ⟨[top c], ⟨by simp, fun p => by rw [List.mem_singleton, hottest_even he]⟩, rfl⟩
  · rw [ite_eq_right he]
    cases c with
    | zero => contradiction
    | succ c =>
      have sz : Size (fun x => x < c/2+1) (c/2+1) :=
        ⟨List.range _, ⟨List.nodup_range, fun _ => List.mem_range⟩, List.length_range⟩
      rw [show c.succ / 2 = c/2 by omega]
      exact sz.map (· :: top c) (fun _ _ _ _ eq => (List.cons.inj eq).1)
        (hottest_odd (by omega))
end Roots

/- Roots.ReverseBlock -/
namespace Roots
theorem scan_step (x : Nat) (p : List Nat) (w : Word) :
    scan (x :: p) w = true ↔ ∃ u, block x w = some u ∧ scan p u = true := by
  unfold block
  rw [scan]
  cases (spin x w).bind (tick false) <;> simp
theorem scan_cost {p : List Nat} {w : Word} (h : scan p w = true) : cost w = p.length := by
  induction p generalizing w with
  | nil => simp [scan] at h; subst w; rfl
  | cons x p ih =>
    obtain ⟨u,hu,h⟩ := (scan_step ..).mp h
    unfold block at hu
    obtain ⟨v,hv,ht⟩ := Option.bind_eq_some_iff.mp hu
    rw [← spin_charge hv, ← flat_charge ht, ih h, List.length_cons]
theorem scan_size (p : List Nat) : Size (fun w => scan p w = true) (runMult p) := by
  refine ⟨_, ⟨(tiles_lists p.length).1.filter _, ?_⟩, rfl⟩
  intro w
  rw [List.mem_filter, (tiles_lists _).2]
  exact ⟨And.right,fun h => ⟨scan_cost h,h⟩⟩
theorem last_turn (n : Nat) (w : Word) :
    spin (n+1) w = (spin n w).bind (tick true) := by
  induction n generalizing w with
  | zero => simp [spin]
  | succ n ih =>
    rw [spin, spin, Option.bind_assoc]
    cases tick true w <;> simp only [Option.bind_none, Option.bind_some, ih]
theorem stopped (x : Nat) (w u : Word) :
    spin (x+1) w ≠ some (u ++ [false]) := by
  rw [last_turn]
  intro e
  obtain ⟨v,_,hv⟩ := Option.bind_eq_some_iff.mp e
  match v with
  | [] => contradiction
  | false :: _ => contradiction
  | true :: v =>
    have ht : v ++ [true] = u ++ [false] := Option.some.inj hv
    have := congrArg List.getLast? ht
    simp at this
theorem reverse_turn (x b : Nat) (u w : Word) :
    spin x w = some (u ++ false :: bars b) ↔
      x ≤ b ∧ w = bars x ++ (u ++ false :: bars (b-x)) := by
  by_cases hx : x ≤ b
  · have he : spin x (bars x ++ (u ++ false :: bars (b-x))) =
        some (u ++ false :: bars b) := by
      rw [spin_turn, List.append_assoc, List.cons_append, List.replicate_append_replicate,
          Nat.sub_add_cancel hx]
    exact ⟨fun h => ⟨hx,spin_injective h he⟩,fun ⟨_,eq⟩ => eq.symm ▸ he⟩
  · have add (a b : Nat) (v : Word) :
        spin (a+b) v = (spin a v).bind (spin b) := by
      induction a generalizing v with
      | zero => simp [spin]
      | succ a ih =>
        rw [Nat.succ_add, spin, spin, Option.bind_assoc]
        cases tick true v <;> simp only [Option.bind_none, Option.bind_some, ih]
    apply iff_of_false _ (by omega)
    rw [show x = (x-b-1+1)+b by omega, add]
    intro e
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp e
    have hr : spin b (bars b ++ (u ++ [false])) = some (u ++ false :: bars b) := by
      rw [spin_turn, List.append_assoc, List.singleton_append]
    rw [spin_injective he hr, ← List.append_assoc] at hv
    exact stopped _ _ _ hv
theorem back (x : Nat) (w v : Word) :
    block x w = some v ↔ spin x w = some (false :: v) ∨
      ∃ u, v = u ++ [false] ∧ spin x w = some (true :: u) := by
  unfold block
  constructor
  · intro h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    match u with
    | [] => contradiction
    | false :: u => exact .inl (by rw [← Option.some.inj h]; exact hu)
    | true :: u => exact .inr ⟨u,(Option.some.inj h).symm,hu⟩
  · rintro (h|⟨u,rfl,h⟩) <;> rw [h] <;> rfl
theorem last_zero (u v : Word) (n : Nat) :
    u ++ false :: bars n = v ++ [false] ↔ n = 0 ∧ v = u := by
  cases n with
  | zero =>
    change u ++ [false] = v ++ [false] ↔ _
    simp [eq_comm]
  | succ n =>
    rw [bars, List.replicate_succ', ← List.cons_append, ← List.append_assoc]
    apply iff_of_false _ (by omega)
    intro e
    have := congrArg List.getLast? e
    simp only [List.getLast?_concat] at this
    contradiction
theorem back_pure (k y : Nat) (w : Word) :
    block y w = some (bars k) ↔ y ≤ k ∧ w = single y (k-y) := by
  rw [back]
  have h : ∀ u : Word, bars k ≠ u ++ [false] := by
    intro u e
    have hf : false ∈ bars k := by rw [e]; simp
    simp [bars] at hf
  simp only [h, false_and, exists_false, or_false]
  exact reverse_turn y k [] w
theorem back_single (y b x : Nat) (w : Word) :
    block x w = some (single y b) ↔
      (x ≤ b ∧ w = double x y (b-x)) ∨ (b = 0 ∧ w = bars (y+1)) := by
  rw [back]
  apply or_congr
  · exact reverse_turn x b (false :: bars y) w
  · simp only [single, last_zero, and_assoc]
    have hp := spin_pure y x
    rw [List.replicate_succ] at hp
    constructor
    · rintro ⟨u,hb,rfl,he⟩
      exact ⟨hb, by rw [bars, List.replicate_succ]; exact spin_injective he hp⟩
    · rintro ⟨hb,rfl⟩
      exact ⟨bars y,hb,rfl,by rw [bars, List.replicate_succ]; exact hp⟩
theorem back_double (x y b z : Nat) (w : Word) :
    block z w = some (double x y b) ↔
      (z ≤ b ∧ w = bars z ++ false :: double x y (b-z)) ∨
      (b = 0 ∧ z ≤ y ∧ w = bars z ++ single (x+1) (y-z)) := by
  rw [back]
  apply or_congr
  · simpa only [double, single, List.append_assoc, List.cons_append] using
      reverse_turn z b (false :: (bars x ++ false :: bars y)) w
  · have he : double x y b = single x y ++ false :: bars b := by
      simp only [double, single, List.append_assoc, List.cons_append]
    rw [he]
    simp only [last_zero,and_assoc,exists_and_left,exists_eq_left]
    rw [show true :: single x y = bars (x+1) ++ false :: bars y by
         rw [bars, List.replicate_succ]; rfl, reverse_turn]
    rfl
end Roots

/- Roots.FewRoots -/
namespace Roots
theorem top_scan (k : Nat) (w : Word) :
    scan (top (2*k)) w = true ↔ w = bars k := by
  constructor
  · intro h
    have hv := runMult_valid (xs := top (2*k)) (by rw [top_mult]; decide)
    have e := even_forced hv (by rw [top_length]; omega)
      (by rw [top_holes,top_length]) (scan_cost h) h
    rw [top_length, show 2*k/2=k by omega] at e
    exact e
  · rintro rfl
    have h := start_accept (2*k)
    rw [startWord,ite_eq_left (by omega), List.append_nil,show 2*k/2=k by omega] at h
    exact h
theorem scan_two {k x y : Nat} (hy : y ≤ k) (w : Word) :
    scan (x :: y :: top (2*k)) w = true ↔
      (x+y ≤ k ∧ w = double x y (k-y-x)) ∨ (y=k ∧ w = bars (y+1)) := by
  simp only [scan_step,top_scan,exists_eq_right,back_pure,hy,true_and]
  rw [back_single]
  constructor
  · intro h
    exact h.imp (fun ⟨_,e⟩ => ⟨by omega,e⟩) (fun ⟨_,e⟩ => ⟨by omega,e⟩)
  · intro h
    exact h.imp (fun ⟨_,e⟩ => ⟨by omega,e⟩) (fun ⟨_,e⟩ => ⟨by omega,e⟩)
theorem choice_size {α : Type} (P : Prop) [Decidable P] (a : α) :
    Size (fun w => P ∧ w = a) (if P then 1 else 0) := by
  by_cases h : P
  · exact ⟨[a], ⟨by simp,by simp [h]⟩,by simp [h]⟩
  · exact ⟨[], ⟨by simp,by simp [h]⟩,by simp [h]⟩
theorem distinct_words (x y b n : Nat) : double x y b ≠ bars n := by
  intro he
  have hf : false ∈ bars n := by rw [← he]; simp [double]
  simp [bars] at hf
theorem two_blocks {k x y : Nat} (hy : y ≤ k) :
    runMult (x :: y :: top (2*k)) =
      (if x+y ≤ k then 1 else 0) + (if y=k then 1 else 0) := by
  apply (scan_size _).unique
  have h := (choice_size (x+y ≤ k) (double x y (k-y-x))).disjoint_sum
    (choice_size (y=k) (bars (y+1))) (by
      rintro w ⟨_,rfl⟩ ⟨_,e⟩
      exact distinct_words _ _ _ _ e)
  exact h.iff_of (scan_two hy)
theorem three_a (k z x y : Nat) :
    Size (fun w => x+y ≤ k ∧ block z w = some (double x y (k-y-x)))
      ((if x+y+z ≤ k then 1 else 0) + (if x+y=k ∧ z ≤ y then 1 else 0)) := by
  let a := bars z ++ false :: double x y (k-y-x-z)
  let b := bars z ++ single (x+1) (y-z)
  have h := (choice_size (x+y+z ≤ k) a).disjoint_sum
    (choice_size (x+y=k ∧ z ≤ y) b) (by
      rintro w ⟨_,rfl⟩ ⟨_,e⟩
      have h := List.append_cancel_left e
      simp [single,bars,List.replicate_succ] at h)
  apply h.iff_of
  intro w
  rw [back_double]
  change (_ ∧ (_ ∧ w = a ∨ _ ∧ _ ∧ w = b)) ↔ _
  constructor
  · rintro ⟨_,⟨_,e⟩|⟨_,_,e⟩⟩
    · exact .inl ⟨by omega,e⟩
    · exact .inr ⟨by omega,e⟩
  · rintro (⟨_,e⟩|⟨_,e⟩)
    · exact ⟨by omega,.inl ⟨by omega,e⟩⟩
    · exact ⟨by omega,.inr ⟨by omega,by omega,e⟩⟩
theorem three_blocks {k z x y : Nat} (hy : y ≤ k) (hz : z ≤ k+1) :
    runMult (z :: x :: y :: top (2*k)) =
      (if x+y+z ≤ k then 1 else 0) + (if x+y=k ∧ z ≤ y then 1 else 0)
      + (if y=k then 1 else 0) := by
  apply (scan_size _).unique
  have b : Size (fun w => y=k ∧ block z w = some (bars (y+1)))
      (if y=k then 1 else 0) := by
    apply (choice_size (y=k) (single z (y+1-z))).iff_of
    intro w
    rw [back_pure]
    exact ⟨fun ⟨e,_,h⟩ => ⟨e,h⟩,fun ⟨e,h⟩ => ⟨e,by omega,h⟩⟩
  apply ((three_a k z x y).disjoint_sum b (by
    rintro w ⟨_,h⟩ ⟨_,e⟩
    exact distinct_words _ _ _ _ (Option.some.inj (h.symm.trans e)))).iff_of
  intro w
  rw [scan_step]
  constructor
  · rintro ⟨v,hv,h⟩
    rcases (scan_two hy v).mp h with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact .inl ⟨i,hv⟩
    · exact .inr ⟨i,hv⟩
  · rintro (⟨i,e⟩|⟨i,e⟩)
    · exact ⟨_,e,(scan_two hy _).mpr (.inl ⟨i,rfl⟩)⟩
    · exact ⟨_,e,(scan_two hy _).mpr (.inr ⟨i,rfl⟩)⟩
end Roots

/- Roots.NextPatterns -/
namespace Roots
theorem tail_pos {x : Nat} {p : List Nat} (h : 0 < runMult (x::p)) :
    0 < runMult p := by
  obtain ⟨w,hw⟩ := (scan_size _).pos_iff.mp h
  obtain ⟨v,_,hv⟩ := (scan_step ..).mp hw
  exact (scan_size _).pos_iff.mpr ⟨v,hv⟩
theorem clip_cons {x : Nat} {p : List Nat} (h : clip (x::p) = x::p) :
    x ≤ cap (p.length+1) ∧ clip p = p := by
  rw [clip,List.cons.injEq] at h
  exact ⟨by omega,h.2⟩
theorem pure_first {k : Nat} {p : List Nat} (hl : p.length = 2*k+1)
    {w : Word} (hw : scan ((k+1) :: p) w = true) : w = bars (k+1) := by
  have hc := scan_cost hw
  rw [List.length_cons,hl] at hc
  have ht : spin ((2*k+1+1)/2) w ≠ none := by
    obtain ⟨u,hu,_⟩ := (scan_step ..).mp hw
    unfold block at hu
    rw [show (2*k+1+1)/2=k+1 by omega]
    intro h
    simp [h] at hu
  rw [start_forced hc ht,startWord,ite_eq_left (by omega),
      show (2*k+1+1)/2=k+1 by omega,List.append_nil]
theorem too_many {p : List Nat} (h : 1 < runMult p)
    (a : Word) (ha : ∀ w, scan p w = true → w = a) : False := by
  have s := scan_size p
  obtain ⟨w,hw⟩ := s.pos_iff.mp (by omega)
  have he := s.one_iff.mpr ⟨w,hw,fun v hv => (ha v hv).trans (ha w hw).symm⟩
  omega
theorem force_tail {k : Nat} {p : List Nat} (hl : p.length = 2*k)
    (hc : clip p = p) (hp : 0 < runMult p) (hh : holes p = k) :
    p = top (2*k) :=
  (hottest_even (c := 2*k) (by omega) p).mp ⟨hl,hc,hp,by omega⟩
theorem even_form {k : Nat} {p : List Nat} (h : Near (2*k+2) p) :
    ∃ x y, x ≤ k ∧ y ≤ k ∧ p = x :: y :: top (2*k) := by
  obtain ⟨hl,hc,hm,hh⟩ := h
  match p with
  | [] => simp at hl
  | [x] => simp at hl
  | x :: y :: p =>
    simp only [List.length_cons] at hl
    obtain ⟨hx,hc⟩ := clip_cons hc
    have hpos := tail_pos (Nat.zero_lt_of_lt hm)
    have hy := (show Valid (y::p) from runMult_valid hpos)
    rw [Valid,cap] at hy
    rw [List.length_cons,cap] at hx
    have hlt : x ≤ k := by
      apply Nat.le_of_not_lt
      intro h
      have : x = k+1 := by omega
      subst x
      exact too_many hm (bars (k+1)) fun _ hw => pure_first (k:=k) (by rw [List.length_cons]; omega) hw
    have hle : y ≤ k := by omega
    simp only [holes] at hh
    rw [ite_eq_right (by unfold cap; omega),ite_eq_right (by simp only [List.length_cons,cap]; omega)] at hh
    have hf : holes p = k := by omega
    exact ⟨x,y,hlt,hle,by rw [force_tail (k:=k) (by omega) (clip_cons hc).2 (tail_pos hpos) hf]⟩
theorem odd_form {k : Nat} {p : List Nat} (h : Near (2*k+3) p) :
    ∃ z x y, z ≤ k+1 ∧ x ≤ k ∧ y ≤ k ∧ p = z :: x :: y :: top (2*k) := by
  obtain ⟨hl,hc,hm,hh⟩ := h
  match p with
  | [] => simp at hl
  | [z] => simp at hl
  | [z,x] => simp at hl
  | z :: x :: y :: p =>
    simp only [List.length_cons] at hl
    have hv := runMult_valid (Nat.zero_lt_of_lt hm)
    simp only [Valid, List.length_cons, cap] at hv
    obtain ⟨hx,hc⟩ := clip_cons (clip_cons hc).2
    rw [List.length_cons,cap] at hx
    have hlt : x ≤ k := by
      apply Nat.le_of_not_lt
      intro h
      have : x = k+1 := by omega
      subst x
      apply too_many hm (single z (k+1-z))
      intro w hw
      obtain ⟨u,hu,ha⟩ := (scan_step ..).mp hw
      rw [pure_first (k:=k) (by rw [List.length_cons]; omega) ha,back_pure] at hu
      exact hu.2
    have hy : y ≤ k := by omega
    have hz : z ≤ k+1 := by omega
    simp only [holes] at hh
    rw [ite_eq_right (by unfold cap; omega),ite_eq_right (by simp only [List.length_cons,cap]; omega),ite_eq_right (by simp only [List.length_cons,cap]; omega)] at hh
    have hf : holes p = k := by omega
    have hp := tail_pos (tail_pos (tail_pos (Nat.zero_lt_of_lt hm)))
    exact ⟨z,x,y,hz,hlt,hy,by rw [force_tail (k:=k) (by omega) (clip_cons hc).2 hp hf]⟩
theorem near_even (k : Nat) (f : Nat → Bool) (p : List Nat) :
    NearTest (2*k+2) f p ↔ f 2 = true ∧ p = 0 :: k :: top (2*k) := by
  constructor
  · rintro ⟨h,hf⟩
    obtain ⟨x,y,_,hy,rfl⟩ := even_form h
    have hm := h.2.2.1
    rw [two_blocks hy] at hm hf
    have eq : y = k := by split at hm <;> split at hm <;> omega
    subst y
    rw [ite_eq_left (rfl : k=k)] at hm
    have hx : x = 0 := by split at hm <;> omega
    subst x
    simp at hf
    exact ⟨hf,rfl⟩
  · rintro ⟨hf,rfl⟩
    have hm : runMult (0 :: k :: top (2*k)) = 2 := by rw [two_blocks (Nat.le_refl k)]; simp
    unfold NearTest Near
    rw [hm]
    refine ⟨⟨by simp only [List.length_cons, top_length],?_,by decide,?_⟩,hf⟩
    · simp only [clip, List.length_cons,top_clip,top_length,cap]
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    · simp only [holes,top_holes]
      rw [ite_eq_right (by rw [cap,top_length]; omega),
          ite_eq_right (by rw [cap,List.length_cons,top_length]; omega)]
      omega
theorem odd_build {k x y z m : Nat} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k)
    (hm : 1 < m) (e : runMult (z :: x :: y :: top (2*k)) = m)
    {f : Nat → Bool} (h : f m = true) : NearTest (2*k+3) f (z :: x :: y :: top (2*k)) := by
  unfold NearTest Near
  rw [e]
  refine ⟨⟨by simp only [List.length_cons, top_length],?_,hm,?_⟩,h⟩
  · simp only [clip, List.length_cons,top_clip,top_length,cap]
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  · simp only [holes,top_holes]
    rw [ite_eq_right (by rw [cap,top_length]; omega),
        ite_eq_right (by rw [cap,List.length_cons,top_length]; omega),
        ite_eq_right (by rw [cap,List.length_cons,List.length_cons,top_length]; omega)]
    omega
theorem near_odd (k : Nat) (f : Nat → Bool) (p : List Nat) :
    NearTest (2*k+3) f p ↔
      (f 3 = true ∧ p = 0 :: 0 :: k :: top (2*k)) ∨
      ((f 2 = true ∧ ∃ i, i < k ∧ familyA k i = p) ∨
       (f 2 = true ∧ ∃ i, i < k ∧ familyB k i = p)) := by
  constructor
  · rintro ⟨h,hf⟩
    obtain ⟨z,x,y,hz,_,hy,rfl⟩ := odd_form h
    have hm := h.2.2.1
    rw [three_blocks hy hz] at hm hf
    by_cases e : y=k
    · subst y
      rw [ite_eq_left (rfl : k=k)] at hm
      have hx : x=0 := by split at hm <;> split at hm <;> omega
      subst x
      cases z with
      | zero =>
        left
        simp at hf
        exact ⟨hf,rfl⟩
      | succ i =>
        have hi : i<k := by split at hm <;> split at hm <;> omega
        simp [show ¬ k + (i+1) ≤ k by omega,show i+1 ≤ k by omega] at hf
        exact .inr (.inl ⟨hf,i,hi,rfl⟩)
    · rw [ite_eq_right e] at hm hf
      have he : x+y=k ∧ z=0 := by split at hm <;> split at hm <;> omega
      obtain ⟨hs,rfl⟩ := he
      simp [hs] at hf
      exact .inr (.inr ⟨hf,y,by omega,by unfold familyB; rw [show k-y=x by omega]⟩)
  · rintro (⟨hf,rfl⟩|⟨hf,i,hi,rfl⟩|⟨hf,i,hi,rfl⟩)
    · apply odd_build (by omega) (by omega) (by omega) (by decide) _ hf
      rw [three_blocks (by omega) (by omega)]
      simp
    · unfold familyA
      apply odd_build (by omega) (by omega) (by omega) (by decide) _ hf
      rw [three_blocks (by omega) (by omega)]
      simp [show ¬ k + (i+1) ≤ k by omega,show i+1 ≤ k by omega]
    · unfold familyB
      apply odd_build (by omega) (by omega) (by omega) (by decide) _ hf
      rw [three_blocks (by omega) (by omega)]
      simp [Nat.sub_add_cancel (Nat.le_of_lt hi), Nat.ne_of_lt hi]
end Roots

/- Roots.PairCount -/
namespace Roots
theorem extend_eq {x y : Nat} {u v : RunsPair}
    (e : extendPair x u = extendPair y v) : x = y ∧ u = v := by
  obtain ⟨hx, h1⟩ := List.cons.inj (congrArg Prod.fst e)
  have h2 := congrArg Prod.snd e
  exact ⟨hx, Prod.ext h1 h2⟩
theorem fits_cons {x y n : Nat} {p q : List Nat} {z : RunsPair} :
    fits (x :: p) q n (extendPair y z) ↔
      min y (cap (p.length + 1)) = x ∧ y - x ≤ n ∧ fits p q (n - (y-x)) z := by
  simp only [fits, extendPair, clip_cons_iff, List.sum_cons]
  constructor
  · rintro ⟨⟨hy, hp⟩, hq, le⟩
    have a := clipped_sum_le z.1
    have b := clipped_sum_le z.2
    rw [hp] at a
    rw [hq] at b
    exact ⟨hy, by omega, hp, hq, by omega⟩
  · rintro ⟨hy, h, hp, hq, le⟩
    exact ⟨⟨hy, hp⟩, hq, by omega⟩
theorem empty_left (q : List Nat) (hq : clip q = q) (n : Nat) :
    Size (fits [] q n) (ways (holes q + 1) n) := by
  let cell (i : Nat) (z : RunsPair) :=
    z.1 = [] ∧ clip z.2 = q ∧ z.2.sum = q.sum + i
  have cnt : ∀ i, i < n + 1 → Size (cell i) (ways (holes q) i) := by
    intro i _
    have h := clip_fibre q hq (q.sum + i)
    rw [shifted, ite_eq_left (by omega), Nat.add_sub_cancel_left] at h
    apply h.map (fun xs => ([], xs))
    · exact fun _ _ _ _ e => congrArg Prod.snd e
    · rintro ⟨xs, ys⟩
      constructor
      · rintro ⟨e, c, s⟩
        change xs = [] at e
        exact ⟨ys, ⟨c, s⟩, by rw [e]⟩
      · rintro ⟨zs, ⟨c, s⟩, e⟩
        cases e
        exact ⟨rfl, c, s⟩
  have sep : ∀ i j, i < n+1 → j < n+1 → ∀ z, cell i z → cell j z → i = j := by
    rintro i j _ _ z ⟨_, _, si⟩ ⟨_, _, sj⟩
    omega
  rw [ways_succ]
  apply (Size.indexed (n+1) cell (ways (holes q)) cnt sep).iff_of
  rintro ⟨xs, ys⟩
  simp only [fits, cell, List.sum_nil, Nat.zero_add]
  constructor
  · rintro ⟨e, c, s⟩
    cases xs with
    | cons x xs => simp [clip] at e
    | nil =>
      have le := clipped_sum_le ys
      rw [c] at le
      simp only [List.sum_nil, Nat.zero_add] at s
      exact ⟨ys.sum - q.sum, by omega, rfl, c, by omega⟩
  · rintro ⟨i, hi, rfl, c, e⟩
    exact ⟨rfl, c, by simp only [List.sum_nil, Nat.zero_add]; omega⟩
theorem pair_excess (p q : List Nat) (hp : clip p = p) (hq : clip q = q) (n : Nat) :
    Size (fits p q n) (ways (holes p + holes q + 1) n) := by
  induction p generalizing n with
  | nil =>
    rw [holes, Nat.zero_add]
    exact empty_left q hq n
  | cons x p ih =>
    obtain ⟨hx, hp⟩ := clip_cons_iff.mp hp
    by_cases eq : x = cap (p.length + 1)
    · rw [holes, ite_eq_left eq, show holes p + 1 + holes q = holes p + holes q + 1 by omega,
        ways_succ]
      let cell (i : Nat) (y : RunsPair) :=
        ∃ z, fits p q i z ∧ extendPair (x + (n-i)) z = y
      have cnt : ∀ i, i < n+1 → Size (cell i) (ways (holes p + holes q + 1) i) := by
        intro i _
        apply (ih hp i).map (extendPair (x + (n-i)))
        · exact fun _ _ _ _ e => (extend_eq e).2
        · exact fun _ => Iff.rfl
      have sep : ∀ i j, i < n+1 → j < n+1 → ∀ y, cell i y → cell j y → i = j := by
        rintro i j hi hj y ⟨u, _, rfl⟩ ⟨v, _, e⟩
        have := (extend_eq e).1
        omega
      apply (Size.indexed (n+1) cell (ways (holes p + holes q + 1)) cnt sep).iff_of
      rintro ⟨xs, ys⟩
      constructor
      · intro h
        cases xs with
        | nil => simp [fits, clip] at h
        | cons y xs =>
          obtain ⟨hy, hi, hz⟩ := (fits_cons (z := (xs, ys)) (y := y)).mp h
          refine ⟨n - (y-x), by omega, (xs, ys), hz, ?_⟩
          rw [show x + (n - (n - (y-x))) = y by omega]
          rfl
      · rintro ⟨i, hi, z, hz, e⟩
        rw [← e]
        apply fits_cons.mpr
        refine ⟨by omega, by omega, ?_⟩
        rw [show n - (x + (n - i) - x) = i by omega]
        exact hz
    · rw [holes, ite_eq_right eq, Nat.add_zero]
      apply (ih hp n).map (extendPair x)
      · exact fun _ _ _ _ e => (extend_eq e).2
      · rintro ⟨xs, ys⟩
        constructor
        · intro h
          cases xs with
          | nil => simp [fits, clip] at h
          | cons y xs =>
            obtain ⟨hy, _, hz⟩ := (fits_cons (z := (xs, ys)) (y := y)).mp h
            have e : y = x := by omega
            rw [e, Nat.sub_self, Nat.sub_zero] at hz
            exact ⟨(xs, ys), hz, by rw [e]; rfl⟩
        · rintro ⟨z, hz, e⟩
          rw [← e]
          exact fits_cons.mpr ⟨hx, by omega, by simpa using hz⟩
theorem pair_fibre (p q : List Nat) (hp : clip p = p) (hq : clip q = q) (t : Nat) :
    Size (fun z : List Nat × List Nat => (clip z.1, clip z.2) = (p, q) ∧
      z.1.sum + z.2.sum ≤ t) (shifted (holes p + holes q + 1) (p.sum + q.sum) t) := by
  unfold shifted
  split
  · rename_i h
    apply (pair_excess p q hp hq (t - (p.sum + q.sum))).iff_of
    intro z
    rw [fits, Nat.add_sub_of_le h, Prod.mk.injEq, and_assoc]
  · rename_i h
    refine ⟨[], ⟨by simp, ?_⟩, rfl⟩
    intro z
    simp only [List.not_mem_nil, false_iff, Prod.mk.injEq]
    rintro ⟨⟨c, d⟩, le⟩
    have a := clipped_sum_le z.1
    have b := clipped_sum_le z.2
    rw [c] at a
    rw [d] at b
    omega
end Roots

/- Roots.Census -/
namespace Roots
variable {mult : Nat → Map → Nat}
  (sm : ∀ {m : Nat} {g : Map}, Side m g → Size (SR m g) (mult m g))
include sm
theorem size_condition (N : Nat) (a : Nat → Nat)
    (P : Nat → Prop) (B : Nat → Map → Prop)
    (s : ∀ m, Size (fun u => Side m u ∧ P (mult m u)) (a m))
    (path : ∀ g, B N g → Path N g)
    (spec : ∀ g k, Size (Root N g) k → (B N g ↔ P k))
    (prod : ∀ i j, P (i*j) ↔ P i ∧ P j) :
    Size (B N) (convolution N a) := by
  apply size_convolution N join (fun m u => Side m u ∧ P (mult m u)) B a s
  · intro g
    constructor
    · intro h
      obtain ⟨l, r, u, v, hlr, hu, hv, rfl⟩ := path_split (path g h)
      have count := size_join hlr hu hv (sm hu) (sm hv)
      obtain ⟨hx, hy⟩ := (prod _ _).mp ((spec _ _ count).mp h)
      exact ⟨l, r, u, v, hlr, ⟨hu, hx⟩, ⟨hv, hy⟩, rfl⟩
    · rintro ⟨l, r, u, v, hlr, ⟨hu, hx⟩, ⟨hv, hy⟩, rfl⟩
      have count := size_join hlr hu hv (sm hu) (sm hv)
      exact (spec _ _ count).mpr ((prod _ _).mpr ⟨hx, hy⟩)
  · intro _ _ _ _ _ _ _ _ hl hu hv hl' hu' hv'
    exact join_inj hl hu.1 hv.1 hl' hu'.1 hv'.1
theorem size_distinct (N : Nat) (a : Nat → Nat)
    (s : ∀ m, Size (sideDistinct mult m) (a m)) :
    Size (distinct N) (convolution N a) := by
  apply size_condition sm N a (fun k => 0 < k) distinct s
  · rintro _ ⟨f, hf, rfl⟩
    exact hf.square
  · exact fun _ _ h => h.pos_iff.symm
  · intro i j
    exact ⟨fun h => ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,
      fun h => Nat.mul_pos h.1 h.2⟩
theorem size_uniqueRoot (N : Nat) (a : Nat → Nat)
    (s : ∀ m, Size (sideUnique mult m) (a m)) :
    Size (uniqueRoot N) (convolution N a) := by
  apply size_condition sm N a (fun k => k = 1) uniqueRoot s
  · rintro _ ⟨f, ⟨hf, rfl⟩, _⟩
    exact hf.square
  · exact fun _ _ h => h.one_iff.symm
  · intro i j
    change i * j = 1 ↔ i = 1 ∧ j = 1
    constructor
    · intro h
      have pos : 0 < i * j := by omega
      have := Nat.pos_of_mul_pos_right pos
      have := Nat.pos_of_mul_pos_left pos
      have := Nat.le_of_dvd pos (Nat.dvd_mul_right i j)
      have := Nat.le_of_dvd pos (Nat.dvd_mul_left j i)
      omega
    · rintro ⟨rfl, rfl⟩
      rfl
omit sm in
theorem size_pair (N i j : Nat) (a : Nat → Nat → Nat)
    (si : ∀ m, Size (sideExact mult m i) (a m i))
    (sj : ∀ m, Size (sideExact mult m j) (a m j)) :
    Size (pairTarget mult N i j) (crossSum N (fun m => a m i) (fun m => a m j)) := by
  apply size_crossSum N join (fun m => sideExact mult m i) (fun m => sideExact mult m j)
    (fun n => pairTarget mult n i j) _ _ si sj (fun _ => Iff.rfl)
  intro _ _ _ _ _ _ _ _ hl hu hv hl' hu' hv'
  exact join_inj hl hu.1 hv.1 hl' hu'.1 hv'.1
theorem size_exactRoots (N k : Nat) (hk : 0 < k) (a : Nat → Nat → Nat)
    (s : ∀ m i, 0 < i → Size (sideExact mult m i) (a m i)) :
    Size (exactRoots N k) (exactCensus N k a) := by
  let P (d : Nat) (g : Map) := (d + 1 ∣ k) ∧ pairTarget mult N (d + 1) (k / (d + 1)) g
  let count (d : Nat) := if d + 1 ∣ k then
    crossSum N (fun m => a m (d + 1)) (fun m => a m (k / (d + 1))) else 0
  have cls : ∀ d, d < k → Size (P d) (count d) := by
    intro d hd
    by_cases h : d + 1 ∣ k
    · have hj : 0 < k / (d + 1) := Nat.div_pos (by omega) (by omega)
      simp only [count, h, ↓reduceIte]
      apply (size_pair N (d + 1) (k / (d + 1)) a
        (fun m => s m _ (by omega)) (fun m => s m _ hj)).iff_of
      intro g
      exact ⟨And.right, fun q => ⟨h, q⟩⟩
    · exact ⟨[], ⟨by simp, by simp [P, h]⟩, by simp [count, h]⟩
  have sep : ∀ i j, i < k → j < k → ∀ g, P i g → P j g → i = j := by
    rintro i j _ _ g ⟨_, l, r, u, v, hlr, ⟨hu, ei⟩, ⟨hv, _⟩, e⟩
        ⟨_, l', r', u', v', hlr', ⟨hu', ej⟩, ⟨hv', _⟩, e'⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := join_inj hlr hu hv hlr' hu' hv' (e.symm.trans e')
    omega
  apply (Size.indexed k P count cls sep).iff_of
  intro g
  constructor
  · intro h
    change Size (Root N g) k at h
    obtain ⟨f, hf, ef⟩ := h.pos_iff.mp hk
    have pg : Path N g := ef ▸ hf.square
    obtain ⟨l, r, u, v, hlr, hu, hv, rfl⟩ := path_split pg
    have e := h.unique (size_join hlr hu hv (sm hu) (sm hv))
    have div : mult l u ∣ k := e.symm ▸ Nat.dvd_mul_right (mult l u) (mult r v)
    have le := Nat.le_of_dvd hk div
    have pos : 0 < mult l u := Nat.pos_of_mul_pos_right (e ▸ hk : 0 < mult l u * mult r v)
    refine ⟨mult l u - 1, by omega, ?_⟩
    unfold P
    rw [Nat.sub_add_cancel pos]
    refine ⟨div, l, r, u, v, hlr, ⟨hu, rfl⟩, ⟨hv, ?_⟩, rfl⟩
    rw [e, Nat.mul_div_cancel_left _ pos]
  · rintro ⟨d, _, div, l, r, u, v, hlr, ⟨hu, ei⟩, ⟨hv, ej⟩, rfl⟩
    have countRoots := size_join hlr hu hv (sm hu) (sm hv)
    rw [ei, ej, Nat.mul_div_cancel' div] at countRoots
    exact countRoots
end Roots

/- Roots.Gap -/
namespace Roots
theorem charge_false (w : List Bool) :
    cost (w ++ [false]) = cost w + 1 := by
  simp [cost, ones, List.count_append, Nat.add_right_comm]
theorem charge_true (w : List Bool) :
    cost (w ++ [true]) = cost w + 2 := by
  simp [cost, ones, List.count_append]
  omega
theorem flat_accept {g : Map} (m : Nat) (hg : ∀ i, i ≤ m → g i = 0)
    (w : List Bool) (hw : cost w = m) : accept g m w = true := by
  induction m generalizing w with
  | zero =>
    have he : w = [] := by
      cases w with
      | nil => rfl
      | cons b w => cases b <;> simp [cost_false, cost_true] at hw
    simp [he, accept]
  | succ m ih =>
    have e : edge g m = false := by simp [edge, hg m (by omega), hg (m+1) (by omega)]
    have hz : ∀ i, i ≤ m → g i = 0 := fun i hi => hg i (by omega)
    match w with
    | [] => simp [cost, ones] at hw
    | false :: w =>
      rw [cost_false] at hw
      simp [accept, e, ih hz w (by omega)]
    | true :: w =>
      rw [cost_true] at hw
      rw [accept, e]
      apply ih hz
      rw [charge_false]
      omega
theorem mult_zero (m : Nat) : mult m (fun _ => 0) = D m := by
  unfold mult good
  rw [Nat.sub_zero, List.filter_eq_self.mpr, tiles_length]
  exact fun w hw => flat_accept m (fun _ _ => rfl) w ((tiles_lists m).2 w |>.mp hw)
theorem must_rise {g : Map} (hg : g 0 = 0) {m : Nat} (hp : 0 < g m) :
    ∃ i : Nat, ∀ w : List Bool, accept g m w = true → w[i]? = some true := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : g m < g (m+1)
    · refine ⟨0, fun w hw => ?_⟩
      match w with
      | [] => simp [accept] at hw
      | false :: w => simp [accept, edge, h] at hw
      | true :: w => rfl
    · obtain ⟨i, hi⟩ := ih (by omega)
      have e : edge g m = false := by simp [edge, h]
      refine ⟨i+1, fun w hw => ?_⟩
      match w with
      | [] => simp [accept] at hw
      | false :: w =>
        simp [accept, e] at hw
        exact hi w hw
      | true :: w =>
        rw [accept, e] at hw
        have h' := hi _ hw
        rw [List.getElem?_cons_succ]
        by_cases lt : i < w.length
        · rwa [List.getElem?_append_left lt] at h'
        · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at h'
          split at h' <;> contradiction
theorem erase_rise {w : List Bool} {i : Nat} (h : w[i]? = some true) :
    cost w = cost (w.eraseIdx i) + 2 ∧ (w.eraseIdx i).insertIdx i true = w := by
  induction i generalizing w with
  | zero =>
    cases w with
    | nil => simp at h
    | cons b w =>
      have : b = true := Option.some.inj h
      simp [this, cost_true]
  | succ i ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.getElem?_cons_succ] at h
      obtain ⟨hc, he⟩ := ih h
      rw [List.eraseIdx_cons_succ, List.insertIdx_succ_cons, he]
      cases b <;> simp only [cost_false, cost_true, hc, and_true] <;> omega
theorem good_size (m : Nat) (g : Map) :
    Size (fun w => cost w = m - g m ∧ accept g m w = true) (mult m g) := by
  refine ⟨good m g, ⟨?_, ?_⟩, rfl⟩
  · exact List.Pairwise.filter _ (tiles_lists _).1
  · intro w
    rw [good, List.mem_filter, (tiles_lists _).2]
theorem mult_gap {m : Nat} {g : Map} (h : Side m g) (hp : 0 < g m) :
    mult m g + D (m - g m - 1) ≤ D (m - g m) := by
  obtain ⟨i, hi⟩ := must_rise h.2.1 hp
  have hm : 0 < m := by
    have := h.2.1
    by_cases h' : 0 < m
    · exact h'
    have : m = 0 := by omega
    subst m
    omega
  have hc := h.2.2 m hm
  have sz := good_size m g
  generalize he : m - g m = c at sz ⊢
  match c with
  | 0 => omega
  | 1 =>
    have hz : mult m g = 0 := by
      by_cases h' : mult m g = 0
      · exact h'
      exfalso
      obtain ⟨w, hw, ha⟩ := sz.pos_iff.mp (by omega)
      have := (erase_rise (hi w ha)).1
      omega
    simp [hz, D]
  | n+2 =>
    let P (v : List Bool) := ∃ w : List Bool,
      (cost w = n + 2 ∧ accept g m w = true) ∧ w.eraseIdx i = v
    have hp' : Size P (mult m g) := by
      apply sz.map (fun w => w.eraseIdx i) _ (fun _ => Iff.rfl)
      intro x y hx hy hxy
      have ex := (erase_rise (hi x hx.2)).2
      have ey := (erase_rise (hi y hy.2)).2
      rw [hxy, ey] at ex
      exact ex.symm
    have tn : Size (fun v => cost v = n) (D n) :=
      ⟨tiles n, tiles_lists n, tiles_length n⟩
    have bound : mult m g ≤ D n := by
      apply hp'.le tn
      rintro _ ⟨w, ⟨hw, ha⟩, rfl⟩
      have := (erase_rise (hi w ha)).1
      omega
    rw [D.eq_3, show n+2-1 = n+1 by omega]
    omega
theorem ramp_side {c : Nat} (hc : 0 < c) (t : Nat) : Side (c+t) (ramp c t) := by
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i hi => ?_⟩, ?_, fun i hi => ?_⟩ <;>
    unfold ramp <;> omega
theorem rises_append (t : Nat) (w : List Bool) :
    rises t (w ++ [true]) ↔ rises t w := by
  induction t generalizing w with
  | zero => simp [rises]
  | succ t ih =>
    match w with
    | [] => cases t <;> simp [rises]
    | false :: w => simp [rises]
    | true :: w => simp [rises, ih]
theorem ramp_accept {g : Map} {c : Nat} (hc : 0 < c)
    (hz : ∀ i, i ≤ c → g i = 0) (t : Nat) (he : ∀ i, i < t → edge g (c+i) = true)
    (w : List Bool) (hw : cost w = c) :
    accept g (c+t) w = true ↔ rises t w := by
  induction t generalizing w with
  | zero => simp [rises, flat_accept c hz w hw]
  | succ t ih =>
    have e := he t (Nat.lt_succ_self _)
    rw [← Nat.add_assoc]
    match w with
    | [] => simp [cost, ones] at hw; omega
    | false :: w => simp [rises, accept, e]
    | true :: w =>
      rw [accept, e, rises, ← rises_append t w]
      apply ih (fun i hi => he i (by omega))
      rw [charge_true, ← cost_true, hw]
theorem ramp_size (c t : Nat) :
    Size (fun w => cost w = c ∧ rises t w) (rampCount c t) := by
  induction t generalizing c with
  | zero =>
    refine ⟨tiles c, ⟨(tiles_lists _).1, ?_⟩, ?_⟩
    · intro w; simp [rises, (tiles_lists c).2]
    · simp [rampCount, tiles_length]
  | succ t ih =>
    match c with
    | 0 =>
      refine ⟨[[]], ⟨by simp, fun w => ?_⟩, ?_⟩
      · match w with
        | [] => simp [cost, ones, rises]
        | false :: w => simp [cost_false]
        | true :: w => simp [cost_true]
      · simp [rampCount, show ¬ 2*(t+1) ≤ 0 by omega]
    | 1 =>
      refine ⟨[], ⟨by simp, fun w => ?_⟩, ?_⟩
      · match w with
        | [] => simp [cost, ones]
        | false :: w => simp [rises]
        | true :: w => simp [cost_true]
      · simp [rampCount, show ¬ 2*(t+1) ≤ 1 by omega]
    | n+2 =>
      have h : rampCount (n+2) (t+1) = rampCount n t := by
        unfold rampCount
        simp only [show n+2-2*(t+1) = n-2*t by omega, Nat.add_mod_right,
          show (2*(t+1) ≤ n+2) ↔ (2*t ≤ n) by omega]
      rw [h]
      apply (ih n).map (true :: ·) (fun x y _ _ he => (List.cons.inj he).2)
      intro w
      match w with
      | [] => simp [cost, ones]
      | false :: w => simp [rises]
      | true :: w => simp [rises, cost_true]
theorem mult_ramp {c : Nat} (hc : 0 < c) (t : Nat) :
    mult (c+t) (ramp c t) =
      if 2*t ≤ c then D (c-2*t) else if c%2 = 0 then 1 else 0 := by
  have sz := good_size (c+t) (ramp c t)
  have he : c+t - ramp c t (c+t) = c := by unfold ramp; omega
  rw [he] at sz
  apply sz.unique
  apply (ramp_size c t).iff_of
  intro w
  by_cases hw : cost w = c
  · have hz : ∀ i, i ≤ c → ramp c t i = 0 := by intro i hi; unfold ramp; omega
    have ed : ∀ i, i < t → edge (ramp c t) (c+i) = true := by
      intro i hi
      unfold edge ramp
      exact decide_eq_true (by omega)
    rw [ramp_accept hc hz t ed w hw]
  · simp [hw]
theorem gap_ramp (n : Nat) : gapTarget (n+3) = ramp (n+2) 1 := by
  funext i
  unfold gapTarget ramp
  split <;> omega
theorem gapTarget_side (n : Nat) : Side (n+3) (gapTarget (n+3)) := by
  rw [gap_ramp]
  exact ramp_side (c := n+2) (by omega) 1
theorem sharp_gap (n : Nat) : mult (n+3) (gapTarget (n+3)) = D n := by
  rw [gap_ramp]
  simpa [show 2 ≤ n+2 by omega] using mult_ramp (c := n+2) (by omega) 1
end Roots

/- Roots.Results -/
namespace Roots
theorem distinct_formula (N : Nat) : Size (distinct N) (distinctCount N) := by
  apply size_distinct (mult := mult) side_size
  intro m
  change Size (fun u => Side m u ∧ 0 < mult m u) _
  simpa only [decide_eq_true_eq] using
    sideCount_size (fun k => decide (0 < k)) m
theorem unique_formula (N : Nat) : Size (uniqueRoot N) (uniqueCount N) := by
  apply size_uniqueRoot (mult := mult) side_size
  intro m
  change Size (fun u => Side m u ∧ mult m u = 1) _
  simpa only [decide_eq_true_eq] using
    sideCount_size (fun k => decide (k = 1)) m
theorem distribution_formula (N k : Nat) (hk : 0 < k) :
    Size (exactRoots N k) (distribution N k) := by
  apply size_exactRoots (mult := mult) side_size N k hk
  intro m i _
  change Size (fun u => Side m u ∧ mult m u = i) _
  simpa only [decide_eq_true_eq] using
    sideCount_size (fun t => decide (t = i)) m
variable {N m k a b l r : Nat} {u v g : Map}
theorem fibre_formula (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) :
    Size (Root N (join N l r u v)) (mult l u * mult r v) :=
  size_join h hu hv (side_size hu) (side_size hv)
theorem fibre_exists (p : Path N g) : ∃ k, Size (Root N g) k := by
  obtain ⟨l,r,u,v,h,hu,hv,rfl⟩ := path_split p
  exact ⟨_,fibre_formula h hu hv⟩
theorem projection (h : a+b ≤ N) :
    Path N (proj a (N-b)) ∧ proj a (N-b) 0 = a ∧ proj a (N-b) N = N-b ∧
    Size (Root N (proj a (N-b))) (D a * D b) := by
  have pf := fibre_formula h (zero_side a) (zero_side b)
  rw [mult_zero, mult_zero, join_zero h] at pf
  exact ⟨(join_zero h) ▸ join_path h (zero_side a) (zero_side b),
    by unfold proj; omega, by unfold proj; omega, pf⟩
theorem side_bound (h : Side m u) :
    mult m u ≤ D (m-u m) ∧ (mult m u = D (m-u m) ↔ u = fun _ => 0) := by
  by_cases hu : 0 < u m
  · have gap := mult_gap h hu
    have := D_pos (m-u m-1)
    refine ⟨by omega, fun _ => by omega, ?_⟩
    intro e
    rw [e] at hu
    contradiction
  · have e : u = fun _ => 0 := by
      funext i
      rcases Nat.le_total i m with hi|hi
      · have := (h.1.diff hi).1; omega
      · rw [h.1.stop i hi]; omega
    simp [e, mult_zero]
theorem mul_sharp {x y A B : Nat} (hx : x ≤ A) (hy : y ≤ B)
    (ha : 0 < A) (hb : 0 < B) (he : x*y = A*B) : x = A ∧ y = B := by
  constructor
  · apply Classical.byContradiction
    intro lt
    have := Nat.mul_le_mul_left x hy
    have := Nat.mul_lt_mul_of_pos_right (show x < A by omega) hb
    omega
  · apply Classical.byContradiction
    intro lt
    have := Nat.mul_le_mul_right y hx
    have := Nat.mul_lt_mul_of_pos_left (show y < B by omega) ha
    omega
theorem image_extremum (p : Path N g) (s : Size (Root N g) k) :
    k ≤ D (g 0) * D (N-g N) ∧
    (k = D (g 0) * D (N-g N) ↔ g = proj (g 0) (g N)) := by
  obtain ⟨l,r,u,v,h,hu,hv,rfl⟩ := path_split p
  obtain ⟨hl,hr⟩ := join_ends h hu hv
  have hn : join N l r u v N = N-(r-v r) := by
    have := (join_path h hu hv).bound N
    omega
  rw [s.unique (fibre_formula h hu hv), hl, hr, hn]
  obtain ⟨au,eu⟩ := side_bound hu
  obtain ⟨av,ev⟩ := side_bound hv
  refine ⟨Nat.mul_le_mul au av, ?_, ?_⟩
  · intro e
    obtain ⟨i,j⟩ := mul_sharp au av (D_pos _) (D_pos _) e
    rw [eu.mp i, ev.mp j, Nat.sub_zero, Nat.sub_zero, join_zero h]
  · intro e
    have bnd : l-u l + (r-v r) ≤ N := by omega
    exact (fibre_formula h hu hv).unique (e.symm ▸ (projection bnd).2.2.2)
theorem defect_le (p : Path N g) : defect N g ≤ N := by
  have := p.diff (Nat.zero_le N)
  have := p.bound N
  unfold defect
  omega
theorem rank_extremum (p : Path N g) (s : Size (Root N g) k) :
    k ≤ D (defect N g) ∧ (k = D (defect N g) ↔
      g = proj (g 0) (g N) ∧ (g 0 = 0 ∨ g N = N)) := by
  obtain ⟨le,eq⟩ := image_extremum p s
  have hd := D_mul (g 0) (N-g N)
  have := p.bound N
  unfold defect
  refine ⟨Nat.le_trans le hd, fun he => ?_, ?_⟩
  · have := (D_mul_eq (g 0) (N-g N)).mp (by omega)
    exact ⟨eq.mp (by omega), by omega⟩
  · rintro ⟨gproj,endpoint⟩
    exact (eq.mpr gproj).trans ((D_mul_eq _ _).mpr (by omega))
theorem rank_attained (h : a ≤ N) :
    Path N (proj a N) ∧ defect N (proj a N) = a ∧ Size (Root N (proj a N)) (D a) := by
  obtain ⟨hp,hl,hr,hs⟩ := projection (a:=a) (b:=0) (N:=N) h
  simp only [Nat.sub_zero] at hl hr
  refine ⟨hp, ?_, ?_⟩
  · unfold defect
    rw [hl, hr]; omega
  · simpa [D] using hs
theorem global_extremum (p : Path N g) (s : Size (Root N g) k) :
    k ≤ D N ∧ (k = D N ↔ N ≤ 1 ∨ g = (fun _ => 0) ∨ g = (fun _ => N)) := by
  obtain ⟨le,eq⟩ := rank_extremum p s
  by_cases small : N ≤ 1
  · have idem : g = proj (g 0) (g N) := by
      funext i
      have hn := p.diff (Nat.zero_le N)
      have := p.bound N
      unfold proj
      by_cases hi : i = 0
      · rw [hi]; omega
      · rw [p.stop i (by omega)]; omega
    have e := (image_extremum p s).2.mpr idem
    have h0 := p.bound 0
    have hN := p.bound N
    have d (j : Nat) (hj : j ≤ 1) : D j = 1 := by
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl
    rw [d (g 0) (by omega), d (N-g N) (by omega)] at e
    simp [e, small, d N small]
  have dh := defect_le p
  have strict (h : defect N g < N) : k < D N :=
    Nat.lt_of_le_of_lt le (D_lt h (by omega))
  have hle : k ≤ D N := by
    rcases Nat.eq_or_lt_of_le dh with e|e
    · rwa [← e]
    · exact Nat.le_of_lt (strict e)
  refine ⟨hle, fun he => ?_, ?_⟩
  · have e : defect N g = N := by
      rcases Nat.eq_or_lt_of_le dh with e|e
      · exact e
      · have := strict e; omega
    obtain ⟨hg,ha⟩ := eq.mp (he.trans (congrArg D e.symm))
    have hb := p.bound N
    unfold defect at e
    right
    rcases ha with h|h
    · left; rw [hg]; funext i; unfold proj; omega
    · right; rw [hg]; funext i; unfold proj; omega
  · intro h
    have hx : defect N g = N ∧ g = proj (g 0) (g N) ∧ (g 0 = 0 ∨ g N = N) := by
      rcases h with h|h|h
      · contradiction
      · rw [h]; simp [defect, proj, funext_iff]
      · rw [h]; simp [defect, proj, funext_iff]; intro i; omega
    exact (eq.mpr hx.2).trans (congrArg D hx.1)
theorem reduction (h : Side m u) (hu : u ≠ (fun _ => 0)) :
    mult m u = 0 ∨ (2 ≤ m-u m ∧ mult m u ≤ D (m-u m-2)) := by
  have hp : 0 < u m := by
    apply Nat.pos_of_ne_zero
    intro he
    apply hu
    funext i
    rcases Nat.le_total i m with e|e
    · have := (h.1.diff e).1; omega
    · rw [h.1.stop i e, he]
  have gap := mult_gap h hp
  generalize m-u m = c at *
  match c with
  | 0 => simp [D] at gap; omega
  | 1 => simp [D] at gap; omega
  | c+2 =>
    rw [D.eq_3] at gap
    rw [show c+2-1=c+1 by omega] at gap
    right
    rw [show c+2-2=c by omega]
    omega
theorem reduce_pair (hu : Side l u) (hv : Side r v) (ne : u ≠ fun _ => 0) :
    mult l u * mult r v = 0 ∨
    (2 ≤ l-u l + (r-v r) ∧ mult l u * mult r v ≤ D (l-u l + (r-v r)-2)) := by
  rcases reduction hu ne with h|⟨h,h'⟩
  · left; simp [h]
  right
  refine ⟨by omega, ?_⟩
  rw [show l-u l + (r-v r)-2 = l-u l-2 + (r-v r) by omega]
  exact Nat.le_trans (Nat.mul_le_mul h' (side_bound hv).1) (D_mul _ _)
theorem nonprojection_bound (p : Path N g) (s : Size (Root N g) k)
    (ne : g ≠ proj (g 0) (g N)) :
    k = 0 ∨ (2 ≤ defect N g ∧ k ≤ D (defect N g-2)) := by
  obtain ⟨l,r,u,v,h,hu,hv,rfl⟩ := path_split p
  obtain ⟨hl,hr⟩ := join_ends h hu hv
  unfold defect
  rw [s.unique (fibre_formula h hu hv),hl,hr]
  by_cases eu : u = (fun _ => 0)
  · have ev : v ≠ fun _ => 0 := by
      intro ev
      apply ne
      rw [eu, ev, join_zero h, (projection h).2.1, (projection h).2.2.1]
    rw [Nat.mul_comm, Nat.add_comm (l-u l)]
    exact reduce_pair hv hu ev
  · exact reduce_pair hu hv eu
theorem nonprojection_sharp (n : Nat) (h : n+3 ≤ N) :
    ∃ g, Path N g ∧ defect N g = n+2 ∧ g ≠ proj (g 0) (g N) ∧
      Size (Root N g) (D n) := by
  have hc : n+3+0 ≤ N := h
  have hp := gapTarget_side n
  have hz := zero_side 0
  have pg := join_path hc hp hz
  have hs := fibre_formula hc hp hz
  rw [sharp_gap, mult_zero, D.eq_1, Nat.mul_one] at hs
  obtain ⟨hl,hr⟩ := join_ends hc hp hz
  refine ⟨_,pg,?_,?_,hs⟩
  · unfold defect
    rw [hl,hr]
    simp [gapTarget]
  · intro e
    have eq := (image_extremum pg hs).2.mpr e
    rw [hl,hr] at eq
    simp [gapTarget, D.eq_1] at eq
    have := D_lt (a:=n) (b:=n+2) (by omega) (by omega)
    omega
end Roots

/- Roots.PairJoin -/
namespace Roots
theorem layer_of_length {x : List Nat} {a : Nat} (hx : x.length = a) :
    layer a x.sum (fromRuns x) := hx ▸ layer_runs x
theorem assemble_inj {a b t : Nat} {test : Nat → Bool}
    (z w : List Nat × List Nat) (hz : Raw a b t test z) (hw : Raw a b t test w)
    (e : assemble a b t z = assemble a b t w) : z = w := by
  obtain ⟨hx,hy,hs,_⟩ := hz
  obtain ⟨hu,hv,hr,_⟩ := hw
  have h : a+z.1.sum+(b+z.2.sum) ≤ a+b+t := by omega
  have h' : a+w.1.sum+(b+w.2.sum) ≤ a+b+t := by omega
  obtain ⟨hl,hr',ex,ey⟩ := join_inj h (layer_of_length hx).1 (layer_of_length hy).1
    h' (layer_of_length hu).1 (layer_of_length hv).1 e
  exact Prod.ext (runs_inj (hx.trans hu.symm) (by omega) ex)
    (runs_inj (hy.trans hv.symm) (by omega) ey)
theorem assemble_full {a b t : Nat} {test : Nat → Bool}
    {z : List Nat × List Nat} (hz : Raw a b t test z) :
    Full a b t test (assemble a b t z) := by
  obtain ⟨hx,hy,hs,hk⟩ := hz
  have h : a+z.1.sum+(b+z.2.sum) ≤ a+b+t := by omega
  obtain ⟨hu,hu'⟩ := layer_of_length hx
  obtain ⟨hv,hv'⟩ := layer_of_length hy
  have p := join_path h hu hv
  obtain ⟨hl,hr⟩ := join_ends h hu hv
  have f := fibre_formula h hu hv
  have mx := runs_mult z.1
  have my := runs_mult z.2
  rw [hx] at mx
  rw [hy] at my
  rw [mx,my] at f
  unfold Full assemble
  refine ⟨p, ?_, ?_, _, f, hk⟩
  · rw [hl,hu',Nat.add_sub_cancel]
  · have := p.bound (a+b+t)
    rw [hv'] at hr
    omega
theorem assemble_onto {a b t : Nat} {test : Nat → Bool} {g : Map}
    (pg : Full a b t test g) : ∃ z, Raw a b t test z ∧ assemble a b t z = g := by
  obtain ⟨p,h0,hN,k,s,hk⟩ := pg
  obtain ⟨l,r,u,v,h,hu,hv,rfl⟩ := path_split p
  obtain ⟨hl,hr⟩ := join_ends h hu hv
  have := hu.1.bound l
  have := hv.1.bound r
  have el : a + u l = l := by omega
  have er : b + v r = r := by omega
  have lu : layer a (u l) u := by rw [layer, el]; exact ⟨hu,rfl⟩
  have lv : layer b (v r) v := by rw [layer, er]; exact ⟨hv,rfl⟩
  obtain ⟨x,hx,sx,ex⟩ := runs_onto lu
  obtain ⟨y,hy,sy,ey⟩ := runs_onto lv
  refine ⟨(x,y), ⟨hx,hy,?_,?_⟩, ?_⟩
  · change x.sum + y.sum ≤ t
    omega
  · change test (runMult x * runMult y) = true
    rw [← runs_mult, ← runs_mult, hx, hy, sx, sy, el, er, ex, ey,
      ← s.unique (fibre_formula h hu hv)]
    exact hk
  · simp only [assemble, sx, sy, el, er, ex, ey]
theorem full_size {a b t k : Nat} {test : Nat → Bool} (s : Size (Raw a b t test) k) :
    Size (Full a b t test) k := by
  apply s.map (assemble a b t) assemble_inj
  intro g
  constructor
  · exact assemble_onto
  · rintro ⟨z,hz,rfl⟩
    exact assemble_full hz
end Roots

/- Roots.Joint -/
namespace Roots
theorem pair_list (a b : Nat) (test : Nat → Bool) :
    Lists (fun z : Pair => z.1.length = a ∧ z.2.length = b ∧ clip z.1 = z.1 ∧
      clip z.2 = z.2 ∧ test (runMult z.1 * runMult z.2) = true) (pairs a b test) := by
  constructor
  · apply List.Pairwise.filter
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (congrArg Prod.snd eq)) (patterns_lists b).1
    · refine List.Pairwise.imp_of_mem ?_ (patterns_lists a).1
      intro x y _ _ ne z hz t ht eq
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      exact ne (congrArg Prod.fst eq)
  · rintro ⟨x,y⟩
    simp [pairs,pool,List.mem_flatMap,(patterns_lists a).2,(patterns_lists b).2,
      and_assoc,and_left_comm,and_comm]
theorem dimensions {a b : Nat} {test : Nat → Bool} (h : test 0 = false)
    (z : Pair) (hz : z ∈ pairs a b test) :
    deg z ≤ a/2+b/2 ∧ baseSum z ≤ cutoff a + cutoff b := by
  obtain ⟨ha,hb,ea,eb,e⟩ := ((pair_list a b test).2 _).mp hz
  have hp : 0 < runMult z.1 * runMult z.2 := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,h] at e
    contradiction
  have va := runMult_valid (Nat.pos_of_mul_pos_right hp)
  have vb := runMult_valid (Nat.pos_of_mul_pos_left hp)
  rw [← ha,← hb]
  exact ⟨Nat.add_le_add (holes_le va) (holes_le vb),
    Nat.add_le_add (sum_bound ea va) (sum_bound eb vb)⟩
theorem full_formula (a b t : Nat) (test : Nat → Bool) :
    Size (Full a b t test) (fullCount a b test t) := by
  apply full_size
  have h := sizeBy (pairs a b test) (pair_list a b test).1
    (fun z : Pair => (clip z.1,clip z.2)) (fun z => baseSum z ≤ t)
    (fun z => shifted (deg z+1) (baseSum z) t) (by
      intro z hz
      obtain ⟨_,_,ep,eq,_⟩ := ((pair_list a b test).2 _).mp hz
      exact pair_fibre _ _ ep eq t)
  apply h.iff_of
  intro z
  simp only [Raw, (pair_list a b test).2, clip_length, clip_twice,
    ← runMult_clip z.1, ← runMult_clip z.2, baseSum, true_and]
  simp [and_left_comm, and_comm]
theorem full_stable (a b : Nat) (test : Nat → Bool) (h : test 0 = false) :
    Poly (a/2+b/2) (cutoff a + cutoff b) (fullCount a b test) :=
  strengthened_poly_sum _ deg baseSum (dimensions (a:=a) (b:=b) h) ways ways_zero ways_succ
theorem full_degree (a b : Nat) (test : Nat → Bool) (h : test 0 = false)
    (h1 : test 1 = true) (t : Nat) (ht : cutoff a + cutoff b ≤ t) :
    0 < diffs (a/2+b/2) (fun i => (fullCount a b test i : Int)) t := by
  apply leading_sum _ deg baseSum (dimensions (a:=a) (b:=b) h) _ ways ways_zero ways_succ t ht
  refine ⟨(top a,top b), ((pair_list a b test).2 _).mpr ?_, ?_⟩
  · simp [top_length,top_mult,top_clip,h1]
  · simp [deg,top_holes]
end Roots

/- Roots.Density -/
namespace Roots
theorem positive_below (d : Nat) (f : Nat → Int)
    (h : ∃ b, ∀ n, b ≤ n → 0 < diffs d f n) :
    ∃ b, ∀ n, b ≤ n → 0 < f n := by
  induction d generalizing f with
  | zero => exact h
  | succ d ih =>
    obtain ⟨b,hb⟩ := ih (delta f) h
    have lower (j : Nat) : f b + j ≤ f (b+j) := by
      induction j with
      | zero => simp
      | succ j h =>
        have := hb (b+j) (by omega)
        unfold delta at this
        rw [← Nat.add_assoc]
        omega
    refine ⟨b + (f b).natAbs + 1, fun n hn => ?_⟩
    have := lower (n-b)
    rw [Nat.add_sub_of_le (by omega)] at this
    omega
theorem diffs_sub_mul (d : Nat) (f g : Nat → Int) (k : Int) (n : Nat) :
    diffs d (fun i => f i - k * g i) n = diffs d f n - k * diffs d g n := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    have e : delta (fun i => f i - k * g i) = fun i => delta f i - k * delta g i := by
      funext i
      simp only [delta, Int.mul_sub]
      omega
    rw [diffs,e,ih,diffs,diffs]
theorem multiple_drop (a b : Nat) (test : Nat → Bool)
    (h : test 0 = false) (h1 : test 1 = false) (t : Nat)
    (ht : cutoff a + cutoff b ≤ t) :
    diffs (a/2+b/2) (fun i => (fullCount a b test i : Int)) t = 0 := by
  have hf : ((pairs a b test).filter (fun z => deg z == a/2+b/2)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hm,hd⟩ := List.mem_filter.mp hz
    obtain ⟨ha,hb,ea,eb,e⟩ := ((pair_list a b test).2 _).mp hm
    have hp : 0 < runMult z.1 * runMult z.2 := by
      apply Nat.pos_of_ne_zero
      intro hh
      rw [hh,h] at e
      contradiction
    have pa := Nat.pos_of_mul_pos_right hp
    have pb := Nat.pos_of_mul_pos_left hp
    have := holes_le (runMult_valid pa)
    have := holes_le (runMult_valid pb)
    simp only [deg,beq_iff_eq] at hd
    rw [max_holes_unique ea pa (by omega), max_holes_unique eb pb (by omega),
      Nat.one_mul,h1] at e
    contradiction
  exact (leading_count _ deg baseSum (dimensions (a:=a) (b:=b) h)
    ways ways_zero ways_succ t ht).trans (by rw [hf]; rfl)
theorem density (a b K : Nat) :
    ∃ B, ∀ t, B ≤ t → K * multiCount a b t < positiveCount a b t := by
  let f := fun t => (positiveCount a b t : Int)
  let g := fun t => (multiCount a b t : Int)
  have hd : ∃ B, ∀ n, B ≤ n →
      0 < diffs (a/2+b/2) (fun t => f t - K * g t) n := by
    refine ⟨cutoff a + cutoff b, fun n hn => ?_⟩
    rw [diffs_sub_mul]
    have hz : diffs (a/2+b/2) g n = 0 :=
      multiple_drop a b (fun k => decide (1 < k)) rfl rfl n hn
    rw [hz, Int.mul_zero, Int.sub_zero]
    exact full_degree a b (fun k => decide (0 < k)) rfl rfl n hn
  obtain ⟨B,hB⟩ := positive_below _ _ hd
  refine ⟨B,fun t ht => ?_⟩
  have e := hB t ht
  unfold f g at e
  rw [← Int.natCast_mul] at e
  omega
end Roots

/- Roots.Leading -/
namespace Roots
theorem ways_step (j n : Nat) :
    ways (j+1) (n+1) = ways (j+1) n + ways j (n+1) := by
  rw [ways_succ, List.range_succ, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, ← ways_succ]
theorem ways_binomial (h n : Nat) : ways (h+1) n = binomial (n+h) h := by
  induction h generalizing n with
  | zero =>
    induction n with
    | zero => rfl
    | succ n ih => rw [ways_step, ways_zero, ih]; simp [binomial]
  | succ h ih =>
    induction n with
    | zero =>
      rw [ways_succ]
      simp only [List.range_one, List.map_singleton, List.sum_singleton,
        Nat.zero_add, ih, binomial]
      have zero (i : Nat) : binomial i (i+1) = 0 := by
        have gt (j k : Nat) (hjk : j < k) : binomial j k = 0 := by
          induction j generalizing k with
          | zero => cases k <;> first | omega | rfl
          | succ j h =>
            cases k with
            | zero => omega
            | succ k => rw [binomial,h k (by omega), h (k+1) (by omega)]
        exact gt _ _ (by omega)
      change binomial h h = binomial (0+h) h + binomial (0+h) (h+1)
      rw [Nat.zero_add, zero, Nat.add_zero]
    | succ n hn =>
      rw [ways_step, hn, ih, show n.succ + h.succ = (n + h.succ) + 1 by omega,
        binomial, Nat.add_comm, show n.succ + h = n + h.succ by omega]
theorem leading_fibre (a b : Nat) (test : Nat → Bool)
    (hz : test 0 = false) (ho : test 1 = true) :
    ((pairs a b test).filter (fun z => deg z == a/2 + b/2)).length =
      alpha a * alpha b := by
  have s := (hottest_size a).prod (hottest_size b)
  symm
  apply s.unique
  refine ⟨_, ⟨(pair_list a b test).1.filter _, ?_⟩, rfl⟩
  intro z
  rw [List.mem_filter,(pair_list a b test).2,beq_iff_eq]
  unfold deg
  constructor
  · rintro ⟨⟨ha,hb,ea,eb,h⟩,hd⟩
    have hp : 0 < runMult z.1 * runMult z.2 := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e,hz] at h
      contradiction
    have pa := Nat.pos_of_mul_pos_right hp
    have pb := Nat.pos_of_mul_pos_left hp
    have := holes_le (runMult_valid pa)
    have := holes_le (runMult_valid pb)
    exact ⟨⟨ha,ea,pa,by omega⟩,⟨hb,eb,pb,by omega⟩⟩
  · rintro ⟨⟨ha,ea,pa,da⟩,⟨hb,eb,pb,db⟩⟩
    refine ⟨⟨ha,hb,ea,eb,?_⟩,by omega⟩
    rw [max_holes_unique ea pa (by omega),max_holes_unique eb pb (by omega),
      Nat.one_mul,ho]
theorem leading_value (a b : Nat) (test : Nat → Bool)
    (hz : test 0 = false) (ho : test 1 = true) (t : Nat) (ht : cutoff a + cutoff b ≤ t) :
    diffs (a/2+b/2) (fun i => (fullCount a b test i : Int)) t =
      ((alpha a * alpha b : Nat) : Int) :=
  (leading_count _ deg baseSum (dimensions (a:=a) (b:=b) hz)
    ways ways_zero ways_succ t ht).trans (congrArg Int.ofNat (leading_fibre a b test hz ho))
end Roots

/- Roots.Secondary -/
namespace Roots
theorem guarded {α : Type} {P : α → Prop} {n : Nat}
    (h : Size P n) (b : Bool) :
    Size (fun x => b = true ∧ P x) (if b then n else 0) := by
  cases b with
  | false => exact ⟨[], ⟨by simp,by simp⟩,rfl⟩
  | true => exact h.iff_of (fun _ => by simp)
theorem one_pattern (p : List Nat) : Size (fun q => q=p) 1 :=
  ⟨[p],⟨by simp,fun _ => List.mem_singleton⟩,rfl⟩
theorem next_size (c : Nat) (f : Nat → Bool) : Size (NearTest c f) (beta c f) := by
  unfold beta
  by_cases h : c < 2
  · rw [ite_eq_left h]
    refine ⟨[],⟨by simp,fun p => ?_⟩,rfl⟩
    simp only [List.not_mem_nil, false_iff, NearTest, Near]
    omega
  rw [ite_eq_right h]
  by_cases he : c%2 = 0
  · rw [ite_eq_left he]
    let k := (c-2)/2
    rw [show c = 2*k+2 by unfold k; omega]
    exact (guarded (one_pattern _) (f 2)).iff_of (near_even k f)
  · rw [ite_eq_right he]
    let k := (c-3)/2
    rw [show c = 2*k+3 by unfold k; omega]
    have s : Size (fun i => i < k) k :=
      ⟨List.range k,⟨List.nodup_range,fun _ => List.mem_range⟩,List.length_range⟩
    have sa : Size (fun p => ∃ i, i < k ∧ familyA k i = p) k :=
      s.map (familyA k) (by intro i j _ _ e; simpa [familyA] using e) (fun _ => Iff.rfl)
    have sb : Size (fun p => ∃ i, i < k ∧ familyB k i = p) k :=
      s.map (familyB k) (by intro i j _ _ e; simp [familyB] at e; exact e.2) (fun _ => Iff.rfl)
    have ab := (guarded sa (f 2)).disjoint_sum (guarded sb (f 2)) (by
      rintro p ⟨_,i,_,rfl⟩ ⟨_,j,_,e⟩
      simp [familyA,familyB] at e)
    have total := (guarded (one_pattern (0 :: 0 :: k :: top (2*k))) (f 3)).disjoint_sum ab (by
      rintro p ⟨_,rfl⟩ (⟨_,i,_,e⟩|⟨_,i,_,e⟩)
      · simp [familyA] at e
      · simp [familyB] at e; omega)
    rw [show (if f 2 then 2*k+3-3 else 0) =
      (if f 2 then k else 0)+(if f 2 then k else 0) by split <;> omega]
    exact total.iff_of (near_odd k f)
theorem top_one {a : Nat} {p : List Nat} (h : Hottest a p) : runMult p = 1 :=
  max_holes_unique h.2.1 h.2.2.1 (by rw [h.1]; exact h.2.2.2)
theorem big_sides {a b : Nat} {f : Nat → Bool}
    (h0 : f 0 = false) (h1 : f 1 = false) {z : Pair} (hz : z ∈ pairs a b f) :
    deg z < a/2+b/2 ∧ 1 < runMult z.1 * runMult z.2 := by
  obtain ⟨ha,hb,ea,eb,e⟩ := ((pair_list a b f).2 _).mp hz
  have h : 1 < runMult z.1 * runMult z.2 := by
    match he : runMult z.1 * runMult z.2 with
    | 0 => rw [he,h0] at e; contradiction
    | 1 => rw [he,h1] at e; contradiction
    | _+2 => omega
  have pa := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
  have pb := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  have := holes_le (runMult_valid pa)
  have := holes_le (runMult_valid pb)
  refine ⟨?_,h⟩
  unfold deg
  apply Nat.lt_of_not_ge
  intro hge
  rw [max_holes_unique ea pa (by omega),max_holes_unique eb pb (by omega)] at h
  omega
theorem secondary_fibre {a b : Nat} {f : Nat → Bool} (h0 : f 0 = false) (h1 : f 1 = false) :
    ((pairs a b f).filter (fun z => deg z == a/2+b/2-1)).length = correction a b f := by
  have l := (next_size a f).prod (hottest_size b)
  have r := (hottest_size a).prod (next_size b f)
  have s := l.disjoint_sum r (by
    intro z hz he
    have h := hz.1.1.2.2.1
    rw [top_one he.1] at h
    omega)
  symm
  apply s.unique
  refine ⟨_,⟨(pair_list a b f).1.filter _,?_⟩,rfl⟩
  intro z
  rw [List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨hz,hd⟩
    obtain ⟨hlt,h⟩ := big_sides h0 h1 hz
    obtain ⟨ha,hb,ea,eb,e⟩ := ((pair_list a b f).2 _).mp hz
    have pa := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt h)
    have pb := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
    have := holes_le (runMult_valid pa)
    have := holes_le (runMult_valid pb)
    unfold deg at hd hlt
    by_cases ht : holes z.1 = a/2
    · have hot : Hottest a z.1 := ⟨ha,ea,pa,ht⟩
      rw [top_one hot,Nat.one_mul] at h e
      exact .inr ⟨hot,⟨hb,eb,h,by omega⟩,e⟩
    · have hot : Hottest b z.2 := ⟨hb,eb,pb,by omega⟩
      rw [top_one hot,Nat.mul_one] at h e
      exact .inl ⟨⟨⟨ha,ea,h,by omega⟩,e⟩,hot⟩
  · simp only [(pair_list a b f).2]
    unfold deg
    rintro (⟨⟨⟨ha,ea,_,da⟩,h⟩,hot⟩|⟨hot,⟨hb,eb,_,db⟩,h⟩)
    · rw [top_one hot,Nat.mul_one]
      exact ⟨⟨ha,hot.1,ea,hot.2.1,h⟩,by rw [hot.2.2.2]; omega⟩
    · rw [top_one hot,Nat.one_mul]
      exact ⟨⟨hot.1,hb,hot.2.1,eb,h⟩,by rw [hot.2.2.2]; omega⟩
theorem secondary_value (a b : Nat) (f : Nat → Bool) (h0 : f 0 = false) (h1 : f 1 = false)
    (t : Nat) (ht : cutoff a + cutoff b ≤ t) :
    diffs (a/2+b/2-1) (fun i => (fullCount a b f i : Int)) t =
      ((correction a b f : Nat) : Int) := by
  have bd (z : Pair) (hz : z ∈ pairs a b f) :
      deg z ≤ a/2+b/2-1 ∧ baseSum z ≤ cutoff a + cutoff b :=
    ⟨by have := (big_sides h0 h1 hz).1; omega,(dimensions h0 z hz).2⟩
  exact (leading_count _ deg baseSum bd ways ways_zero ways_succ t ht).trans
    (congrArg Int.ofNat (secondary_fibre h0 h1))
end Roots

/- Roots.Rate -/
namespace Roots
theorem delta_diffs (d : Nat) (f : Nat → Int) :
    delta (diffs d f) = diffs (d+1) f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => exact ih (delta f)
theorem delta_mul_arg (d : Nat) (f : Nat → Int) (t : Nat) :
    diffs (d+1) (fun i => (i : Int) * f i) t =
    ((t : Int)+d+1)*diffs (d+1) f t + ((d : Int)+1)*diffs d f t := by
  induction d generalizing t with
  | zero =>
    simp only [diffs,delta,Int.natCast_add,Int.natCast_one,Int.natCast_zero,
      Int.add_mul,Int.mul_sub,Int.one_mul,Int.zero_add,Int.add_zero]
    omega
  | succ d ih =>
    rw [← delta_diffs,← delta_diffs (d+1) f]
    have h := congrFun (delta_diffs d f) t
    unfold delta at h ⊢
    rw [ih,ih,show diffs d f (t+1) = diffs (d+1) f t + diffs d f t by omega]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.mul_add,Int.mul_sub,Int.one_mul]
    omega
theorem scaled_rate (a b : Nat) (f : Nat → Bool) (h0 : f 0 = false) (h1 : f 1 = false)
    (hd : 0 < a/2+b/2) (p q : Int)
    (h : p * ((alpha a * alpha b : Nat) : Int) >
         q * (((a/2+b/2) * correction a b f : Nat) : Int)) :
    ∃ B, ∀ t, B ≤ t →
      p * (positiveCount a b t : Int) > q * ((t : Int) * fullCount a b f t) := by
  let F := fun t => (positiveCount a b t : Int)
  let G := fun t => (fullCount a b f t : Int)
  have hpos : ∃ B, ∀ t, B ≤ t → 0 < diffs (a/2+b/2)
      (fun i => p * F i - q * ((i : Int) * G i)) t := by
    refine ⟨cutoff a + cutoff b, fun t ht => ?_⟩
    have hl : diffs (a/2+b/2) F t = ((alpha a * alpha b : Nat) : Int) :=
      leading_value a b (fun k => decide (0 < k)) rfl rfl t ht
    have hz : diffs (a/2+b/2) G t = 0 := multiple_drop a b f h0 h1 t ht
    have hs : diffs (a/2+b/2-1) G t = ((correction a b f : Nat) : Int) :=
      secondary_value a b f h0 h1 t ht
    have he := delta_mul_arg (a/2+b/2-1) G t
    rw [Nat.sub_add_cancel hd,hz,Int.mul_zero,Int.zero_add,hs,
        ← Int.natCast_one,← Int.natCast_add (a/2+b/2-1),Nat.sub_add_cancel hd,
        ← Int.natCast_mul] at he
    have hp : (fun i => p * F i) = (fun i => F i - (1-p) * F i) := by
      funext i
      rw [Int.sub_mul,Int.one_mul]
      omega
    rw [diffs_sub_mul _ (fun i => p * F i) (fun i => (i : Int) * G i),hp,
        diffs_sub_mul,hl,he,Int.sub_mul,Int.one_mul]
    omega
  obtain ⟨B,hB⟩ := positive_below _ _ hpos
  exact ⟨B,fun t ht => Int.sub_pos.mp (hB t ht)⟩
theorem trivial_margins (a b : Nat) (f : Nat → Bool) (h0 : f 0 = false)
    (h1 : f 1 = false) (hd : a/2+b/2 = 0) (t : Nat) : fullCount a b f t = 0 := by
  have he : pairs a b f = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro z hz
    have := (big_sides h0 h1 hz).1
    omega)
  rw [fullCount,he]
  rfl
theorem correction_pos (a b : Nat) (hd : 0 < a/2+b/2) :
    0 < correction a b (fun k => decide (1 < k)) := by
  have ha (c : Nat) : 0 < alpha c := by unfold alpha; split <;> omega
  have hb (c : Nat) (hc : 2 ≤ c) : 0 < beta c (fun k => decide (1 < k)) := by
    simp [beta,show ¬ c < 2 by omega]
    split <;> omega
  unfold correction
  by_cases h : 2 ≤ a
  · have := Nat.mul_pos (hb a h) (ha b)
    omega
  · have := Nat.mul_pos (ha a) (hb b (by omega))
    omega
end Roots

/- Roots.Early -/
namespace Roots
theorem reduced_shift {p : List Nat} (hc : clip p = p) (hv : Valid p) :
    p.sum + p.length/2 ≤ cutoff p.length + holes p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [clip, List.cons.injEq, cap] at hc
    simp only [Valid, cap] at hv
    have := ih hc.2 hv.2
    rw [List.sum_cons,List.length_cons,cutoff,holes,cap]
    split <;> omega
theorem pair_shift {a b : Nat} {f : Nat → Bool} (h : f 0 = false)
    {z : Pair} (hz : z ∈ pairs a b f) :
    baseSum z + (a/2 + b/2) ≤ cutoff a + cutoff b + deg z := by
  obtain ⟨ha,hb,ea,eb,e⟩ := ((pair_list a b f).2 _).mp hz
  have hp : 0 < runMult z.1 * runMult z.2 := by
    apply Nat.pos_of_ne_zero
    intro hh
    rw [hh,h] at e
    contradiction
  have u := reduced_shift ea (runMult_valid (Nat.pos_of_mul_pos_right hp))
  have v := reduced_shift eb (runMult_valid (Nat.pos_of_mul_pos_left hp))
  rw [ha] at u
  rw [hb] at v
  unfold baseSum deg
  omega
theorem shifted_binomial (s h t : Nat) (ht : s ≤ t + h) :
    shifted (h+1) s t = binomial (t+h-s) h := by
  unfold shifted
  split
  · rw [ways_binomial, show t-s+h = t+h-s by omega]
  · have gt (j k : Nat) (hjk : j < k) : binomial j k = 0 := by
      induction j generalizing k with
      | zero => cases k <;> first | omega | rfl
      | succ j ih =>
        cases k with
        | zero => omega
        | succ k => rw [binomial,ih k (by omega),ih (k+1) (by omega)]
    exact (gt _ _ (by omega)).symm
theorem early_formula (a b : Nat) (f : Nat → Bool) (h : f 0 = false)
    (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) :
    fullCount a b f t =
      ((pairs a b f).map (fun z => binomial (t+deg z-baseSum z) (deg z))).sum := by
  unfold fullCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  exact shifted_binomial _ _ _ (by have := pair_shift h hz; omega)
theorem binom_diff (s h d : Nat) (hh : h ≤ d) (t : Nat) (ht : s ≤ t+h) :
    diffs d (fun i => (binomial (i+h-s) h : Int)) t =
       if h = d then 1 else 0 := by
  have local_eq (k : Nat) (f g : Nat → Int) (u v : Nat)
      (e : ∀ i, f (u+i) = g (v+i)) : diffs k f u = diffs k g v := by
    induction k generalizing f g u v with
    | zero => exact e 0
    | succ k ih =>
      apply ih (delta f) (delta g) u v
      intro i
      simp only [delta, Nat.add_assoc, e (i+1), e i]
  induction d generalizing h t with
  | zero =>
    obtain rfl : h = 0 := by omega
    simp [diffs,binomial]
  | succ d ih =>
    rw [diffs]
    cases h with
    | zero =>
      have hz (d t : Nat) : diffs d (fun _ => 0) t = 0 := by
        induction d with
        | zero => rfl
        | succ d ih => exact ih
      have u : delta (fun _ => (1 : Int)) = fun _ => 0 := by funext i; simp [delta]
      simpa [binomial,u] using hz d t
    | succ h =>
      have e (i : Nat) : delta (fun j => (binomial (j+(h+1)-s) (h+1) : Int)) (t+i) =
          (binomial (t+1+i+h-s) h : Int) := by
        simp only [delta]
        rw [show t+i+1+(h+1)-s = (t+i+(h+1)-s)+1 by omega,binomial,
            show t+1+i+h-s = t+i+(h+1)-s by omega]
        omega
      rw [local_eq d _ (fun j => (binomial (j+h-s) h : Int)) t (t+1) e,
          ih h (by omega) _ (by omega)]
      simp
theorem early_count (a b : Nat) (f : Nat → Bool) (h : f 0 = false)
    (d : Nat) (hd : ∀ z, z ∈ pairs a b f → deg z ≤ d)
    (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) :
    diffs d (fun i => (fullCount a b f i : Int)) t =
      (((pairs a b f).filter (fun z => deg z == d)).length : Int) := by
  have local_eq (k : Nat) (u v : Nat → Int) (e : ∀ i, t ≤ i → u i = v i) :
      diffs k u t = diffs k v t := by
    induction k generalizing u v with
    | zero => exact e t (by omega)
    | succ k ih =>
      apply ih (delta u) (delta v)
      intro i hi
      rw [delta,delta,e i hi,e (i+1) (by omega)]
  let term := fun z i => binomial (i+deg z-baseSum z) (deg z)
  rw [local_eq d _ (fun i => (((pairs a b f).map (fun z => term z i)).sum : Nat)) (by
    intro i hi
    rw [early_formula a b f h i (by omega)])]
  have claim (zs : List Pair) (sub : ∀ z, z ∈ zs → z ∈ pairs a b f) :
      diffs d (fun i => ((zs.map (fun z => term z i)).sum : Nat)) t =
        ((zs.filter (fun z => deg z == d)).length : Int) := by
    induction zs with
    | nil =>
      have hz (d : Nat) : diffs d (fun _ => 0) t = 0 := by
        induction d with
        | zero => rfl
        | succ d ih => exact ih
      exact hz d
    | cons z zs ih =>
      have hz := sub z (by simp)
      have he := binom_diff (baseSum z) (deg z) d (hd z hz) t (by have := pair_shift h hz; omega)
      have e := diffs_sub_mul d (fun i => (term z i : Int))
        (fun i => ((zs.map (fun y => term y i)).sum : Nat)) (-1) t
      simp only [Int.neg_mul,Int.one_mul,Int.sub_neg] at e
      simp only [List.map_cons,List.sum_cons,Int.natCast_add]
      rw [e,ih (fun y hy => sub y (List.mem_cons_of_mem z hy))]
      unfold term
      rw [he,List.filter_cons]
      by_cases hx : deg z = d <;> simp [hx,Int.add_comm]
  exact claim _ (fun _ hx => hx)
theorem early_stable (a b : Nat) (f : Nat → Bool) (h : f 0 = false) :
    Poly (a/2+b/2) (cutoff a + cutoff b - (a/2+b/2)) (fullCount a b f) := by
  intro t ht
  have hd := fun z hz => (dimensions (a:=a) (b:=b) h z hz).1
  rw [early_count a b f h _ (fun z hz => by have := hd z hz; omega) t ht]
  have e : ((pairs a b f).filter (fun z => deg z == a/2+b/2+1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz
    simp [show deg z ≠ a/2+b/2+1 by have := hd z hz; omega]
  simp [e]
theorem early_leading (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (h1 : f 1 = true)
    (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) :
    diffs (a/2+b/2) (fun i => (fullCount a b f i : Int)) t =
      ((alpha a * alpha b : Nat) : Int) := by
  rw [early_count a b f h _ (fun z hz => (dimensions h z hz).1) t ht,leading_fibre a b f h h1]
theorem early_secondary (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (h1 : f 1 = false)
    (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) :
    diffs (a/2+b/2-1) (fun i => (fullCount a b f i : Int)) t =
      ((correction a b f : Nat) : Int) := by
  rw [early_count a b f h _ (fun z hz => by have := (big_sides h h1 hz).1; omega) t ht,
      secondary_fibre h h1]
theorem early_drop (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (h1 : f 1 = false)
    (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) :
    diffs (a/2+b/2) (fun i => (fullCount a b f i : Int)) t = 0 := by
  rw [early_count a b f h _ (fun z hz => (dimensions h z hz).1) t ht]
  have e : ((pairs a b f).filter (fun z => deg z == a/2+b/2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz
    simp [Nat.ne_of_lt (big_sides h h1 hz).1]
  simp [e]
end Roots

/- Roots.Eight -/
namespace Roots
theorem relabel_eight :
    (∀ i, i ≤ 7 → flipEight i ≤ 7 ∧ flipEight (flipEight i) = i ∧
      exampleEight 5 (flipEight i) = flipEight (exampleEight 6 i)) ∧
    (∀ j, j = 5 ∨ j = 6 → Side 7 (exampleEight j) ∧
      exampleEight j 0 = 0 ∧ exampleEight j 7 = 2) := by
  constructor
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro j hj
    refine ⟨⟨⟨?_,?_,?_⟩,rfl,?_⟩, rfl, ?_⟩
    all_goals intros; simp only [exampleEight]; repeat split <;> try omega
theorem labelled_fibres :
    Size (Root 7 (exampleEight 6)) 2 ∧ Size (Root 7 (exampleEight 5)) 3 := by
  have h (j : Nat) (hj : j = 5 ∨ j = 6) :
      Size (Root 7 (exampleEight j)) (mult 7 (exampleEight j)) := by
    have h := fibre_formula (N:=7) (l:=0) (r:=7) (by decide)
      (zero_side 0) (relabel_eight.2 j hj).1
    have e : join 7 0 7 (fun _ => 0) (exampleEight j) = exampleEight j := by
      funext i
      cases i <;> simp [join,exampleEight]
    rw [e,mult_zero] at h
    simpa [D] using h
  have a := h 6 (by decide)
  have b := h 5 (by decide)
  rw [show mult 7 (exampleEight 6) = 2 by decide +kernel] at a
  rw [show mult 7 (exampleEight 5) = 3 by decide +kernel] at b
  exact ⟨a,b⟩
theorem eight_patterns :
    let p := [0,1,0,1,0]
    let q := [0,0,1,1,0]
    (List.range 8).map (exampleEight 6) = [0,0,0,1,1,1,2,2] ∧
    (List.range 8).map (exampleEight 5) = [0,0,0,1,1,2,2,2] ∧
    (List.range 8).map (fromRuns p) = (List.range 8).map (exampleEight 6) ∧
    (List.range 8).map (fromRuns q) = (List.range 8).map (exampleEight 5) ∧
    clip p = p ∧ clip q = q ∧ runMult p = 2 ∧ runMult q = 3 ∧
    (List.range 8).map flipEight = [0,2,1,6,7,5,3,4] := by
  decide +kernel
end Roots

/- Roots.EqualityScan -/
namespace Roots
theorem read_cut (g : Map) (m : Nat) (w : Word) :
    readQ (cut g 0 m) w = accept g m w := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    match w with
    | [] => rfl
    | false :: w => simp only [cut,Nat.zero_add,readQ,accept,ih]
    | true :: w => simp only [cut,Nat.zero_add,readQ,accept,ih]
theorem cost_add (u v : Word) : cost (u ++ v) = cost u + cost v := by
  simp only [cost,ones,List.length_append,List.count_append]
  omega
theorem cost_zeros (n : Nat) : cost (zeros n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [zeros,List.replicate_succ,cost_false,ih]
theorem remove_prefix (p w z : Word) :
    readQ (zeros p.length ++ z) (p ++ w) = readQ z (w ++ zeros (ones p)) := by
  induction p generalizing w with
  | nil => simp [zeros,ones]
  | cons b p ih =>
    rw [List.length_cons,zeros,List.replicate_succ,List.cons_append,List.cons_append]
    cases b with
    | false => simpa [readQ,ones,zeros] using ih w
    | true =>
      rw [readQ,List.append_assoc,ih]
      simp [ones,zeros,List.replicate_succ,List.append_assoc]
theorem short_fails (j t : Nat) (z : Word) :
    readQ (zeros j ++ true :: z) (zeros t) = false := by
  induction j generalizing t with
  | zero => cases t <;> rfl
  | succ j ih =>
    cases t with
    | zero => rfl
    | succ t => exact ih t
theorem split_at_rise (j : Nat) (z w : Word) (h : readQ (zeros j ++ true :: z) w = true) :
    ∃ p q : Word, p.length = j ∧ w = p ++ true :: q := by
  by_cases le : j < w.length
  · have hl := List.length_take_of_le (Nat.le_of_lt le)
    have e : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
    have hh := remove_prefix (w.take j) (w.drop j) (true :: z)
    rw [hl,← e,h] at hh
    cases he : w.drop j with
    | nil =>
      rw [he,List.nil_append] at hh
      have hl := congrArg List.length he
      rw [List.length_drop,List.length_nil] at hl
      omega
    | cons b q =>
      rw [he,List.cons_append] at hh
      cases b with
      | false => contradiction
      | true => exact ⟨_,q,hl,by rw [he] at e; exact e⟩
  · have e : zeros j = zeros w.length ++ zeros (j-w.length) := by
      rw [List.replicate_append_replicate,Nat.add_sub_of_le (by omega)]
    rw [e,List.append_assoc] at h
    have hh := remove_prefix w [] (zeros (j-w.length) ++ true :: z)
    rw [List.append_nil,List.nil_append,h,short_fails] at hh
    contradiction
theorem after_rise (p q z : Word) :
    readQ (zeros p.length ++ true :: z) (p ++ true :: q) =
      readQ z (q ++ zeros (ones p) ++ [true]) := by
  rw [remove_prefix,List.cons_append,readQ]
theorem all_flat (w : Word) :
    readQ (zeros (cost w)) w = true := by
  generalize e : cost w = n
  induction n generalizing w with
  | zero =>
    have hp : w = [] := List.length_eq_zero_iff.mp (by unfold cost at e; omega)
    subst w; rfl
  | succ n ih =>
    match w with
    | [] => simp [cost,ones] at e
    | false :: w =>
      rw [cost_false] at e
      exact ih w (by omega)
    | true :: w =>
      rw [cost_true] at e
      exact ih (w ++ [false]) (by rw [cost_add, show cost [false] = 1 from rfl]; omega)
theorem last_domino (z : Word) :
    readQ z [true] = true ↔ ∃ r, z = bars r ++ zeros 2 := by
  induction z with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨r,h⟩
      have := congrArg List.length h
      simp [bars,zeros] at this
  | cons b z ih =>
    cases b with
    | true =>
      rw [readQ,List.nil_append,ih]
      constructor
      · rintro ⟨r,rfl⟩; exact ⟨r+1,by simp [bars,List.replicate_succ]⟩
      · rintro ⟨(_|r),h⟩
        · simp [bars,zeros,List.replicate_succ] at h
        · rw [bars,List.replicate_succ,List.cons_append] at h
          exact ⟨r,(List.cons.inj h).2⟩
    | false =>
      constructor
      · intro h
        refine ⟨0,?_⟩
        match z with
        | [] => contradiction
        | true :: z => contradiction
        | false :: [] => rfl
        | false :: _ :: _ => contradiction
      · rintro ⟨(_|r),h⟩
        · have e : z = [false] := (List.cons.inj h).2
          rw [e]; rfl
        · simp [bars,List.replicate_succ] at h
theorem flat_domino (z : Word) (q : Nat) :
    readQ z (zeros q ++ [true]) = true ↔ ∃ r, z = zeros q ++ (bars r ++ zeros 2) := by
  induction q generalizing z with
  | zero => exact last_domino z
  | succ q ih =>
    match z with
    | [] => constructor <;> intro h <;> first | contradiction | obtain ⟨r,e⟩ := h; simp [zeros,List.replicate_succ] at e
    | true :: z => constructor <;> intro h <;> first | contradiction | obtain ⟨r,e⟩ := h; simp [zeros,List.replicate_succ] at e
    | false :: z =>
      change readQ z (zeros q ++ [true]) = true ↔ _
      rw [ih]
      simp only [zeros,List.replicate_succ,List.cons_append,List.cons.injEq,true_and]
end Roots

/- Roots.EqualityWords -/
namespace Roots
theorem erase_mid (p q : Word) :
    (p ++ true :: q).eraseIdx p.length = p ++ q ∧
    (p ++ true :: q)[p.length]? = some true := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih]
theorem remainder_size {m n j : Nat} {g : Map} {z : Word}
    (hc : m-g m = n+2) (he : cut g 0 m = zeros j ++ true :: z) :
    Size (Remainder n j z) (mult m g) := by
  have h := good_size m g
  rw [hc] at h
  have acc (w : Word) : accept g m w = readQ (zeros j ++ true :: z) w := by
    rw [← he,read_cut]
  have first (w : Word) (ha : accept g m w = true) : w[j]? = some true := by
    rw [acc] at ha
    obtain ⟨p,q,rfl,rfl⟩ := split_at_rise j z w ha
    exact (erase_mid p q).2
  apply h.map (fun w => w.eraseIdx j)
  · intro a b ha hb e
    have ea := (erase_rise (first a ha.2)).2
    rw [e,(erase_rise (first b hb.2)).2] at ea
    exact ea.symm
  intro v
  constructor
  · rintro ⟨hv,p,q,rfl,rfl,hq⟩
    refine ⟨p ++ true :: q,⟨?_,by rw [acc,after_rise]; exact hq⟩,(erase_mid p q).1⟩
    rw [cost_add,cost_true,← hv,cost_add,Nat.add_assoc]
  · rintro ⟨w,⟨hw,ha⟩,rfl⟩
    rw [acc] at ha
    obtain ⟨p,q,rfl,rfl⟩ := split_at_rise j z w ha
    rw [(erase_mid p q).1]
    rw [after_rise] at ha
    rw [cost_add,cost_true] at hw
    exact ⟨by rw [cost_add]; omega,p,q,rfl,rfl,ha⟩
theorem covers {n j k : Nat} {z : Word} (sz : Size (Remainder n j z) k) :
    k = D n ↔ ∀ w, cost w = n → Remainder n j z w := by
  have all : Size (fun w => cost w = n) (D n) :=
    ⟨tiles n,tiles_lists n,tiles_length n⟩
  constructor
  · intro h w hw
    apply Classical.byContradiction
    intro no
    have one : Size (fun x => x=w) 1 := ⟨[w],⟨by simp, fun _ => List.mem_singleton⟩,rfl⟩
    have s := sz.disjoint_sum one (by rintro u hu rfl; exact no hu)
    have hle := s.le all (by rintro u (hu|rfl); exact hu.1; exact hw)
    omega
  · intro h
    exact sz.unique (all.iff_of (fun v => ⟨fun e => e.1,h v⟩))
theorem word_length (n j : Nat) :
    (∀ w : Word, cost w = n → j ≤ w.length) ↔ j ≤ (n+1)/2 := by
  constructor
  · intro h
    have hv := h (startWord n) (start_charge n)
    rw [startWord,List.length_append,List.length_replicate] at hv
    split at hv <;> simp at hv <;> omega
  · intro h w hw
    have hh : ones w ≤ w.length := List.count_le_length
    unfold cost at hw
    omega
theorem covers_iff {n j k : Nat} {z : Word} (sz : Size (Remainder n j z) k) :
    k = D n ↔ j ≤ (n+1)/2 ∧ ∀ p q : Word, p.length = j → cost (p ++ q) = n →
      readQ z (q ++ zeros (ones p) ++ [true]) = true := by
  rw [covers sz]
  constructor
  · intro h
    refine ⟨(word_length n j).mp ?_,?_⟩
    · intro v hv
      obtain ⟨_,p,q,rfl,e,_⟩ := h v hv
      rw [List.length_append,e]; omega
    · intro p q hp hw
      obtain ⟨_,a,b,e,ha,ht⟩ := h (p ++ q) hw
      have ea : p = a := by
        have he := congrArg (List.take j) e
        rw [← hp,List.take_left,hp,← ha,List.take_left] at he
        exact he
      subst a
      rw [List.append_cancel_left e]
      exact ht
  · rintro ⟨hj,h⟩ v hv
    have le := (word_length n j).mpr hj v hv
    have hl := List.length_take_of_le le
    exact ⟨hv,v.take j,v.drop j,(List.take_append_drop j v).symm,hl,
      h _ _ hl (by rw [List.take_append_drop,hv])⟩
end Roots

/- Roots.GapCases -/
namespace Roots
theorem zero_count (j : Nat) : ones (zeros j) = 0 := by
  have h := cost_zeros j
  rw [cost,zeros,List.length_replicate] at h
  exact Nat.add_left_cancel (h.trans (Nat.add_zero j).symm)
theorem late_fails (l r : Nat) :
    readQ (zeros (l+2) ++ (bars (r+1) ++ zeros 2))
      ((true :: zeros l) ++ [true]) = false := by
  have he := remove_prefix (true :: zeros l ++ [true]) [] (bars (r+1) ++ zeros 2)
  have hl : (true :: zeros l ++ [true]).length = l+2 := by simp [zeros]
  have hz : ones (true :: zeros l ++ [true]) = 2 := by
    have h := zero_count l
    simp [ones] at h ⊢
    omega
  rw [hl,List.append_nil,List.nil_append,hz] at he
  exact he
theorem light_word {v : Word} (h : cost v ≤ 1) : v = zeros (cost v) := by
  match v with
  | [] => rfl
  | false :: v =>
    rw [cost_false,cost] at h
    have e : v = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e]; rfl
  | true :: v => rw [cost_true] at h; omega
theorem remainder_sharp {n j k : Nat} {z : Word} (sz : Size (Remainder n j z) k) :
    k = D n ↔ j ≤ (n+1)/2 ∧
      ∃ r, z = zeros (n-j) ++ (bars r ++ zeros 2) ∧ (r = 0 ∨ n-j ≤ 1) := by
  rw [covers_iff sz]
  constructor
  · rintro ⟨hj,h⟩
    have h0 := h (zeros j) (zeros (n-j)) (List.length_replicate ..)
      (by rw [cost_add,cost_zeros,cost_zeros]; omega)
    rw [zero_count,show zeros 0 = [] from rfl,List.append_nil,flat_domino] at h0
    obtain ⟨r,rfl⟩ := h0
    refine ⟨hj,r,rfl,?_⟩
    by_cases hr : r = 0
    · exact .inl hr
    right
    apply Nat.le_of_not_lt
    intro hn
    let l := n-j-2
    have ht := h (zeros j) (true :: zeros l) (List.length_replicate ..)
      (by rw [cost_add,cost_true,cost_zeros,cost_zeros]; unfold l; omega)
    rw [zero_count,show zeros 0 = [] from rfl,List.append_nil,
        show n-j=l+2 by unfold l; omega,show r=r-1+1 by omega,late_fails] at ht
    contradiction
  · rintro ⟨hj,r,rfl,hr⟩
    refine ⟨hj,?_⟩
    intro p q hp hw
    have hc : cost (q ++ zeros (ones p)) = n-j := by
      rw [cost_add,cost_zeros]
      rw [cost_add,cost,hp] at hw
      omega
    rcases hr with rfl|hl
    · have e := all_flat (q ++ zeros (ones p) ++ [true])
      rw [cost_add,hc,show cost [true] = 2 from rfl] at e
      rw [show bars 0 = [] from rfl,List.nil_append,List.replicate_append_replicate]
      exact e
    · have e := light_word (v:=q ++ zeros (ones p)) (by omega)
      rw [hc] at e
      rw [e,flat_domino]
      exact ⟨r,rfl⟩
theorem first_one {m : Nat} {g : Map} (h : g 0 = 0) (hm : 0 < g m) :
    ∃ j z, cut g 0 m = zeros j ++ true :: z := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : g m < g (m+1)
    · exact ⟨0,cut g 0 m,by simp [cut,edge,e,zeros]⟩
    · obtain ⟨j,z,hz⟩ := ih (by omega)
      exact ⟨j+1,z,by simp [cut,edge,e,hz,zeros,List.replicate_succ]⟩
theorem side_gap_eq {m n : Nat} {u : Map} (hu : Side m u) (hp : 0 < u m)
    (hc : m-u m = n+2) :
    mult m u = D n ↔ SharpWord n (cut u 0 m) := by
  constructor
  · obtain ⟨j,z,hz⟩ := first_one hu.2.1 hp
    intro h
    obtain ⟨hj,r,rfl,hr⟩ := (remainder_sharp (remainder_size hc hz)).mp h
    exact ⟨j,r,hj,hr,hz⟩
  · rintro ⟨j,r,hj,hr,e⟩
    exact (remainder_sharp (remainder_size hc e)).mpr ⟨hj,r,rfl,hr⟩
theorem pair_gap_eq {l r : Nat} {u v : Map} (hu : Side l u) (hv : Side r v)
    (hp : 0 < u l) :
    mult l u * mult r v = D (l-u l + (r-v r) - 2) ↔
      ∃ n, l-u l = n+2 ∧ SharpWord n (cut u 0 l) ∧ v = (fun _ => 0) ∧
        (n = 0 ∨ r = 0) := by
  constructor
  · intro eq
    have ha := mult_gap hu hp
    have pos := D_pos (l-u l + (r-v r) - 2)
    rw [← eq] at pos
    have pu := Nat.pos_of_mul_pos_right pos
    have h2 : 2 ≤ l-u l := by
      by_cases e : 2 ≤ l-u l
      · exact e
      have d : l-u l = 0 ∨ l-u l = 1 := by omega
      rcases d with h|h <;> rw [h] at ha <;> simp [D] at ha <;> omega
    let n := l-u l-2
    have hc : l-u l = n+2 := by unfold n; omega
    rw [hc,show n+2-1 = n+1 by omega,D.eq_3] at ha
    rw [show l-u l + (r-v r) - 2 = n + (r-v r) by omega] at eq
    obtain ⟨vb,ev⟩ := side_bound hv
    have ub : mult l u ≤ D n := by omega
    have prod := Nat.mul_le_mul ub vb
    have de := D_mul n (r-v r)
    have same : mult l u * mult r v = D n * D (r-v r) := by omega
    obtain ⟨su,sv⟩ := mul_sharp ub vb (D_pos _) (D_pos _) same
    have hzero := ev.mp sv
    have sep := (D_mul_eq n (r-v r)).mp (same.symm.trans eq)
    rw [hzero,Nat.sub_zero] at sep
    exact ⟨n,hc,(side_gap_eq hu hp hc).mp su,hzero,sep⟩
  · rintro ⟨n,hc,hword,rfl,sep⟩
    rw [(side_gap_eq hu hp hc).mpr hword,mult_zero,hc,Nat.sub_zero,
        show n+2+r-2=n+r by omega]
    exact (D_mul_eq n r).mpr sep
end Roots

/- Roots.Semantics -/
namespace Roots
variable {N : Nat} {g : Map}
theorem Path.image_interval (p : Path N g) (j : Nat) :
    (∃ i, i ≤ N ∧ g i = j) ↔ g 0 ≤ j ∧ j ≤ g N := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(p.diff (Nat.zero_le i)).1, (p.diff hi).1⟩
  · rintro ⟨hl,hr⟩
    suffices ∀ n, j ≤ g n → ∃ i, i ≤ n ∧ g i = j from this N hr
    intro n
    induction n with
    | zero =>
      intro h
      exact ⟨0, Nat.le_refl _, Nat.le_antisymm hl h⟩
    | succ n ih =>
      intro h
      by_cases hj : j ≤ g n
      · obtain ⟨i,hi,e⟩ := ih hj
        exact ⟨i, Nat.le_succ_of_le hi, e⟩
      · have := p.step n
        exact ⟨n+1, Nat.le_refl _, by omega⟩
theorem path_iff_order_interval (bound : ∀ i, i ≤ N → g i ≤ N)
    (stop : ∀ i, N ≤ i → g i = g N) :
    Path N g ↔ (∀ i j, i ≤ j → j ≤ N → g i ≤ g j) ∧
      ∀ y, g 0 ≤ y → y ≤ g N → ∃ i, i ≤ N ∧ g i = y := by
  constructor
  · intro p
    exact ⟨fun _ _ h _ => (p.diff h).1, fun y hl hr => (p.image_interval y).mpr ⟨hl,hr⟩⟩
  · rintro ⟨mono,filled⟩
    refine ⟨fun i => ?_, fun i => ?_, stop⟩
    · rcases Nat.le_total i N with h|h
      · exact bound i h
      · rw [stop i h]
        exact bound N (by omega)
    · by_cases hi : i < N
      · refine ⟨mono i (i+1) (by omega) hi, ?_⟩
        have lo := mono 0 i (by omega) (by omega)
        have up := mono (i+1) N hi (by omega)
        by_cases gap : g i + 1 < g (i+1)
        · obtain ⟨x,hx,e⟩ := filled (g i + 1) (by omega) (by omega)
          by_cases left : x ≤ i
          · have := mono x i left (by omega)
            omega
          · have := mono (i+1) x (by omega) hx
            omega
        · omega
      · rw [stop i (by omega), stop (i+1) (by omega)]
        omega
theorem Path.rank_size (p : Path N g) :
    Size (fun j => ∃ i, i ≤ N ∧ g i = j) (N+1-defect N g) := by
  let k := N+1-defect N g
  have s : Size (fun i => i < k) k :=
    ⟨List.range k, ⟨List.nodup_range, fun _ => List.mem_range⟩, List.length_range⟩
  apply s.map (fun i => g 0 + i) (fun _ _ _ _ => Nat.add_left_cancel)
  intro j
  rw [p.image_interval]
  have := p.bound N
  unfold k defect
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨j - g 0, by omega, by omega⟩
  · rintro ⟨i,hi,e⟩
    omega
theorem Path.idem_iff (p : Path N g) :
    sq g = g ↔ g = proj (g 0) (g N) := by
  constructor
  · intro e
    have fixes (j : Nat) (hl : g 0 ≤ j) (hr : j ≤ g N) : g j = j := by
      obtain ⟨i,_,rfl⟩ := (p.image_interval j).mpr ⟨hl,hr⟩
      exact congrFun e i
    have h := (p.diff (Nat.zero_le N)).1
    funext i
    unfold proj
    by_cases lo : i ≤ g 0
    · have := (p.diff lo).1
      have := fixes _ (Nat.le_refl _) h
      have := (p.diff (Nat.zero_le i)).1
      omega
    by_cases hi : g N ≤ i
    · have := (p.diff hi).1
      have := fixes _ h (Nat.le_refl _)
      rcases Nat.le_total i N with le|le
      · have := (p.diff le).1
        omega
      · rw [p.stop i le]
        omega
    · have := fixes i (by omega) (by omega)
      omega
  · intro e
    funext i
    have lo := (p.diff (Nat.zero_le i)).1
    have hi : g i ≤ g N := by
      rcases Nat.le_total i N with h|h
      · exact (p.diff h).1
      · exact Nat.le_of_eq (p.stop i h)
    change g (g i) = g i
    rw [congrFun e (g i)]
    unfold proj
    omega
end Roots

/- Roots.Table -/
namespace Roots
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
theorem checked_samples :
    (List.range 9).map sample =
      [(1,1),(1,1),(1,0),(2,1),(4,3),(7,4),(13,8),(24,15),(43,24)] := by
  decide +kernel
theorem checked_totals :
    (List.range 10).map (fun N => (distinctCount N, uniqueCount N)) =
      [(1,1),(3,3),(6,4),(12,6),(25,14),(51,28),(103,53),(207,105),(411,200),(809,374)] := by
  decide +kernel
theorem checked_example :
    good 5 exampleTarget = [[false,true,false],[true,true]] ∧
    sq (fun i => min (i/2) 2) = exampleTarget := by
  refine ⟨by decide +kernel, ?_⟩
  funext i
  simp only [sq, exampleTarget]
  split <;> omega
theorem checked_other :
    sq (fun i => if i < 5 then i/2 else 3) = exampleTarget := by
  funext i
  simp only [sq, exampleTarget]
  split <;> split <;> (try split) <;> omega
end Roots

/- Roots -/
namespace Roots
theorem image_max_idempotent {N k : Nat} {g : Map} (p : Path N g)
    (h : Size (Root N g) k) :
    k = D (g 0) * D (N - g N) ↔ sq g = g :=
  (image_extremum p h).2.trans p.idem_iff.symm
theorem example_patterns :
    ((pairs 3 0 (fun k => decide (0 < k))).map
      (fun z => (z.1,z.2,runMult z.1,deg z,baseSum z))) =
    [([0,0,0],[],3,0,0),([0,1,0],[],1,1,1),([1,0,0],[],1,0,1),([1,1,0],[],1,1,2)] := by
  decide +kernel
theorem one_box (n : Nat) : ways 1 n = 1 := by
  simpa [binomial] using ways_binomial 0 n
theorem two_boxes (n : Nat) : ways 2 n = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ways_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ← ways_succ, ih, one_box]
theorem example_margins (t : Nat) :
    positiveCount 3 0 t = 2*t+1 ∧ fullCount 3 0 (fun k => decide (k=1)) t = 2*t := by
  have e : pairs 3 0 (fun k => decide (0 < k)) =
      [([0,0,0],[]),([0,1,0],[]),([1,0,0],[]),([1,1,0],[])] := by decide +kernel
  have u : pairs 3 0 (fun k => decide (k=1)) =
      [([0,1,0],[]),([1,0,0],[]),([1,1,0],[])] := by decide +kernel
  unfold positiveCount fullCount
  rw [e,u]
  let k := shifted 2 1 t + (shifted 1 1 t + (shifted 2 2 t + 0))
  change shifted 1 0 t + k = 2*t+1 ∧ k = 2*t
  simp only [k, shifted, one_box, two_boxes]
  split <;> split <;> split <;> omega
theorem example_trace :
    let f : Map := fun i => min (i/2) 2
    let h : Map := fun i => if i < 5 then i/2 else 3
    let tail := [[true,false],[false,true],[true],[false],[]]
    5 - exampleTarget 5 = 4 ∧
    tiles 4 = [[false,false,false,false],[false,false,true],[false,true,false],
      [true,false,false],[true,true]] ∧
    (cut exampleTarget 0 5).reverse = [false,false,false,true,false] ∧
    (List.range 6).reverse.map (fun i => code i f) = [false,true,false] :: tail ∧
    (List.range 6).reverse.map (fun i => code i h) = [true,true] :: tail ∧
    (cut f 0 5).reverse = [false,true,false,true,false] ∧
    (cut h 0 5).reverse = [false,true,false,true,true] := by
  decide +kernel
theorem example_column (t : Nat) :
    ((pairs 3 0 (fun k => decide (0 < k))).map
      (fun z => shifted (deg z + 1) (baseSum z) t)) =
      [1, t, if 0 < t then 1 else 0, t-1] := by
  have e : pairs 3 0 (fun k => decide (0 < k)) =
      [([0,0,0],[]),([0,1,0],[]),([1,0,0],[]),([1,1,0],[])] := by decide +kernel
  rw [e]
  change [shifted 1 0 t, shifted 2 1 t, shifted 1 1 t, shifted 2 2 t] = _
  simp only [shifted, one_box, two_boxes, List.cons.injEq, and_true]
  split <;> split <;> split <;> split <;> omega
theorem example_threshold :
    cutoff 3 + cutoff 0 - (3/2+0/2) = 1 ∧
    shifted 1 1 0 = 0 ∧ shifted 2 2 0 = 0 ∧
    (1 : Int) + ((0 : Int)-1) = 0 ∧
    ∀ t, positiveCount 3 0 t = 2*t+1 ∧ fullCount 3 0 (fun k => decide (k=1)) t = 2*t := by
  exact ⟨by decide +kernel, rfl, rfl, by decide +kernel, example_margins⟩
end Roots
