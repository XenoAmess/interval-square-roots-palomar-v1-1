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
namespace Roots
variable {N : Nat} {f : Map}
theorem Path.diff (p : Path N f) {i j : Nat} (h : i ≤ j) : f i ≤ f j ∧ f j + i ≤ f i + j := by sorry
theorem Path.square (p : Path N f) : Path N (sq f) := by sorry
theorem Path.fixed_sq (p : Path N f) (i : Nat) : sq f i = i ↔ f i = i := by sorry
end Roots
namespace Roots
theorem Path.comp {N : Nat} {f g : Map} (p : Path N f) (q : Path N g) : Path N (f ∘ g) := by sorry
end Roots
namespace Roots
theorem cost_false (w : List Bool) : cost (false :: w) = cost w + 1 := by sorry
theorem cost_true (w : List Bool) : cost (true :: w) = cost w + 2 := by sorry
theorem cost_zero_iff (w : List Bool) : cost w = 0 ↔ w = [] := by sorry
theorem nodup_prepend (b : Bool) {ws : List (List Bool)} (h : ws.Nodup) : (ws.map (b :: ·)).Nodup := by sorry
theorem tiles_lists (n : Nat) : Lists (fun w => cost w = n) (tiles n) := by sorry
theorem tiles_length (n : Nat) : (tiles n).length = D n := by sorry
theorem D_pos (n : Nat) : 0 < D n := by sorry
theorem D_step (n : Nat) : D n ≤ D (n+1) := by sorry
theorem D_lt {a b : Nat} (h : a < b) (hb : 2 ≤ b) : D a < D b := by sorry
theorem D_mul_strict (a b : Nat) : D (a+1) * D (b+1) < D (a+1+(b+1)) := by sorry
theorem D_mul (a b : Nat) : D a * D b ≤ D (a+b) := by sorry
theorem D_mul_eq (a b : Nat) : D a * D b = D (a+b) ↔ a=0 ∨ b=0 := by sorry
end Roots
namespace Roots
end Roots
namespace Roots
end Roots
namespace Roots
theorem clip_length (xs : List Nat) : (clip xs).length = xs.length := by sorry
theorem clip_valid {xs : List Nat} (h : Valid xs) : Valid (clip xs) := by sorry
theorem holes_le {xs : List Nat} (h : Valid xs) : holes xs ≤ xs.length / 2 := by sorry
theorem first_flat (w : List Bool) : (∃ k, w = List.replicate k true) ∨ (∃ k u, w = List.replicate k true ++ false :: u) := by sorry
theorem cost_initial (k : Nat) (w : List Bool) : cost (List.replicate k true ++ w) = 2*k + cost w := by sorry
theorem spin_pure (k x : Nat) : spin x (List.replicate (k+1) true) = some (List.replicate (k+1) true) := by sorry
theorem spin_fails {k x : Nat} (h : k < x) (u : List Bool) : spin x (List.replicate k true ++ false :: u) = none := by sorry
theorem spin_at_cap {w : List Bool} {c : Nat} (hw : cost w = c) (hc : 0 < c) (x : Nat) : spin x w = spin (min x (cap c)) w ∧ (spin x w ≠ none → c%2 = 0 ∨ x < cap c) := by sorry
theorem spin_charge {x : Nat} {w v : List Bool} (h : spin x w = some v) : cost v = cost w := by sorry
theorem flat_charge {v u : List Bool} (h : tick false v = some u) : cost u + 1 = cost v := by sorry
theorem scan_clip_valid (xs : List Nat) (w : List Bool) (hw : cost w = xs.length) : scan xs w = scan (clip xs) w ∧ (scan xs w = true → Valid xs) := by sorry
theorem runMult_clip (xs : List Nat) : runMult xs = runMult (clip xs) := by sorry
theorem runMult_valid {xs : List Nat} (h : 0 < runMult xs) : Valid xs := by sorry
end Roots
namespace Roots
theorem diffs_move (k : Nat) {f g : Nat → Int} {m n : Nat} (e : ∀ i, f (m+i) = g (n+i)) : diffs k f m = diffs k g n := by sorry
theorem diffs_zero (k n : Nat) : diffs k (fun _ => 0) n = 0 := by sorry
theorem diffs_add (k : Nat) (f g : Nat → Int) (n : Nat) : diffs k (fun i => f i + g i) n = diffs k f n + diffs k g n := by sorry
theorem ways_vanish (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0) (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) {h k n : Nat} (hh : h ≤ k) (hn : 0 < n) : diffs k (fun i => (ways h i : Int)) n = 0 := by sorry
theorem poly_shifted (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0) (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) {h s d b : Nat} (hh : h ≤ d+1) (hb : s < b) : Poly d b (fun t => if s ≤ t then ways h (t-s) else 0) := by sorry
theorem poly_sum {α : Type} (xs : List α) (a : α → Nat → Nat) {d b : Nat} (p : ∀ i, i ∈ xs → Poly d b (a i)) : Poly d b (fun t => (xs.map (fun i => a i t)).sum) := by sorry
theorem ways_leading (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0) (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) {h d : Nat} (hh : h ≤ d) (n : Nat) : diffs d (fun i => (ways (h+1) i : Int)) n = if h = d then 1 else 0 := by sorry
theorem leading_count {α : Type} (xs : List α) (h s : α → Nat) {d b : Nat} (bd : ∀ i, i ∈ xs → h i ≤ d ∧ s i ≤ b) (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0) (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) (n : Nat) (hn : b ≤ n) : diffs d (fun t => (((xs.map (fun i => if s i ≤ t then ways (h i + 1) (t-s i) else 0)).sum : Nat) : Int)) n = ((xs.filter (fun i => h i == d)).length : Int) := by sorry
theorem leading_sum {α : Type} (xs : List α) (h s : α → Nat) {d b : Nat} (bd : ∀ i, i ∈ xs → h i ≤ d ∧ s i ≤ b) (top : ∃ i, i ∈ xs ∧ h i = d) (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0) (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) (n : Nat) (hn : b ≤ n) : 0 < diffs d (fun t => (((xs.map (fun i => if s i ≤ t then ways (h i + 1) (t-s i) else 0)).sum : Nat) : Int)) n := by sorry
theorem strengthened_poly_sum {α : Type} (xs : List α) (h s : α → Nat) {d b : Nat} (bd : ∀ i, i ∈ xs → h i ≤ d ∧ s i ≤ b) (ways : Nat → Nat → Nat) (h0 : ∀ n, ways 0 n = if n=0 then 1 else 0) (hs : ∀ h n, ways (h+1) n = ((List.range (n+1)).map (ways h)).sum) : Poly d b (fun t => (xs.map (fun i => if s i ≤ t then ways (h i+1) (t-s i) else 0)).sum) := by sorry
end Roots
namespace Roots
variable {α β : Type}
theorem Size.map {p : α → Prop} {q : β → Prop} {k : Nat} (h : Size p k) (f : α → β) (inj : ∀ x y, p x → p y → f x = f y → x = y) (iff : ∀ y, q y ↔ ∃ x, p x ∧ f x = y) : Size q k := by sorry
theorem length_rows (xs : List α) (ys : List β) : (xs.flatMap (fun x => ys.map (Prod.mk x))).length = xs.length * ys.length := by sorry
theorem Size.prod {p : α → Prop} {q : β → Prop} {s t : Nat} (hp : Size p s) (hq : Size q t) : Size (fun z : α × β => p z.1 ∧ q z.2) (s * t) := by sorry
theorem length_incl {xs ys : List α} (nd : xs.Nodup) (h : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by sorry
variable {P Q : α → Prop} {k l : Nat}
theorem Size.le (h : Size P k) (h' : Size Q l) (sub : ∀ x, P x → Q x) : k ≤ l := by sorry
theorem Size.unique (h : Size P k) (h' : Size P l) : k = l := by sorry
theorem Size.pos_iff (h : Size P k) : 0 < k ↔ ∃ x, P x := by sorry
theorem Size.one_iff (h : Size P k) : k = 1 ↔ ∃ x, P x ∧ ∀ y, P y → y = x := by sorry
theorem Size.disjoint_sum (h : Size P k) (h' : Size Q l) (sep : ∀ x, P x → Q x → False) : Size (fun x => P x ∨ Q x) (k + l) := by sorry
theorem Size.iff_of (h : Size P k) (e : ∀ x, Q x ↔ P x) : Size Q k := by sorry
theorem Size.indexed (n : Nat) (p : Nat → α → Prop) (a : Nat → Nat) (s : ∀ i, i < n → Size (p i) (a i)) (u : ∀ i j, i < n → j < n → ∀ x, p i x → p j x → i = j) : Size (fun x => ∃ i, i < n ∧ p i x) ((List.range n).map a).sum := by sorry
theorem size_crossSum (N : Nat) (join : Nat → Nat → Nat → Map → Map → Map) (A C B : Nat → Map → Prop) (a b : Nat → Nat) (s : ∀ m, Size (A m) (a m)) (t : ∀ m, Size (C m) (b m)) (equiv : ∀ g, B N g ↔ ∃ l r u v, l + r ≤ N ∧ A l u ∧ C r v ∧ g = join N l r u v) (inj : ∀ {l r u v l' r' u' v'}, l + r ≤ N → A l u → C r v → l' + r' ≤ N → A l' u' → C r' v' → join N l r u v = join N l' r' u' v' → l = l' ∧ r = r' ∧ u = u' ∧ v = v') : Size (B N) (crossSum N a b) := by sorry
theorem size_convolution (N : Nat) (join : Nat → Nat → Nat → Map → Map → Map) (A B : Nat → Map → Prop) (a : Nat → Nat) (s : ∀ m, Size (A m) (a m)) (equiv : ∀ g, B N g ↔ ∃ l r u v, l + r ≤ N ∧ A l u ∧ A r v ∧ g = join N l r u v) (inj : ∀ {l r u v l' r' u' v'}, l + r ≤ N → A l u → A r v → l' + r' ≤ N → A l' u' → A r' v' → join N l r u v = join N l' r' u' v' → l = l' ∧ r = r' ∧ u = u' ∧ v = v') : Size (B N) (convolution N a) := by sorry
end Roots
namespace Roots
theorem ways_zero (t : Nat) : ways 0 t = if t = 0 then 1 else 0 := by sorry
theorem ways_succ (h t : Nat) : ways (h+1) t = ((List.range (t+1)).map (ways h)).sum := by sorry
theorem clipped_length (xs : List Nat) : (clip xs).length = xs.length := by sorry
theorem clipped_sum_le (xs : List Nat) : (clip xs).sum ≤ xs.sum := by sorry
theorem clip_cons_iff {x y : Nat} {p xs : List Nat} : clip (y :: xs) = x :: p ↔ min y (cap (p.length + 1)) = x ∧ clip xs = p := by sorry
theorem excess_fibre (p : List Nat) (hp : clip p = p) (n : Nat) : Size (fun xs : List Nat => clip xs = p ∧ xs.sum = p.sum + n) (ways (holes p) n) := by sorry
theorem clip_fibre (p : List Nat) (hp : clip p = p) (t : Nat) : Size (fun xs : List Nat => clip xs = p ∧ xs.sum = t) (shifted (holes p) p.sum t) := by sorry
end Roots
namespace Roots
theorem grow_layer {m x : Nat} {f : Map} (p : Side m f) : Side (m+1+x) (grow m x f) := by sorry
theorem layer_runs (xs : List Nat) : layer xs.length xs.sum (fromRuns xs) := by sorry
theorem grow_flat (m x : Nat) (f : Map) : grow m x f m = grow m x f (m+1) := by sorry
theorem grow_rise {m x i : Nat} (f : Map) (hl : m < i) (hr : i < m+1+x) : grow m x f i < grow m x f (i+1) := by sorry
theorem grow_inj {m n x y : Nat} {f g : Map} (hf : Side m f) (hg : Side n g) (hl : m+1+x = n+1+y) (he : grow m x f = grow n y g) : m = n ∧ x = y ∧ f = g := by sorry
theorem runs_inj {xs ys : List Nat} (hl : xs.length = ys.length) (hs : xs.sum = ys.sum) (he : fromRuns xs = fromRuns ys) : xs = ys := by sorry
theorem last_flat {n : Nat} {g : Map} (hg : Side n g) (k : Nat) (hk : 0 < k) : ∃ i, i < k ∧ g i = g (i+1) ∧ g k + i + 1 = g i + k := by sorry
theorem trunc_side {n : Nat} {g : Map} (h : Side n g) (m : Nat) : Side m (fun i => g (min i m)) := by sorry
theorem runs_onto {c t : Nat} {g : Map} (h : layer c t g) : ∃ xs : List Nat, xs.length = c ∧ xs.sum = t ∧ fromRuns xs = g := by sorry
theorem tick_accept (f : Map) (n : Nat) (w : List Bool) : accept f (n+1) w = (tick (edge f n) w).elim false (accept f n) := by sorry
theorem accept_prefix (f : Map) (m x n : Nat) (hn : n ≤ m) : accept (grow m x f) n = accept f n := by sorry
theorem accept_grow (f : Map) (m x n : Nat) (hn : n ≤ x) (w : List Bool) : accept (grow m x f) (m+1+n) w = ((spin n w).bind (tick false)).elim false (accept f m) := by sorry
theorem runs_scan (xs : List Nat) : accept (fromRuns xs) (xs.length+xs.sum) = scan xs := by sorry
theorem runs_mult (xs : List Nat) : mult (xs.length + xs.sum) (fromRuns xs) = runMult xs := by sorry
end Roots
namespace Roots
variable {N l r l' r' : Nat} {u v u' v' g : Map}
theorem join_mid (_h : l+r ≤ N) (u v : Map) {i : Nat} (hl : l ≤ i) (hr : i ≤ N-r) : join N l r u v i = i := by sorry
theorem join_left (h : l+r ≤ N) (hu : u 0 = 0) (v : Map) {i : Nat} (hi : i ≤ l) : join N l r u v i = l - u (l-i) := by sorry
theorem join_right (h : l+r ≤ N) (u : Map) (hv : v 0 = 0) {i : Nat} (hi : N-r ≤ i) : join N l r u v i = N-r + v (i - (N-r)) := by sorry
theorem join_path (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) : Path N (join N l r u v) := by sorry
theorem join_sq (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) : sq (join N l r u v) = join N l r (sq u) (sq v) := by sorry
theorem join_ends (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) : join N l r u v 0 = l - u l ∧ N - join N l r u v N = r - v r := by sorry
theorem join_zero (h : l+r ≤ N) : join N l r (fun _ => 0) (fun _ => 0) = proj l (N-r) := by sorry
theorem join_fixed (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) (i : Nat) : join N l r u v i = i ↔ l ≤ i ∧ i ≤ N-r := by sorry
theorem join_inj (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) (h' : l'+r' ≤ N) (hu' : Side l' u') (hv' : Side r' v') (he : join N l r u v = join N l' r' u' v') : l = l' ∧ r = r' ∧ u = u' ∧ v = v' := by sorry
theorem firstHit (P : Nat → Prop) (n : Nat) (hn : P n) : ∃ i, P i ∧ ∀ j, j < i → ¬P j := by sorry
theorem leftEnd (p : Path N g) : ∃ a, g a = a ∧ ∀ i, i < a → i < g i := by sorry
theorem rightEnd (p : Path N g) : ∃ b, g b = b ∧ ∀ i, b < i → g i < i := by sorry
theorem leftSide (p : Path N g) (hl : g l = l) (lt : ∀ i, i < l → i < g i) : Side l (fun i => l - g (l-i)) := by sorry
theorem rightSide {b : Nat} (p : Path N g) (hb : g b = b) (gt : ∀ i, b < i → g i < i) : Side (N-b) (fun i => g (b+i) - b) := by sorry
theorem path_split (p : Path N g) : ∃ l r u v, l+r ≤ N ∧ Side l u ∧ Side r v ∧ g = join N l r u v := by sorry
end Roots
namespace Roots
theorem Side.square {m : Nat} {u : Map} (h : Side m u) : Side m (sq u) := by sorry
theorem zero_side (m : Nat) : Side m (fun _ => 0) := by sorry
theorem root_join {N l r : Nat} {u v g : Map} (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) : Root N (join N l r u v) g ↔ ∃ x y, SR l u x ∧ SR r v y ∧ join N l r x y = g := by sorry
theorem size_join {N l r s t : Nat} {u v : Map} (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) (hs : Size (SR l u) s) (ht : Size (SR r v) t) : Size (Root N (join N l r u v)) (s*t) := by sorry
end Roots
namespace Roots
theorem small_side {n : Nat} (hn : n ≤ 1) (f : Map) : Side n f ↔ f = (fun _ => 0) := by sorry
theorem side_last {n : Nat} (hn : 0 < n) (f : Map) : Side (n+1) f ↔ Side n f ∨ ∃ u, Side n u ∧ riseAt n u = f := by sorry
theorem sides_lists (m : Nat) : Lists (Side m) (sides m) := by sorry
theorem sides_length (m : Nat) : (sides m).length = 2 ^ (m-1) := by sorry
theorem sideCount_size (test : Nat → Bool) (m : Nat) : Size (fun u => Side m u ∧ test (mult m u) = true) (sideCount test m) := by sorry
end Roots
namespace Roots
theorem cut_length (f : Map) (a d : Nat) : (cut f a d).length = d := by sorry
theorem cut_first (f : Map) (a d : Nat) : cut f a (d+1) = cut f (a+1) d ++ [edge f a] := by sorry
variable {m n : Nat} {g f h : Map}
theorem Witness.prev (p : Witness (n+1) g f) : Witness n g f := by sorry
theorem Witness.le (p : Witness m g f) {i : Nat} (hi : i ≤ m) : f i ≤ i := by sorry
theorem Witness.weight (p : Witness m g f) : cost (code m f) = m - g m := by sorry
theorem code_congr (he : ∀ i, i ≤ m → f i = h i) (hm : f m ≤ m) : code m f = code m h := by sorry
theorem pending_inj (b z : Bool) {x y : List Bool} : pending b z x = pending b z y → x = y := by sorry
theorem Witness.transition (p : Witness (n+1) g f) : ∃ w, code (n+1) f = edge f n :: w ∧ code n f = pending (edge f n) (edge g n) w ∧ (edge f n = false → edge g n = false) := by sorry
theorem Witness.unique (p : Witness m g f) (q : Witness m g h) (he : code m f = code m h) : ∀ i, i ≤ m → f i = h i := by sorry
theorem Witness.extend (p : Witness n g f) (sg : Step g n) (b : Bool) (w : List Bool) (hw : code n f = pending b (edge g n) w) (hz : b = false → edge g n = false) : ∃ y, Witness (n+1) g y ∧ code (n+1) y = b :: w := by sorry
theorem accept_iff (p : Path m g) (hg : g 0 = 0) (n : Nat) (w : List Bool) : accept g n w = true ↔ ∃ f, Witness n g f ∧ code n f = w := by sorry
theorem SR.witness (r : SR m g f) : Witness m g f := by sorry
theorem Witness.close (p : Witness m g f) (pg : Path m g) : ∃ y, SR m g y ∧ code m y = code m f := by sorry
theorem code_injective (r : SR m g f) (s : SR m g h) (e : code m f = code m h) : f = h := by sorry
theorem code_iff (p : Side m g) (w : List Bool) : w ∈ good m g ↔ ∃ f, SR m g f ∧ code m f = w := by sorry
theorem side_size (p : Side m g) : Size (SR m g) (mult m g) := by sorry
end Roots
namespace Roots
theorem patterns_lists (c : Nat) : Lists (fun p : List Nat => p.length = c ∧ clip p = p) (patterns c) := by sorry
theorem clip_twice (xs : List Nat) : clip (clip xs) = clip xs := by sorry
theorem sum_bound {p : List Nat} (hc : clip p = p) (hv : Valid p) : p.sum ≤ cutoff p.length := by sorry
theorem sizeBy {α β : Type} (idx : List α) (nd : idx.Nodup) (f : β → α) (P : β → Prop) (a : α → Nat) (pieces : ∀ i, i ∈ idx → Size (fun x => f x = i ∧ P x) (a i)) : Size (fun x => f x ∈ idx ∧ P x) (idx.map a).sum := by sorry
theorem run_count (c t : Nat) (test : Nat → Bool) : Size (fun xs : List Nat => xs.length = c ∧ xs.sum = t ∧ test (runMult xs) = true) (layerCount c test t) := by sorry
theorem layer_formula (c t : Nat) (test : Nat → Bool) : Size (inLayer c t test) (layerCount c test t) := by sorry
theorem stable (c : Nat) (test : Nat → Bool) (ht : test 0 = false) : Poly (c/2 - 1) (cutoff c + 1) (layerCount c test) := by sorry
end Roots
namespace Roots
theorem top_length (c : Nat) : (top c).length = c := by sorry
theorem top_sum (c : Nat) : (top c).sum = cutoff c := by sorry
theorem top_clip (c : Nat) : clip (top c) = top c := by sorry
theorem top_holes (c : Nat) : holes (top c) = c/2 := by sorry
theorem initial_charge (k : Nat) (w : List Bool) : cost (List.replicate k true ++ w) = 2*k + cost w := by sorry
theorem start_charge (c : Nat) : cost (startWord c) = c := by sorry
theorem spin_prefix (k : Nat) (w extra : List Bool) (hlen : k ≤ w.length) (h : spin k (w ++ extra) ≠ none) : ∃ u, w = List.replicate k true ++ u := by sorry
theorem start_forced {c : Nat} {w : List Bool} (hw : cost w = c) (h : spin (c/2) w ≠ none) : w = startWord c := by sorry
theorem spin_turn (k : Nat) (u : List Bool) : spin k (List.replicate k true ++ u) = some (u ++ List.replicate k true) := by sorry
theorem start_step (c : Nat) : (spin ((c+1)/2) (startWord (c+1))).bind (tick false) = some (startWord c) := by sorry
theorem start_accept (c : Nat) : scan (top c) (startWord c) = true := by sorry
theorem top_mult (c : Nat) : runMult (top c) = 1 := by sorry
theorem spin_injective {x : Nat} {u w v : List Bool} (hu : spin x u = some v) (hw : spin x w = some v) : u = w := by sorry
theorem even_forced {p : List Nat} {w : List Bool} (hv : Valid p) (he : p.length % 2 = 0) (hh : holes p = p.length / 2) (hw : cost w = p.length) (ha : scan p w = true) : w = List.replicate (p.length/2) true := by sorry
theorem odd_forced {x : Nat} {xs : List Nat} {w : List Bool} (hv : Valid (x :: xs)) (ho : (x :: xs).length % 2 ≠ 0) (hh : holes (x :: xs) = (x :: xs).length / 2) (hw : cost w = (x :: xs).length) (ha : scan (x :: xs) w = true) : spin x w = some (false :: List.replicate (xs.length/2) true) := by sorry
theorem max_holes_unique {p : List Nat} (hp : clip p = p) (hm : 0 < runMult p) (hh : holes p = p.length / 2) : runMult p = 1 := by sorry
end Roots
namespace Roots
theorem run_pos (p : List Nat) : 0 < runMult p ↔ ∃ w, cost w = p.length ∧ scan p w = true := by sorry
theorem spin_to_false {k x : Nat} {v : List Bool} (hx : x ≤ k) (h : spin x (List.replicate k true ++ [false]) = some (false :: v)) : x = k := by sorry
theorem tail_saturated {x : Nat} {xs : List Nat} (hv : Valid (x :: xs)) (hh : holes (x :: xs) = (x :: xs).length/2) : holes xs = xs.length / 2 := by sorry
theorem start_determines {p : List Nat} (hv : Valid p) (hh : holes p = p.length/2) (ha : scan p (startWord p.length) = true) : p = top p.length := by sorry
theorem hottest_even {c : Nat} (he : c%2 = 0) (p : List Nat) : Hottest c p ↔ p = top c := by sorry
theorem odd_accept {c x : Nat} (he : c%2 = 0) (hx : x ≤ c/2) : 0 < runMult (x :: top c) := by sorry
theorem hottest_odd {c : Nat} (he : c%2 = 0) (p : List Nat) : Hottest (c+1) p ↔ ∃ x, x < c/2+1 ∧ x :: top c = p := by sorry
theorem hottest_size (c : Nat) : Size (Hottest c) (alpha c) := by sorry
end Roots
namespace Roots
theorem scan_step (x : Nat) (p : List Nat) (w : Word) : scan (x :: p) w = true ↔ ∃ u, block x w = some u ∧ scan p u = true := by sorry
theorem scan_cost {p : List Nat} {w : Word} (h : scan p w = true) : cost w = p.length := by sorry
theorem scan_size (p : List Nat) : Size (fun w => scan p w = true) (runMult p) := by sorry
theorem last_turn (n : Nat) (w : Word) : spin (n+1) w = (spin n w).bind (tick true) := by sorry
theorem stopped (x : Nat) (w u : Word) : spin (x+1) w ≠ some (u ++ [false]) := by sorry
theorem reverse_turn (x b : Nat) (u w : Word) : spin x w = some (u ++ false :: bars b) ↔ x ≤ b ∧ w = bars x ++ (u ++ false :: bars (b-x)) := by sorry
theorem back (x : Nat) (w v : Word) : block x w = some v ↔ spin x w = some (false :: v) ∨ ∃ u, v = u ++ [false] ∧ spin x w = some (true :: u) := by sorry
theorem last_zero (u v : Word) (n : Nat) : u ++ false :: bars n = v ++ [false] ↔ n = 0 ∧ v = u := by sorry
theorem back_pure (k y : Nat) (w : Word) : block y w = some (bars k) ↔ y ≤ k ∧ w = single y (k-y) := by sorry
theorem back_single (y b x : Nat) (w : Word) : block x w = some (single y b) ↔ (x ≤ b ∧ w = double x y (b-x)) ∨ (b = 0 ∧ w = bars (y+1)) := by sorry
theorem back_double (x y b z : Nat) (w : Word) : block z w = some (double x y b) ↔ (z ≤ b ∧ w = bars z ++ false :: double x y (b-z)) ∨ (b = 0 ∧ z ≤ y ∧ w = bars z ++ single (x+1) (y-z)) := by sorry
end Roots
namespace Roots
theorem top_scan (k : Nat) (w : Word) : scan (top (2*k)) w = true ↔ w = bars k := by sorry
theorem scan_two {k x y : Nat} (hy : y ≤ k) (w : Word) : scan (x :: y :: top (2*k)) w = true ↔ (x+y ≤ k ∧ w = double x y (k-y-x)) ∨ (y=k ∧ w = bars (y+1)) := by sorry
theorem choice_size {α : Type} (P : Prop) [Decidable P] (a : α) : Size (fun w => P ∧ w = a) (if P then 1 else 0) := by sorry
theorem distinct_words (x y b n : Nat) : double x y b ≠ bars n := by sorry
theorem two_blocks {k x y : Nat} (hy : y ≤ k) : runMult (x :: y :: top (2*k)) = (if x+y ≤ k then 1 else 0) + (if y=k then 1 else 0) := by sorry
theorem three_a (k z x y : Nat) : Size (fun w => x+y ≤ k ∧ block z w = some (double x y (k-y-x))) ((if x+y+z ≤ k then 1 else 0) + (if x+y=k ∧ z ≤ y then 1 else 0)) := by sorry
theorem three_blocks {k z x y : Nat} (hy : y ≤ k) (hz : z ≤ k+1) : runMult (z :: x :: y :: top (2*k)) = (if x+y+z ≤ k then 1 else 0) + (if x+y=k ∧ z ≤ y then 1 else 0) + (if y=k then 1 else 0) := by sorry
end Roots
namespace Roots
theorem tail_pos {x : Nat} {p : List Nat} (h : 0 < runMult (x::p)) : 0 < runMult p := by sorry
theorem clip_cons {x : Nat} {p : List Nat} (h : clip (x::p) = x::p) : x ≤ cap (p.length+1) ∧ clip p = p := by sorry
theorem pure_first {k : Nat} {p : List Nat} (hl : p.length = 2*k+1) {w : Word} (hw : scan ((k+1) :: p) w = true) : w = bars (k+1) := by sorry
theorem too_many {p : List Nat} (h : 1 < runMult p) (a : Word) (ha : ∀ w, scan p w = true → w = a) : False := by sorry
theorem force_tail {k : Nat} {p : List Nat} (hl : p.length = 2*k) (hc : clip p = p) (hp : 0 < runMult p) (hh : holes p = k) : p = top (2*k) := by sorry
theorem even_form {k : Nat} {p : List Nat} (h : Near (2*k+2) p) : ∃ x y, x ≤ k ∧ y ≤ k ∧ p = x :: y :: top (2*k) := by sorry
theorem odd_form {k : Nat} {p : List Nat} (h : Near (2*k+3) p) : ∃ z x y, z ≤ k+1 ∧ x ≤ k ∧ y ≤ k ∧ p = z :: x :: y :: top (2*k) := by sorry
theorem near_even (k : Nat) (f : Nat → Bool) (p : List Nat) : NearTest (2*k+2) f p ↔ f 2 = true ∧ p = 0 :: k :: top (2*k) := by sorry
theorem odd_build {k x y z m : Nat} (hx : x ≤ k) (hy : y ≤ k) (hz : z ≤ k) (hm : 1 < m) (e : runMult (z :: x :: y :: top (2*k)) = m) {f : Nat → Bool} (h : f m = true) : NearTest (2*k+3) f (z :: x :: y :: top (2*k)) := by sorry
theorem near_odd (k : Nat) (f : Nat → Bool) (p : List Nat) : NearTest (2*k+3) f p ↔ (f 3 = true ∧ p = 0 :: 0 :: k :: top (2*k)) ∨ ((f 2 = true ∧ ∃ i, i < k ∧ familyA k i = p) ∨ (f 2 = true ∧ ∃ i, i < k ∧ familyB k i = p)) := by sorry
end Roots
namespace Roots
theorem extend_eq {x y : Nat} {u v : RunsPair} (e : extendPair x u = extendPair y v) : x = y ∧ u = v := by sorry
theorem fits_cons {x y n : Nat} {p q : List Nat} {z : RunsPair} : fits (x :: p) q n (extendPair y z) ↔ min y (cap (p.length + 1)) = x ∧ y - x ≤ n ∧ fits p q (n - (y-x)) z := by sorry
theorem empty_left (q : List Nat) (hq : clip q = q) (n : Nat) : Size (fits [] q n) (ways (holes q + 1) n) := by sorry
theorem pair_excess (p q : List Nat) (hp : clip p = p) (hq : clip q = q) (n : Nat) : Size (fits p q n) (ways (holes p + holes q + 1) n) := by sorry
theorem pair_fibre (p q : List Nat) (hp : clip p = p) (hq : clip q = q) (t : Nat) : Size (fun z : List Nat × List Nat => (clip z.1, clip z.2) = (p, q) ∧ z.1.sum + z.2.sum ≤ t) (shifted (holes p + holes q + 1) (p.sum + q.sum) t) := by sorry
end Roots
namespace Roots
variable {mult : Nat → Map → Nat}
  (sm : ∀ {m : Nat} {g : Map}, Side m g → Size (SR m g) (mult m g))
include sm
theorem size_condition (N : Nat) (a : Nat → Nat) (P : Nat → Prop) (B : Nat → Map → Prop) (s : ∀ m, Size (fun u => Side m u ∧ P (mult m u)) (a m)) (path : ∀ g, B N g → Path N g) (spec : ∀ g k, Size (Root N g) k → (B N g ↔ P k)) (prod : ∀ i j, P (i*j) ↔ P i ∧ P j) : Size (B N) (convolution N a) := by sorry
theorem size_distinct (N : Nat) (a : Nat → Nat) (s : ∀ m, Size (sideDistinct mult m) (a m)) : Size (distinct N) (convolution N a) := by sorry
theorem size_uniqueRoot (N : Nat) (a : Nat → Nat) (s : ∀ m, Size (sideUnique mult m) (a m)) : Size (uniqueRoot N) (convolution N a) := by sorry
omit sm in
theorem size_pair (N i j : Nat) (a : Nat → Nat → Nat) (si : ∀ m, Size (sideExact mult m i) (a m i)) (sj : ∀ m, Size (sideExact mult m j) (a m j)) : Size (pairTarget mult N i j) (crossSum N (fun m => a m i) (fun m => a m j)) := by sorry
theorem size_exactRoots (N k : Nat) (hk : 0 < k) (a : Nat → Nat → Nat) (s : ∀ m i, 0 < i → Size (sideExact mult m i) (a m i)) : Size (exactRoots N k) (exactCensus N k a) := by sorry
end Roots
namespace Roots
theorem charge_false (w : List Bool) : cost (w ++ [false]) = cost w + 1 := by sorry
theorem charge_true (w : List Bool) : cost (w ++ [true]) = cost w + 2 := by sorry
theorem flat_accept {g : Map} (m : Nat) (hg : ∀ i, i ≤ m → g i = 0) (w : List Bool) (hw : cost w = m) : accept g m w = true := by sorry
theorem mult_zero (m : Nat) : mult m (fun _ => 0) = D m := by sorry
theorem must_rise {g : Map} (hg : g 0 = 0) {m : Nat} (hp : 0 < g m) : ∃ i : Nat, ∀ w : List Bool, accept g m w = true → w[i]? = some true := by sorry
theorem erase_rise {w : List Bool} {i : Nat} (h : w[i]? = some true) : cost w = cost (w.eraseIdx i) + 2 ∧ (w.eraseIdx i).insertIdx i true = w := by sorry
theorem good_size (m : Nat) (g : Map) : Size (fun w => cost w = m - g m ∧ accept g m w = true) (mult m g) := by sorry
theorem mult_gap {m : Nat} {g : Map} (h : Side m g) (hp : 0 < g m) : mult m g + D (m - g m - 1) ≤ D (m - g m) := by sorry
theorem ramp_side {c : Nat} (hc : 0 < c) (t : Nat) : Side (c+t) (ramp c t) := by sorry
theorem rises_append (t : Nat) (w : List Bool) : rises t (w ++ [true]) ↔ rises t w := by sorry
theorem ramp_accept {g : Map} {c : Nat} (hc : 0 < c) (hz : ∀ i, i ≤ c → g i = 0) (t : Nat) (he : ∀ i, i < t → edge g (c+i) = true) (w : List Bool) (hw : cost w = c) : accept g (c+t) w = true ↔ rises t w := by sorry
theorem ramp_size (c t : Nat) : Size (fun w => cost w = c ∧ rises t w) (rampCount c t) := by sorry
theorem mult_ramp {c : Nat} (hc : 0 < c) (t : Nat) : mult (c+t) (ramp c t) = if 2*t ≤ c then D (c-2*t) else if c%2 = 0 then 1 else 0 := by sorry
theorem gap_ramp (n : Nat) : gapTarget (n+3) = ramp (n+2) 1 := by sorry
theorem gapTarget_side (n : Nat) : Side (n+3) (gapTarget (n+3)) := by sorry
theorem sharp_gap (n : Nat) : mult (n+3) (gapTarget (n+3)) = D n := by sorry
end Roots
namespace Roots
theorem distinct_formula (N : Nat) : Size (distinct N) (distinctCount N) := by sorry
theorem unique_formula (N : Nat) : Size (uniqueRoot N) (uniqueCount N) := by sorry
theorem distribution_formula (N k : Nat) (hk : 0 < k) : Size (exactRoots N k) (distribution N k) := by sorry
variable {N m k a b l r : Nat} {u v g : Map}
theorem fibre_formula (h : l+r ≤ N) (hu : Side l u) (hv : Side r v) : Size (Root N (join N l r u v)) (mult l u * mult r v) := by sorry
theorem fibre_exists (p : Path N g) : ∃ k, Size (Root N g) k := by sorry
theorem projection (h : a+b ≤ N) : Path N (proj a (N-b)) ∧ proj a (N-b) 0 = a ∧ proj a (N-b) N = N-b ∧ Size (Root N (proj a (N-b))) (D a * D b) := by sorry
theorem side_bound (h : Side m u) : mult m u ≤ D (m-u m) ∧ (mult m u = D (m-u m) ↔ u = fun _ => 0) := by sorry
theorem mul_sharp {x y A B : Nat} (hx : x ≤ A) (hy : y ≤ B) (ha : 0 < A) (hb : 0 < B) (he : x*y = A*B) : x = A ∧ y = B := by sorry
theorem image_extremum (p : Path N g) (s : Size (Root N g) k) : k ≤ D (g 0) * D (N-g N) ∧ (k = D (g 0) * D (N-g N) ↔ g = proj (g 0) (g N)) := by sorry
theorem defect_le (p : Path N g) : defect N g ≤ N := by sorry
theorem rank_extremum (p : Path N g) (s : Size (Root N g) k) : k ≤ D (defect N g) ∧ (k = D (defect N g) ↔ g = proj (g 0) (g N) ∧ (g 0 = 0 ∨ g N = N)) := by sorry
theorem rank_attained (h : a ≤ N) : Path N (proj a N) ∧ defect N (proj a N) = a ∧ Size (Root N (proj a N)) (D a) := by sorry
theorem global_extremum (p : Path N g) (s : Size (Root N g) k) : k ≤ D N ∧ (k = D N ↔ N ≤ 1 ∨ g = (fun _ => 0) ∨ g = (fun _ => N)) := by sorry
theorem reduction (h : Side m u) (hu : u ≠ (fun _ => 0)) : mult m u = 0 ∨ (2 ≤ m-u m ∧ mult m u ≤ D (m-u m-2)) := by sorry
theorem reduce_pair (hu : Side l u) (hv : Side r v) (ne : u ≠ fun _ => 0) : mult l u * mult r v = 0 ∨ (2 ≤ l-u l + (r-v r) ∧ mult l u * mult r v ≤ D (l-u l + (r-v r)-2)) := by sorry
theorem nonprojection_bound (p : Path N g) (s : Size (Root N g) k) (ne : g ≠ proj (g 0) (g N)) : k = 0 ∨ (2 ≤ defect N g ∧ k ≤ D (defect N g-2)) := by sorry
theorem nonprojection_sharp (n : Nat) (h : n+3 ≤ N) : ∃ g, Path N g ∧ defect N g = n+2 ∧ g ≠ proj (g 0) (g N) ∧ Size (Root N g) (D n) := by sorry
end Roots
namespace Roots
theorem layer_of_length {x : List Nat} {a : Nat} (hx : x.length = a) : layer a x.sum (fromRuns x) := by sorry
theorem assemble_inj {a b t : Nat} {test : Nat → Bool} (z w : List Nat × List Nat) (hz : Raw a b t test z) (hw : Raw a b t test w) (e : assemble a b t z = assemble a b t w) : z = w := by sorry
theorem assemble_full {a b t : Nat} {test : Nat → Bool} {z : List Nat × List Nat} (hz : Raw a b t test z) : Full a b t test (assemble a b t z) := by sorry
theorem assemble_onto {a b t : Nat} {test : Nat → Bool} {g : Map} (pg : Full a b t test g) : ∃ z, Raw a b t test z ∧ assemble a b t z = g := by sorry
theorem full_size {a b t k : Nat} {test : Nat → Bool} (s : Size (Raw a b t test) k) : Size (Full a b t test) k := by sorry
end Roots
namespace Roots
theorem pair_list (a b : Nat) (test : Nat → Bool) : Lists (fun z : Pair => z.1.length = a ∧ z.2.length = b ∧ clip z.1 = z.1 ∧ clip z.2 = z.2 ∧ test (runMult z.1 * runMult z.2) = true) (pairs a b test) := by sorry
theorem dimensions {a b : Nat} {test : Nat → Bool} (h : test 0 = false) (z : Pair) (hz : z ∈ pairs a b test) : deg z ≤ a/2+b/2 ∧ baseSum z ≤ cutoff a + cutoff b := by sorry
theorem full_formula (a b t : Nat) (test : Nat → Bool) : Size (Full a b t test) (fullCount a b test t) := by sorry
theorem full_stable (a b : Nat) (test : Nat → Bool) (h : test 0 = false) : Poly (a/2+b/2) (cutoff a + cutoff b) (fullCount a b test) := by sorry
theorem full_degree (a b : Nat) (test : Nat → Bool) (h : test 0 = false) (h1 : test 1 = true) (t : Nat) (ht : cutoff a + cutoff b ≤ t) : 0 < diffs (a/2+b/2) (fun i => (fullCount a b test i : Int)) t := by sorry
end Roots
namespace Roots
theorem positive_below (d : Nat) (f : Nat → Int) (h : ∃ b, ∀ n, b ≤ n → 0 < diffs d f n) : ∃ b, ∀ n, b ≤ n → 0 < f n := by sorry
theorem diffs_sub_mul (d : Nat) (f g : Nat → Int) (k : Int) (n : Nat) : diffs d (fun i => f i - k * g i) n = diffs d f n - k * diffs d g n := by sorry
theorem multiple_drop (a b : Nat) (test : Nat → Bool) (h : test 0 = false) (h1 : test 1 = false) (t : Nat) (ht : cutoff a + cutoff b ≤ t) : diffs (a/2+b/2) (fun i => (fullCount a b test i : Int)) t = 0 := by sorry
theorem density (a b K : Nat) : ∃ B, ∀ t, B ≤ t → K * multiCount a b t < positiveCount a b t := by sorry
end Roots
namespace Roots
theorem ways_step (j n : Nat) : ways (j+1) (n+1) = ways (j+1) n + ways j (n+1) := by sorry
theorem ways_binomial (h n : Nat) : ways (h+1) n = binomial (n+h) h := by sorry
theorem leading_fibre (a b : Nat) (test : Nat → Bool) (hz : test 0 = false) (ho : test 1 = true) : ((pairs a b test).filter (fun z => deg z == a/2 + b/2)).length = alpha a * alpha b := by sorry
theorem leading_value (a b : Nat) (test : Nat → Bool) (hz : test 0 = false) (ho : test 1 = true) (t : Nat) (ht : cutoff a + cutoff b ≤ t) : diffs (a/2+b/2) (fun i => (fullCount a b test i : Int)) t = ((alpha a * alpha b : Nat) : Int) := by sorry
end Roots
namespace Roots
theorem guarded {α : Type} {P : α → Prop} {n : Nat} (h : Size P n) (b : Bool) : Size (fun x => b = true ∧ P x) (if b then n else 0) := by sorry
theorem one_pattern (p : List Nat) : Size (fun q => q=p) 1 := by sorry
theorem next_size (c : Nat) (f : Nat → Bool) : Size (NearTest c f) (beta c f) := by sorry
theorem top_one {a : Nat} {p : List Nat} (h : Hottest a p) : runMult p = 1 := by sorry
theorem big_sides {a b : Nat} {f : Nat → Bool} (h0 : f 0 = false) (h1 : f 1 = false) {z : Pair} (hz : z ∈ pairs a b f) : deg z < a/2+b/2 ∧ 1 < runMult z.1 * runMult z.2 := by sorry
theorem secondary_fibre {a b : Nat} {f : Nat → Bool} (h0 : f 0 = false) (h1 : f 1 = false) : ((pairs a b f).filter (fun z => deg z == a/2+b/2-1)).length = correction a b f := by sorry
theorem secondary_value (a b : Nat) (f : Nat → Bool) (h0 : f 0 = false) (h1 : f 1 = false) (t : Nat) (ht : cutoff a + cutoff b ≤ t) : diffs (a/2+b/2-1) (fun i => (fullCount a b f i : Int)) t = ((correction a b f : Nat) : Int) := by sorry
end Roots
namespace Roots
theorem delta_diffs (d : Nat) (f : Nat → Int) : delta (diffs d f) = diffs (d+1) f := by sorry
theorem delta_mul_arg (d : Nat) (f : Nat → Int) (t : Nat) : diffs (d+1) (fun i => (i : Int) * f i) t = ((t : Int)+d+1)*diffs (d+1) f t + ((d : Int)+1)*diffs d f t := by sorry
theorem scaled_rate (a b : Nat) (f : Nat → Bool) (h0 : f 0 = false) (h1 : f 1 = false) (hd : 0 < a/2+b/2) (p q : Int) (h : p * ((alpha a * alpha b : Nat) : Int) > q * (((a/2+b/2) * correction a b f : Nat) : Int)) : ∃ B, ∀ t, B ≤ t → p * (positiveCount a b t : Int) > q * ((t : Int) * fullCount a b f t) := by sorry
theorem trivial_margins (a b : Nat) (f : Nat → Bool) (h0 : f 0 = false) (h1 : f 1 = false) (hd : a/2+b/2 = 0) (t : Nat) : fullCount a b f t = 0 := by sorry
theorem correction_pos (a b : Nat) (hd : 0 < a/2+b/2) : 0 < correction a b (fun k => decide (1 < k)) := by sorry
end Roots
namespace Roots
theorem reduced_shift {p : List Nat} (hc : clip p = p) (hv : Valid p) : p.sum + p.length/2 ≤ cutoff p.length + holes p := by sorry
theorem pair_shift {a b : Nat} {f : Nat → Bool} (h : f 0 = false) {z : Pair} (hz : z ∈ pairs a b f) : baseSum z + (a/2 + b/2) ≤ cutoff a + cutoff b + deg z := by sorry
theorem shifted_binomial (s h t : Nat) (ht : s ≤ t + h) : shifted (h+1) s t = binomial (t+h-s) h := by sorry
theorem early_formula (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) : fullCount a b f t = ((pairs a b f).map (fun z => binomial (t+deg z-baseSum z) (deg z))).sum := by sorry
theorem binom_diff (s h d : Nat) (hh : h ≤ d) (t : Nat) (ht : s ≤ t+h) : diffs d (fun i => (binomial (i+h-s) h : Int)) t = if h = d then 1 else 0 := by sorry
theorem early_count (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (d : Nat) (hd : ∀ z, z ∈ pairs a b f → deg z ≤ d) (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) : diffs d (fun i => (fullCount a b f i : Int)) t = (((pairs a b f).filter (fun z => deg z == d)).length : Int) := by sorry
theorem early_stable (a b : Nat) (f : Nat → Bool) (h : f 0 = false) : Poly (a/2+b/2) (cutoff a + cutoff b - (a/2+b/2)) (fullCount a b f) := by sorry
theorem early_leading (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (h1 : f 1 = true) (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) : diffs (a/2+b/2) (fun i => (fullCount a b f i : Int)) t = ((alpha a * alpha b : Nat) : Int) := by sorry
theorem early_secondary (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (h1 : f 1 = false) (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) : diffs (a/2+b/2-1) (fun i => (fullCount a b f i : Int)) t = ((correction a b f : Nat) : Int) := by sorry
theorem early_drop (a b : Nat) (f : Nat → Bool) (h : f 0 = false) (h1 : f 1 = false) (t : Nat) (ht : cutoff a + cutoff b - (a/2+b/2) ≤ t) : diffs (a/2+b/2) (fun i => (fullCount a b f i : Int)) t = 0 := by sorry
end Roots
namespace Roots
theorem relabel_eight : (∀ i, i ≤ 7 → flipEight i ≤ 7 ∧ flipEight (flipEight i) = i ∧ exampleEight 5 (flipEight i) = flipEight (exampleEight 6 i)) ∧ (∀ j, j = 5 ∨ j = 6 → Side 7 (exampleEight j) ∧ exampleEight j 0 = 0 ∧ exampleEight j 7 = 2) := by sorry
theorem labelled_fibres : Size (Root 7 (exampleEight 6)) 2 ∧ Size (Root 7 (exampleEight 5)) 3 := by sorry
theorem eight_patterns :
    let p := [0,1,0,1,0]
    let q := [0,0,1,1,0]
    (List.range 8).map (exampleEight 6) = [0,0,0,1,1,1,2,2] ∧
    (List.range 8).map (exampleEight 5) = [0,0,0,1,1,2,2,2] ∧
    (List.range 8).map (fromRuns p) = (List.range 8).map (exampleEight 6) ∧
    (List.range 8).map (fromRuns q) = (List.range 8).map (exampleEight 5) ∧
    clip p = p ∧ clip q = q ∧ runMult p = 2 ∧ runMult q = 3 ∧
    (List.range 8).map flipEight = [0,2,1,6,7,5,3,4] := by sorry
end Roots
namespace Roots
theorem read_cut (g : Map) (m : Nat) (w : Word) : readQ (cut g 0 m) w = accept g m w := by sorry
theorem cost_add (u v : Word) : cost (u ++ v) = cost u + cost v := by sorry
theorem cost_zeros (n : Nat) : cost (zeros n) = n := by sorry
theorem remove_prefix (p w z : Word) : readQ (zeros p.length ++ z) (p ++ w) = readQ z (w ++ zeros (ones p)) := by sorry
theorem short_fails (j t : Nat) (z : Word) : readQ (zeros j ++ true :: z) (zeros t) = false := by sorry
theorem split_at_rise (j : Nat) (z w : Word) (h : readQ (zeros j ++ true :: z) w = true) : ∃ p q : Word, p.length = j ∧ w = p ++ true :: q := by sorry
theorem after_rise (p q z : Word) : readQ (zeros p.length ++ true :: z) (p ++ true :: q) = readQ z (q ++ zeros (ones p) ++ [true]) := by sorry
theorem all_flat (w : Word) : readQ (zeros (cost w)) w = true := by sorry
theorem last_domino (z : Word) : readQ z [true] = true ↔ ∃ r, z = bars r ++ zeros 2 := by sorry
theorem flat_domino (z : Word) (q : Nat) : readQ z (zeros q ++ [true]) = true ↔ ∃ r, z = zeros q ++ (bars r ++ zeros 2) := by sorry
end Roots
namespace Roots
theorem erase_mid (p q : Word) : (p ++ true :: q).eraseIdx p.length = p ++ q ∧ (p ++ true :: q)[p.length]? = some true := by sorry
theorem remainder_size {m n j : Nat} {g : Map} {z : Word} (hc : m-g m = n+2) (he : cut g 0 m = zeros j ++ true :: z) : Size (Remainder n j z) (mult m g) := by sorry
theorem covers {n j k : Nat} {z : Word} (sz : Size (Remainder n j z) k) : k = D n ↔ ∀ w, cost w = n → Remainder n j z w := by sorry
theorem word_length (n j : Nat) : (∀ w : Word, cost w = n → j ≤ w.length) ↔ j ≤ (n+1)/2 := by sorry
theorem covers_iff {n j k : Nat} {z : Word} (sz : Size (Remainder n j z) k) : k = D n ↔ j ≤ (n+1)/2 ∧ ∀ p q : Word, p.length = j → cost (p ++ q) = n → readQ z (q ++ zeros (ones p) ++ [true]) = true := by sorry
end Roots
namespace Roots
theorem zero_count (j : Nat) : ones (zeros j) = 0 := by sorry
theorem late_fails (l r : Nat) : readQ (zeros (l+2) ++ (bars (r+1) ++ zeros 2)) ((true :: zeros l) ++ [true]) = false := by sorry
theorem light_word {v : Word} (h : cost v ≤ 1) : v = zeros (cost v) := by sorry
theorem remainder_sharp {n j k : Nat} {z : Word} (sz : Size (Remainder n j z) k) : k = D n ↔ j ≤ (n+1)/2 ∧ ∃ r, z = zeros (n-j) ++ (bars r ++ zeros 2) ∧ (r = 0 ∨ n-j ≤ 1) := by sorry
theorem first_one {m : Nat} {g : Map} (h : g 0 = 0) (hm : 0 < g m) : ∃ j z, cut g 0 m = zeros j ++ true :: z := by sorry
theorem side_gap_eq {m n : Nat} {u : Map} (hu : Side m u) (hp : 0 < u m) (hc : m-u m = n+2) : mult m u = D n ↔ SharpWord n (cut u 0 m) := by sorry
theorem pair_gap_eq {l r : Nat} {u v : Map} (hu : Side l u) (hv : Side r v) (hp : 0 < u l) : mult l u * mult r v = D (l-u l + (r-v r) - 2) ↔ ∃ n, l-u l = n+2 ∧ SharpWord n (cut u 0 l) ∧ v = (fun _ => 0) ∧ (n = 0 ∨ r = 0) := by sorry
end Roots
namespace Roots
variable {N : Nat} {g : Map}
theorem Path.image_interval (p : Path N g) (j : Nat) : (∃ i, i ≤ N ∧ g i = j) ↔ g 0 ≤ j ∧ j ≤ g N := by sorry
theorem path_iff_order_interval (bound : ∀ i, i ≤ N → g i ≤ N) (stop : ∀ i, N ≤ i → g i = g N) : Path N g ↔ (∀ i j, i ≤ j → j ≤ N → g i ≤ g j) ∧ ∀ y, g 0 ≤ y → y ≤ g N → ∃ i, i ≤ N ∧ g i = y := by sorry
theorem Path.rank_size (p : Path N g) : Size (fun j => ∃ i, i ≤ N ∧ g i = j) (N+1-defect N g) := by sorry
theorem Path.idem_iff (p : Path N g) : sq g = g ↔ g = proj (g 0) (g N) := by sorry
end Roots
namespace Roots
theorem checked_samples : (List.range 9).map sample = [(1,1),(1,1),(1,0),(2,1),(4,3),(7,4),(13,8),(24,15),(43,24)] := by sorry
theorem checked_totals : (List.range 10).map (fun N => (distinctCount N, uniqueCount N)) = [(1,1),(3,3),(6,4),(12,6),(25,14),(51,28),(103,53),(207,105),(411,200),(809,374)] := by sorry
theorem checked_example : good 5 exampleTarget = [[false,true,false],[true,true]] ∧ sq (fun i => min (i/2) 2) = exampleTarget := by sorry
theorem checked_other : sq (fun i => if i < 5 then i/2 else 3) = exampleTarget := by sorry
end Roots
namespace Roots
theorem image_max_idempotent {N k : Nat} {g : Map} (p : Path N g) (h : Size (Root N g) k) : k = D (g 0) * D (N - g N) ↔ sq g = g := by sorry
theorem example_patterns : ((pairs 3 0 (fun k => decide (0 < k))).map (fun z => (z.1,z.2,runMult z.1,deg z,baseSum z))) = [([0,0,0],[],3,0,0),([0,1,0],[],1,1,1),([1,0,0],[],1,0,1),([1,1,0],[],1,1,2)] := by sorry
theorem one_box (n : Nat) : ways 1 n = 1 := by sorry
theorem two_boxes (n : Nat) : ways 2 n = n+1 := by sorry
theorem example_margins (t : Nat) : positiveCount 3 0 t = 2*t+1 ∧ fullCount 3 0 (fun k => decide (k=1)) t = 2*t := by sorry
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
    (cut h 0 5).reverse = [false,true,false,true,true] := by sorry
theorem example_column (t : Nat) : ((pairs 3 0 (fun k => decide (0 < k))).map (fun z => shifted (deg z + 1) (baseSum z) t)) = [1, t, if 0 < t then 1 else 0, t-1] := by sorry
theorem example_threshold : cutoff 3 + cutoff 0 - (3/2+0/2) = 1 ∧ shifted 1 1 0 = 0 ∧ shifted 2 2 0 = 0 ∧ (1 : Int) + ((0 : Int)-1) = 0 ∧ ∀ t, positiveCount 3 0 t = 2*t+1 ∧ fullCount 3 0 (fun k => decide (k=1)) t = 2*t := by sorry
end Roots
