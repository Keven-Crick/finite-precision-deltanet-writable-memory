import Init
namespace Port

-- Integer lattice nearest-even; s is one spacing in the given binade.
def rn (n s : Int) : Int :=
  let lo := n - n % s
  if 2 * (n % s) < s ∨ (2 * (n % s) = s ∧ (n / s) % 2 = 0)
    then lo else lo + s

theorem err (n s : Int) (h : 0 < s) :
    -s ≤ 2*(rn n s - n) ∧ 2*(rn n s - n) ≤ s := by
  have := Int.emod_nonneg n (by omega : s ≠ 0)
  have := Int.emod_lt_of_pos n h
  unfold rn
  dsimp only
  split <;> omega

-- Counterexamples in ticks of 2^-23 recovered bytes. Products in [128,256)
-- have spacing 128. The final small differences are exactly representable.
def u : Int := 8388607
def first : Int := rn (255*u) 128
def reset : Int := first - 255*u
def start : Int := rn (154*u) 128
def lastTerm : Int := rn (-197*u) 128
def localDot : Int := rn (43*u + lastTerm) 128
def randomZero : Int := start + localDot

theorem coeff : u + 1 = 2^23 := by decide
theorem product : first = 255*8388608 - 256 := by decide
theorem resetRead : reset = -1 := by decide
theorem separate : first + rn (-255*u) 128 = 0 := by decide
theorem entry : start = 154*8388608 - 128 := by decide
theorem negative : lastTerm = -197*8388608 + 256 := by decide
theorem chunk : localDot = -154*8388608 + 256 := by decide
theorem secondRead : randomZero = 128 := by decide
theorem resetScored : rn reset 8388608 = 0 := by decide
theorem secondScored : rn randomZero 8388608 = 0 := by decide
theorem endReset : (0:Int) + 255 - 255 = 0 := by decide
theorem endRandom : (154:Int) + 43 - 197 = 0 := by decide

-- Guarded scalar reduction. Unit 2^-33 byte; center z is an exact integer.
-- Spacing of positive magnitudes near z, with edge chosen towards residual.
def step (z r : Int) : Int :=
  let t := if r < 0 then 2*z-1 else 2*z
  if t < 2 then 512 else if t < 4 then 1024 else if t < 8 then 2048
  else if t < 16 then 4096 else if t < 32 then 8192 else if t < 64 then 16384
  else if t < 128 then 32768 else if t < 256 then 65536 else if t < 512 then 131072 else 262144

theorem spacing (z r : Int) : 512 ≤ step z r ∧ step z r ≤ 262144 := by
  unfold step
  dsimp only
  generalize (if r < 0 then 2*z-1 else 2*z) = t
  repeat' first | decide | split

-- The center has even grid index for FP32; translate before rounding.
def inner (x d : Int) :=
  if d = 0 then -x else d*8589934592 + rn (-x) (if d > 0 then step d (-x) else step (-d) x)

theorem tiny (x s : Int) (hx : 1 ≤ x) (hu : x ≤ 256) (hs : 512 ≤ s) : rn (-x) s = 0 := by
  have ha : -x % s = s-x := by
    rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  have hb : -x / s = -1 := by
    exact Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega)
  unfold rn
  dsimp only
  rw [ha,hb]
  split <;> omega

theorem delta (x d : Int) (l : 1 ≤ x) (h : x ≤ 256) (ne : d ≠ 0) :
    inner x d = d*8589934592 := by
  unfold inner
  rw [ite_eq_right ne, tiny x _ l h (by split <;> exact (spacing _ _).1), Int.add_zero]

def store (x d : Int) :=
  let z := x+d
  let r := inner x d - d*8589934592
  z*8589934592 + rn r (step z r)

theorem state (x d : Int) (l : 1 ≤ x) (h : x ≤ 256) :
    store x d = (x+d)*8589934592 := by
  unfold store
  dsimp only
  by_cases k : d = 0
  · subst d
    simp only [inner, ite_true, Int.zero_mul, Int.sub_zero]
    rw [tiny x _ l h (spacing _ _).1, Int.add_zero]
  · rw [delta x d l h k, Int.sub_self]
    have := err 0 (step (x+d) 0) (by have := spacing (x+d) 0; omega)
    have hn : rn 0 (step (x+d) 0) = 0 := by
      have hs := (spacing (x+d) 0).1
      unfold rn
      simp [show 0 < step (x+d) 0 by omega]
    rw [hn, Int.add_zero]

-- Query arithmetic in 2^-56 byte units. Any binade spacings up to
-- 2^-15; spacing 1 also admits exact intermediate products (FMA).
structure Grid where
  s : Int
  pos : 0 < s
  cap : s ≤ 2199023255552

def query (x d : Int) (a b c : Grid) :=
  rn (rn (x*8589934592*8388607) a.s + rn (inner x d*8388607) b.s) c.s

theorem window (x y : Int) (hx : 1 ≤ x) (ux : x ≤ 256) (hy : 1 ≤ y) (uy : y ≤ 256)
    (a b c : Grid) :
    let r := query x (y-x) a b c - y*72057594037927936;
    -6000000000000 ≤ r ∧ r ≤ 6000000000000 := by
  have hd : -256 ≤ inner x (y-x) - (y-x)*8589934592 ∧ inner x (y-x) - (y-x)*8589934592 ≤ 0 := by
    by_cases h : y-x = 0
    · rw [h]; simp only [inner, ite_true]; omega
    · rw [delta x _ hx ux h]; omega
  have ha := err (x*8589934592*8388607) _ a.pos
  have hb := err (inner x (y-x)*8388607) _ b.pos
  have hc := err (rn (x*8589934592*8388607) a.s + rn (inner x (y-x)*8388607) b.s) _ c.pos
  have := a.cap
  have := b.cap
  have := c.cap
  unfold query
  dsimp only
  omega

-- Strictly interior BF16 cell. rn is applied to absolute coordinates,
-- to respect the parity of odd BF16 significands.
theorem cell (n z s : Int) (hd : s ∣ z) (hl : -s < 2*(n-z)) (hu : 2*(n-z) < s) :
    rn n s = z := by
  obtain ⟨m, hm⟩ := hd
  have hs : 0 < s := by omega
  have h := err n s hs
  have dvd : s ∣ rn n s := by
    unfold rn
    dsimp only
    have he := Int.emod_add_mul_ediv n s
    split
    · exact ⟨n/s, by omega⟩
    · exact ⟨n/s+1, by rw [Int.mul_add, Int.mul_one]; omega⟩
  obtain ⟨k,hk⟩ := dvd
  rcases Int.lt_trichotomy k m with lt|eq|gt
  · have := Int.mul_le_mul_of_nonneg_left (show k+1 ≤ m by omega) (Int.le_of_lt hs)
    rw [Int.mul_add, Int.mul_one] at this
    omega
  · rw [hk,eq,← hm]
  · have := Int.mul_le_mul_of_nonneg_left (show m+1 ≤ k by omega) (Int.le_of_lt hs)
    rw [Int.mul_add, Int.mul_one] at this
    omega

def bfGap (y r : Int) := step y r * 549755813888

theorem bfAligned (y r : Int) (ly : 1 ≤ y) (uy : y ≤ 256) :
    bfGap y r ∣ y*72057594037927936 := by
  unfold bfGap step
  dsimp only
  generalize ht : (if r < 0 then 2*y-1 else 2*y) = t
  have : t ≤ 2*y := by split at ht <;> omega
  repeat' first | split | omega

def readOut (n y : Int) := rn n (bfGap y (n - y*72057594037927936))

theorem immediate (x y : Int) (hx : 1 ≤ x) (ux : x ≤ 256) (hy : 1 ≤ y) (uy : y ≤ 256)
    (a b c : Grid) : readOut (query x (y-x) a b c) y = y*72057594037927936 := by
  have hw := window x y hx ux hy uy a b c
  have hs := (spacing y (query x (y-x) a b c - y*72057594037927936)).1
  apply cell _ _ _ (bfAligned y _ hy uy) <;> unfold bfGap <;> omega

def enc (i : Fin 256) : Int := i.val + (1:Int)

theorem limits (i : Fin 256) : 1 ≤ enc i ∧ enc i ≤ 256 := by unfold enc; omega

theorem allPairs (i j : Fin 256) (a b c : Grid) :
    readOut (query (enc i) (enc j - enc i) a b c) (enc j) = (j.val + (1:Int))*72057594037927936 ∧
    store (enc i) (enc j - enc i) = (j.val + (1:Int))*8589934592 := by
  obtain ⟨hx,ux⟩ := limits i
  obtain ⟨hy,uy⟩ := limits j
  refine ⟨immediate _ _ hx ux hy uy a b c, ?_⟩
  rw [state _ _ hx ux]; unfold enc; omega

-- One-hot aliases; no key (padding) has zero dot with every row.
abbrev Key := Option (Fin 127)
def dot (p q : Key) : Int := if p = q ∧ p ≠ none then 1 else 0
def Guard (k : Fin 64 → Key) : Prop := ∀ i j, i ≠ j → k i ≠ none → k i ≠ k j

theorem offDiag (k : Fin 64 → Key) (h : Guard k) (i j : Fin 64) (ne : i ≠ j) :
    dot (k i) (k j) = 0 := by
  unfold dot
  split
  · rename_i e; exact False.elim (h i j ne e.2 e.1)
  · rfl

theorem diag (r : Fin 127) : dot (some r) (some r) = 1 := by simp [dot]
theorem pad (r : Key) : dot none r = 0 := by simp [dot]

theorem guarded (k : Fin 64 → Key) (h : Guard k) (t : Fin 64) (live : k t ≠ none)
    (i j : Fin 256) (a b c : Grid) :
    (∀ v, dot (k t) (k v) = if t = v then 1 else 0) ∧
    readOut (query (enc i) (enc j - enc i) a b c) (enc j) = (j.val + (1:Int))*72057594037927936 ∧
    store (enc i) (enc j - enc i) = (j.val + (1:Int))*8589934592 := by
  refine ⟨?_,allPairs i j a b c⟩
  intro v
  split
  · subst v; simp [dot,live]
  · exact offDiag k h _ _ (by assumption)
end Port
