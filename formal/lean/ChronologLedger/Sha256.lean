import Std

namespace ChronologLedger

def bigEndian (width n : Nat) : ByteArray :=
  ⟨((List.range width).map fun i => (n >>> (8 * (width - 1 - i))).toUInt8).toArray⟩

def fromBigEndian (b : ByteArray) : Nat :=
  b.data.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- What is written in as many bytes as it needs is read as it was. -/
theorem fromBigEndian_bigEndian (width n : Nat) : fromBigEndian (bigEndian width n) = n % 256 ^ width := by
  have folds : ∀ (w acc : Nat), ((List.range w).map fun i => (n >>> (8 * (w - 1 - i))).toUInt8).foldl
      (fun acc x => acc * 256 + x.toNat) acc = acc * 256 ^ w + n % 256 ^ w := by
    intro w
    induction w with
    | zero => intro acc; simp [Nat.mod_one]
    | succ w ih =>
      intro acc
      have tail : ((fun i => (n >>> (8 * (w + 1 - 1 - i))).toUInt8) ∘ Nat.succ) = fun i => (n >>> (8 * (w - 1 - i))).toUInt8 := by
        funext i
        simp only [Function.comp_apply]
        congr 3
        omega
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, tail, List.foldl_cons, ih]
      have digit : ((n >>> (8 * (w + 1 - 1 - 0))).toUInt8).toNat = n / 256 ^ w % 256 := by
        rw [show w + 1 - 1 - 0 = w by omega, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
        simp
      rw [digit, Nat.pow_succ, Nat.mod_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.mul_comm (n / 256 ^ w % 256)]
      omega
  unfold fromBigEndian bigEndian
  rw [← Array.foldl_toList]
  simpa using folds width 0

theorem fromBigEndian_lt {b : ByteArray} {n : Nat} (size : b.size = n) : fromBigEndian b < 256 ^ n := by
  have folds : ∀ (xs : List UInt8) (acc : Nat), xs.foldl (fun acc x => acc * 256 + x.toNat) acc < (acc + 1) * 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      have := ih (acc * 256 + x.toNat)
      have lt := x.toNat_lt
      refine Nat.lt_of_lt_of_le this ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (256 ^ _) 256, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
  unfold fromBigEndian
  rw [← Array.foldl_toList]
  simpa [← size] using folds b.data.toList 0

theorem bigEndian_size (width n : Nat) : (bigEndian width n).size = width := by simp [bigEndian, ByteArray.size]

def uint32be (n : Nat) : ByteArray := bigEndian 4 n

private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rotr (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

/- No indexing here can panic: an app that is proved computes this too, and what a panic says can't be computed there. -/
@[inline] private def byteAt (msg : ByteArray) (i : Nat) : UInt8 := if h : i < msg.size then msg[i] else 0

private def compress (state : Array UInt32) (msg : ByteArray) (start : Nat) : Array UInt32 := Id.run do
  let mut words : Array UInt32 := #[]
  for j in [:16] do
    let i := start + 4 * j
    let w := ((byteAt msg i).toUInt32 <<< 24) ||| ((byteAt msg (i+1)).toUInt32 <<< 16) |||
      ((byteAt msg (i+2)).toUInt32 <<< 8) ||| (byteAt msg (i+3)).toUInt32
    words := words.push w
  for i in [16:64] do
    let x := words.getD (i-15) 0
    let y := words.getD (i-2) 0
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    words := words.push (words.getD (i-16) 0 + s0 + words.getD (i-7) 0 + s1)
  let mut a := state.getD 0 0
  let mut b := state.getD 1 0
  let mut c := state.getD 2 0
  let mut d := state.getD 3 0
  let mut e := state.getD 4 0
  let mut f := state.getD 5 0
  let mut g := state.getD 6 0
  let mut h := state.getD 7 0
  for i in [:64] do
    let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := h + s1 + ch + roundConstants.getD i 0 + words.getD i 0
    let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let t2 := s0 + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[state.getD 0 0 + a, state.getD 1 0 + b, state.getD 2 0 + c, state.getD 3 0 + d,
           state.getD 4 0 + e, state.getD 5 0 + f, state.getD 6 0 + g, state.getD 7 0 + h]

/-- FIPS 180-4, sections 5.1.1 and 6.2. All round additions wrap at 32 bits. -/
def sha256 (input : ByteArray) : ByteArray := Id.run do
  let mut padded := input.push 0x80
  for _ in [:(119 - input.size % 64) % 64] do
    padded := padded.push 0
  padded := padded ++ bigEndian 8 (8 * input.size)
  let mut state : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for i in [:padded.size / 64] do
    state := compress state padded (64 * i)
  return state.foldl (fun acc w => acc ++ uint32be w.toNat) ByteArray.empty

theorem sha256_size (input : ByteArray) : (sha256 input).size = 32 := by
  have words : ∀ (l : List UInt32) (acc : ByteArray), (l.foldl (fun acc w => acc ++ uint32be w.toNat) acc).size = acc.size + 4 * l.length := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons w l ih => intro acc; rw [List.foldl_cons, ih, ByteArray.size_append, uint32be, bigEndian_size, List.length_cons]; omega
  have rounds : ∀ (padded : ByteArray) (l : List Nat) (s : Array UInt32), s.size = 8 →
      (l.foldl (fun s i => compress s padded (64 * i)) s).size = 8 := by
    intro padded l
    induction l with
    | nil => intro _ h; exact h
    | cons i l ih => intro s _; exact ih _ (by unfold compress; rfl)
  unfold sha256
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure]
  rw [← Array.foldl_toList, words]
  rw [Array.length_toList, rounds _ _ _ rfl]; rfl

end ChronologLedger
