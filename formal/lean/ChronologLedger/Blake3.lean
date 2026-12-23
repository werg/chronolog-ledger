import ChronologLedger.Cbor

/-!
# BLAKE3, plain and keyed

The hash of the state tree (`StateTreeLayout.lean`), for inputs of any length and 32 bytes out. Nothing is
proved about it but the length of what it gives; that no two inputs of a proof collide is always a hypothesis.
-/

namespace ChronologLedger.Blake3

/-- Eight words: a chaining value, or a key. -/
structure Words where
  (a b c d e f g h : UInt32)

def iv : Words := ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

def leByte (w : UInt32) (i : UInt32) : UInt8 := (w >>> (8 * i)).toUInt8
def leBytes (w : UInt32) : List UInt8 := [leByte w 0, leByte w 1, leByte w 2, leByte w 3]
def Words.bytes (w : Words) : ByteArray :=
  ⟨(leBytes w.a ++ leBytes w.b ++ leBytes w.c ++ leBytes w.d ++ leBytes w.e ++ leBytes w.f ++ leBytes w.g ++ leBytes w.h).toArray⟩
theorem Words.bytes_size (w : Words) : w.bytes.size = 32 := rfl

/-- The little-endian word at `i`; past the end there are zeros. -/
def word (b : ByteArray) (i : Nat) : UInt32 :=
  let at_ := fun j => (b[i + j]?.getD 0).toUInt32
  at_ 0 ||| (at_ 1 <<< 8) ||| (at_ 2 <<< 16) ||| (at_ 3 <<< 24)
def Words.read (b : ByteArray) : Words := ⟨word b 0, word b 4, word b 8, word b 12, word b 16, word b 20, word b 24, word b 28⟩

def chunkStart : UInt32 := 1
def chunkEnd : UInt32 := 2
def parent : UInt32 := 4
def rootFlag : UInt32 := 8
def keyed : UInt32 := 16

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] private def mix (s : Array UInt32) (a b c d : Nat) (x y : UInt32) : Array UInt32 :=
  let (va, vb, vc, vd) := (s[a]!, s[b]!, s[c]!, s[d]!)
  let va := va + vb + x
  let vd := rotr (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotr (vb ^^^ vc) 12
  let va := va + vb + y
  let vd := rotr (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotr (vb ^^^ vc) 7
  (((s.set! a va).set! b vb).set! c vc).set! d vd

private def order : Array Nat := #[2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- One step: 64 bytes at `start` (zeros past the end) into the chaining value. -/
def compress (cv : Words) (input : ByteArray) (start size : Nat) (counter : Nat) (flags : UInt32) : Words := Id.run do
  let mut m : Array UInt32 := (List.range 16).toArray.map fun i => word input (start + 4 * i)
  let mut s : Array UInt32 := #[cv.a, cv.b, cv.c, cv.d, cv.e, cv.f, cv.g, cv.h, iv.a, iv.b, iv.c, iv.d,
    counter.toUInt32, (counter >>> 32).toUInt32, size.toUInt32, flags]
  for _ in [:7] do
    s := mix s 0 4 8 12 m[0]! m[1]!
    s := mix s 1 5 9 13 m[2]! m[3]!
    s := mix s 2 6 10 14 m[4]! m[5]!
    s := mix s 3 7 11 15 m[6]! m[7]!
    s := mix s 0 5 10 15 m[8]! m[9]!
    s := mix s 1 6 11 12 m[10]! m[11]!
    s := mix s 2 7 8 13 m[12]! m[13]!
    s := mix s 3 4 9 14 m[14]! m[15]!
    m := order.map (m[·]!)
  let w := fun i => s[i]! ^^^ s[i + 8]!
  return ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩

/-- The chaining value of a chunk of at most 1,024 bytes; `last` is added to its last step's flags. -/
def chunk (key : Words) (mode : UInt32) (input : ByteArray) (number : Nat) (last : UInt32) : Words := Id.run do
  let blocks := max 1 ((input.size + 63) / 64)
  let mut cv := key
  for i in [:blocks] do
    let flags := mode ||| (if i == 0 then chunkStart else 0) ||| (if i + 1 == blocks then chunkEnd ||| last else 0)
    cv := compress cv input (64 * i) (min 64 (input.size - 64 * i)) number flags
  return cv

/-- The tree over the chunks of `input`, the first of which has the number `number`. -/
def tree (key : Words) (mode : UInt32) : Nat → ByteArray → Nat → UInt32 → Words
  | 0, input, number, last => chunk key mode input number last
  | fuel + 1, input, number, last =>
    if input.size ≤ 1024 then chunk key mode input number last
    else
      -- On the left the largest power of two chunks that leaves something for the right
      let left := 2 ^ Nat.log2 ((input.size - 1) / 1024)
      let l := tree key mode fuel (input.extract 0 (1024 * left)) number 0
      let r := tree key mode fuel (input.extract (1024 * left) input.size) (number + left) 0
      compress key (l.bytes ++ r.bytes) 0 64 0 (mode ||| parent ||| last)

def hash (input : ByteArray) : Digest32 := (tree iv 0 64 input 0 rootFlag).bytes
def keyedHash (key : Digest32) (input : ByteArray) : Digest32 := (tree (Words.read key) keyed 64 input 0 rootFlag).bytes

theorem hash_size (input : ByteArray) : (hash input).size = 32 := rfl
theorem keyedHash_size (key : Digest32) (input : ByteArray) : (keyedHash key input).size = 32 := rfl

/-! Byte `i` of the input is `i % 251`, as in BLAKE3's published vectors. The key is the bytes 0 to 31. The
    results are those of `@noble/hashes`. -/

private def input (n : Nat) : ByteArray := ⟨(Array.range n).map fun i => (i % 251).toUInt8⟩
private def vectors : List (Nat × Nat × Nat) := [
  (0, 0xaf1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262, 0x73492b19995d71cdb1e9d74decc09809eb732f1b00bc95c27cb15f9dd4d6478f),
  (1, 0x2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213, 0xd08b45c6b127ee94f3f8527a0b82a5f80be1695a0eaec6022e772c0eb95a7e8b),
  (64, 0x4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98, 0xcfaf838ff320e0d87301dcba02b1a4bb397d65119f57403df2817a51d4025f9b),
  (65, 0xde1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee, 0xd8a45528bfa93a0d9b7bf4c840b68f64af0b9ad3d0bbd6c1421c2a4cf1cdf3b4),
  (1024, 0x42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7, 0xf45a9249a627fdf1fcf13c0e6376f6a9a9b2056d6e1b5693a4b119a3453665f9),
  (1025, 0xd00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444, 0x82223147a9b804a0c3f9a921b8d8aee250d1a51bb76be72152e6d5e8f27349b3),
  (2048, 0xe776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a, 0x636bfa717d4f9fc3e59da9b2e5cce6a2b78eb70469c0fce49da38b5419892423),
  (2049, 0x5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030, 0x5442eec85e3fd173dcff07c39cd8cff9689f17224471e655618ed728cf03b056),
  (3073, 0x7124b49501012f81cc7f11ca069ec9226cecb8a2c850cfe644e327d22d3e1cd3, 0x66eabf3a0a1a262221ee9eed633621a5065e4e73d098277c7de4162559edb9b4),
  (5121, 0x628bd2cb2004694adaab7bbd778a25df25c47b9d4155a55f8fbd79f2fe154cff, 0xf5e92bc50eb02296aad75a7fb1faf6bf95c0f3eccfaaed506e2448df16b45c0b),
  (7000, 0x20ccc615dd635dd1e37cfaa675617930408058a38cda66d033353eb1ae8d6de7, 0xd5c774d5f1474fbc0fb87aadd79f5e3ba37808f96a1d38c4cf8af9ee11231e74)]
#guard vectors.all fun (n, plain, withKey) => fromBigEndian (hash (input n)) == plain && fromBigEndian (keyedHash (input 32) (input n)) == withKey

end ChronologLedger.Blake3
