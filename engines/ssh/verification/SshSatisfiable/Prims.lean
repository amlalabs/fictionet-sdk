import SshEngineSpec

/-! Primitives for the satisfiability example.

`Ssh.Prims` is a parameter of every obligation: the real SHA-1, DES, AES,
RC4, zlib and signature schemes. The example fixes stand-ins with the
properties those obligations use of the real ones, and nothing more:
* the block functions are permutations of a block (decryption inverts
  encryption) and keep its length;
* the ARCFOUR key stream of `n` bytes has `n` bytes, and a shorter stream is
  a prefix of a longer one;
* the hashes have fixed output lengths (20 bytes for SHA-1, 32 for SHA-256,
  16 for MD5);
* zlib decompression is a function of the compressed bytes;
* a signature verifies only against the data it was made for.
None of them is constant, so no rule that depends on them is vacuous. They
are not cryptographically strong; the obligations do not ask that. -/

namespace SshSpec.Satisfiable

open Ssh

/-- A stand-in hash with `n` output bytes. -/
def toyHash (n : Nat) (b : Bytes) : Bytes :=
  let h := b.foldl (fun a x => (a * 257 + x.toNat + 1) % 1000000007) 17
  (List.range n).map (fun j => UInt8.ofNat (h * (j + 3) / 7))

/-- A block permutation: XOR with the key, padded with zeros. -/
def toyBlock (key block : Bytes) : Bytes :=
  xorBytes block (key ++ List.replicate block.length 0)

/-- A key stream: byte `j` depends on the key byte `j mod 16`. -/
def toyStream (key : Bytes) (n : Nat) : Bytes :=
  (List.range n).map (fun j => key.getD (j % 16) 0 ^^^ 0x5A)

/-- The primitives of the example. -/
def toyPrims : Prims where
  randomCookie := fun c e => toyHash 16 [UInt8.ofNat c, UInt8.ofNat e]
  randomBelow := fun c e d b => if b = 0 then 0 else (c + e + d) % b
  blockEnc := fun _ => toyBlock
  blockDec := fun _ => toyBlock
  arcfourStream := toyStream
  sha1 := toyHash 20
  sha256 := toyHash 32
  md5 := toyHash 16
  zlibOk := fun _ _ i o => o = 0 :: i
  dssVerify := fun _ _ _ y r _ data => r == beVal (toyHash 20 (encMpint y ++ data))
  rsaVerify := fun _ n s data => s == beVal (toyHash 20 (encMpint n ++ data))
  rsaSha256Verify := fun _ n s data => s == beVal (toyHash 32 (encMpint n ++ data))
  rsaSha512Verify := fun _ n s data => s == beVal (toyHash 64 (encMpint n ++ data))
  ed25519Verify := fun key sig data => sig == toyHash 64 (key ++ data)
  pgpVerify := fun _ key sig data => sig == toyHash 20 (key ++ data)
  otherSigVerify := fun _ key sig data => sig == toyHash 20 (key ++ data)

@[simp] theorem length_toyHash (n : Nat) (b : Bytes) : (toyHash n b).length = n := by
  simp [toyHash]

@[simp] theorem length_xorBytes (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

theorem xorBytes_cons (x y : UInt8) (a b : Bytes) :
    xorBytes (x :: a) (y :: b) = (x ^^^ y) :: xorBytes a b := rfl

@[simp] theorem xorBytes_nil_left (b : Bytes) : xorBytes [] b = [] := rfl

@[simp] theorem xorBytes_nil_right (a : Bytes) : xorBytes a [] = [] := by
  cases a <;> rfl

theorem xorBytes_xorBytes : ∀ (a k : Bytes), a.length ≤ k.length →
    xorBytes (xorBytes a k) k = a
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: a, y :: k, h => by
    rw [xorBytes_cons, xorBytes_cons, xorBytes_xorBytes a k (by simp at h; omega)]
    simp [UInt8.xor_assoc]

/-- XOR with the same stream cancels on the left: equal outputs mean equal
inputs, for inputs no longer than the stream. -/
theorem xorBytes_inj {a b k : Bytes} (ha : a.length ≤ k.length) (hb : b.length ≤ k.length)
    (h : xorBytes a k = xorBytes b k) : a = b := by
  rw [← xorBytes_xorBytes a k ha, ← xorBytes_xorBytes b k hb, h]

theorem xorBytes_append : ∀ (a b k : Bytes), a.length ≤ k.length →
    xorBytes (a ++ b) k = xorBytes a k ++ xorBytes b (k.drop a.length)
  | [], _, _, _ => rfl
  | _ :: _, _, [], h => by simp at h
  | x :: a, b, y :: k, h => by
    simp only [List.cons_append, xorBytes_cons, List.length_cons, List.drop_succ_cons]
    rw [xorBytes_append a b k (by simp at h; omega)]

theorem xorBytes_take : ∀ (a k : Bytes) (n : Nat),
    (xorBytes a k).take n = xorBytes (a.take n) (k.take n)
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | x :: a, y :: k, 0 => by simp
  | x :: a, y :: k, n + 1 => by
    simp only [xorBytes_cons, List.take_succ_cons]
    rw [xorBytes_take a k n]

@[simp] theorem length_toyBlock (key block : Bytes) : (toyBlock key block).length = block.length := by
  simp [toyBlock]

theorem toyBlock_toyBlock (key block : Bytes) : toyBlock key (toyBlock key block) = block := by
  show xorBytes (toyBlock key block) (key ++ List.replicate (toyBlock key block).length 0) = block
  rw [length_toyBlock]
  exact xorBytes_xorBytes _ _ (by simp)

@[simp] theorem length_toyStream (key : Bytes) (n : Nat) : (toyStream key n).length = n := by
  simp [toyStream]

theorem toyStream_take (key : Bytes) {m n : Nat} (h : m ≤ n) :
    (toyStream key n).take m = toyStream key m := by
  simp only [toyStream, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem toyStream_drop_take (key : Bytes) (m n k : Nat) (h : m + k ≤ n) :
    ((toyStream key n).drop m).take k = ((toyStream key (m + k)).drop m) := by
  rw [List.take_drop, Nat.add_comm, toyStream_take key (by omega)]

/-! ## Big-endian numbers -/

theorem beVal_beNat (k n : Nat) : beVal (beNat k n) = n % 256 ^ k := by
  simp only [beVal, beNat, List.map_map]
  have : ((fun b : UInt8 => (⟨b.toBitVec⟩ : Wire.Byte)) ∘ fun b : Wire.Byte => UInt8.ofBitVec b.bv)
      = id := by
    funext b; rfl
  rw [this, List.map_id, Wire.beNat_beBytes]

@[simp] theorem length_beNat (k n : Nat) : (beNat k n).length = k := by
  simp [beNat]

theorem beNat_inj {k a b : Nat} (ha : a < 256 ^ k) (hb : b < 256 ^ k)
    (h : beNat k a = beNat k b) : a = b := by
  have := congrArg beVal h
  rwa [beVal_beNat, beVal_beNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-! ## Derived keys have the requested length -/

theorem extendKey_length_ge (hash : Bytes → Bytes) (hlen : ∀ b, 0 < (hash b).length) (K : Int)
    (H : Bytes) (need : Nat) :
    ∀ fuel acc, need ≤ acc.length + fuel → need ≤ (Ssh.extendKey hash K H need fuel acc).length
  | 0, acc, hn => by simpa [Ssh.extendKey] using hn
  | fuel + 1, acc, hn => by
    simp only [Ssh.extendKey]
    split
    · assumption
    · apply extendKey_length_ge hash hlen K H need fuel
      have := hlen (encMpint K ++ H ++ acc)
      simp only [List.length_append]
      omega

theorem length_deriveKey (hash : Bytes → Bytes) (hlen : ∀ b, 0 < (hash b).length) (K : Int)
    (H : Bytes) (X : UInt8) (sid : Bytes) (need : Nat) :
    (Ssh.deriveKey hash K H X sid need).length = need := by
  unfold Ssh.deriveKey
  have := extendKey_length_ge hash hlen K H need need (hash (encMpint K ++ H ++ [X] ++ sid))
    (by omega)
  simp only [List.length_take]
  omega

theorem toyPrims_sha1_pos (b : Bytes) : 0 < (toyPrims.sha1 b).length := by
  simp [toyPrims]

/-- A key epoch of RFC 4253 sections 7.2, 7.3 with the example primitives
has an IV of the cipher's IV length. -/
theorem epochFromKex_iv {sid : Bytes} {dir : Dir} {k : KexOutput} {s : EpochState}
    (h : epochFromKex toyPrims sid dir k = some s) : s.iv.length = s.cipher.ivLen := by
  unfold epochFromKex at h
  cases hh : kexHashOf toyPrims k.neg.kex with
  | none => simp [hh] at h
  | some hash =>
    have hpos : ∀ b, 0 < (hash b).length := by
      intro b
      unfold kexHashOf at hh
      split at hh
      · rename_i G _
        simp only [Option.some.injEq] at hh
        subst hh
        cases G.hash <;> simp [HashAlg.run, toyPrims]
      · simp at hh
    rcases hd : dirAlgNames k.neg dir with ⟨cn, mn, zn⟩
    rcases hl : dirLetters dir with ⟨li, lk, lm⟩
    simp only [hh, hd, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    cases hc : cipherAlgOf cn <;> cases hm : macAlgOf mn <;> cases hz : compAlgOf zn <;>
      simp [hc, hm, hz] at h
    subst h
    exact length_deriveKey _ hpos _ _ _ _ _

theorem epochAt_iv {dir : Dir} {kexes : List KexOutput} {e : Nat} {s : EpochState}
    (h : epochAt toyPrims dir kexes e = some s) : s.iv.length = s.cipher.ivLen := by
  cases e with
  | zero => simp [epochAt] at h; subst h; rfl
  | succ n =>
    simp only [epochAt] at h
    split at h
    · exact epochFromKex_iv h
    · simp at h

end SshSpec.Satisfiable
