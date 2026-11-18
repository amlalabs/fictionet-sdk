import SshPacketFraming
import SshSatisfiable.Cipher

/-!
The CBC receive cursor is the last ciphertext block, not the last plaintext
block and not a retained transcript. These laws use arbitrary block functions;
none of the satisfiability module's example cryptography is assumed. A
receiver must commit the cursor after authentication; a header peek is pure.
-/

namespace SshSpec.ByteStream.PacketCipher

open Ssh

/-- The chaining value after some ciphertext blocks. The empty case is
needed for the beginning of an epoch and for a side-effect-free header peek. -/
def lastCipher : Bytes → List Bytes → Bytes
  | iv, [] => iv
  | _, block :: rest => lastCipher block rest

theorem lastCipher_append (iv : Bytes) (xs ys : List Bytes) :
    lastCipher iv (xs ++ ys) = lastCipher (lastCipher iv xs) ys := by
  induction xs generalizing iv with
  | nil => rfl
  | cons block rest ih => exact ih block

theorem decrypt_append (D : Bytes → Bytes) (iv : Bytes) (xs ys : List Bytes) :
    cbcDecBlocks D iv (xs ++ ys) =
      cbcDecBlocks D iv xs ++ cbcDecBlocks D (lastCipher iv xs) ys := by
  induction xs generalizing iv with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.cons_append, cbcDecBlocks, lastCipher, ih, List.append_assoc]

theorem cursor_size {blockSize : Nat} {iv : Bytes} {blocks : List Bytes}
    (initial : iv.length = blockSize) (aligned : ∀ b ∈ blocks, b.length = blockSize) :
    (lastCipher iv blocks).length = blockSize := by
  induction blocks generalizing iv with
  | nil => exact initial
  | cons block rest ih =>
    exact ih (aligned block (by simp)) (fun b hb => aligned b (by simp [hb]))

/-- Decrypting the current packet after previous ciphertext is exactly
the suffix obtained from decrypting their concatenation in the epoch. -/
theorem packet_checkpoint (D : Bytes → Bytes) {n : Nat} (positive : 0 < n)
    (iv before packet : Bytes) (aligned : n ∣ before.length) :
    cbcDecBlocks D iv (blocksOf n (before ++ packet)) =
      cbcDecBlocks D iv (blocksOf n before) ++
        cbcDecBlocks D (lastCipher iv (blocksOf n before)) (blocksOf n packet) := by
  obtain ⟨count, length⟩ := aligned
  rw [Satisfiable.blocksOf_append positive count before packet length, decrypt_append]

theorem checkpoint_size {n : Nat} (positive : 0 < n) {iv before : Bytes}
    (initial : iv.length = n) (aligned : n ∣ before.length) :
    (lastCipher iv (blocksOf n before)).length = n := by
  obtain ⟨count, length⟩ := aligned
  exact cursor_size initial (Satisfiable.blocksOf_length_mem positive count before length)

theorem decrypt_size (D : Bytes → Bytes) {n : Nat}
    (blockSize : ∀ b, b.length = n → (D b).length = n)
    (iv : Bytes) (blocks : List Bytes) (initial : iv.length = n)
    (aligned : ∀ b ∈ blocks, b.length = n) :
    (cbcDecBlocks D iv blocks).length = blocks.length * n := by
  induction blocks generalizing iv with
  | nil => simp [cbcDecBlocks]
  | cons block rest ih =>
    have full := aligned block (by simp)
    simp only [cbcDecBlocks, List.length_append, Satisfiable.length_xorBytes,
      blockSize block full, initial, Nat.min_self, List.length_cons]
    rw [ih block full (fun b hb => aligned b (by simp [hb]))]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

theorem one_block {n : Nat} (positive : 0 < n) {first : Bytes} (size : first.length = n) :
    blocksOf n first = [first] := by
  have nonempty : first ≠ [] := by intro empty; simp [empty] at size; omega
  rw [Satisfiable.blocksOf_cons_eq positive nonempty]
  simp [← size, Satisfiable.blocksOf_nil]

/-- A peek at the first ciphertext block produces precisely the first
plaintext block of a full packet. It does not advance the chaining value. -/
theorem peek_exact (D : Bytes → Bytes) {n : Nat} (positive : 0 < n)
    (blockSize : ∀ b, b.length = n → (D b).length = n)
    (iv first rest : Bytes) (initial : iv.length = n) (size : first.length = n) :
    (cbcDecBlocks D iv (blocksOf n (first ++ rest))).take n =
      cbcDecBlocks D iv (blocksOf n first) := by
  rw [Satisfiable.blocksOf_append positive 1 first rest (by simpa using size), decrypt_append]
  have output : (cbcDecBlocks D iv (blocksOf n first)).length = n := by
    rw [one_block positive size]
    simpa using decrypt_size D blockSize iv [first] initial (by simpa using size)
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- A packet-boundary snapshot for the common framer. The block functions
and key are fixed for the epoch; only this one-block IV changes per packet. -/
def snapshot (E D : Bytes → Bytes) (n : Nat) (iv : Bytes) : Cipher :=
  ⟨fun bytes => cbcEncBlocks E iv (blocksOf n bytes),
   fun bytes => cbcDecBlocks D iv (blocksOf n bytes)⟩

theorem snapshot_checkpoint (E D : Bytes → Bytes) {n : Nat} (positive : 0 < n)
    (iv before packet : Bytes) (aligned : n ∣ before.length) :
    (snapshot E D n iv).decrypt (before ++ packet) =
      (snapshot E D n iv).decrypt before ++
        (snapshot E D n (lastCipher iv (blocksOf n before))).decrypt packet :=
  packet_checkpoint D positive iv before packet aligned

theorem cbc_checkpoint (P : Prims) (algorithm : BlockAlg) (keyBytes : Nat)
    (key iv before packet : Bytes) (aligned : algorithm.blockLen ∣ before.length) :
    ((CipherAlg.cbc algorithm keyBytes).cipher P key iv).decrypt (before ++ packet) =
      ((CipherAlg.cbc algorithm keyBytes).cipher P key iv).decrypt before ++
        ((CipherAlg.cbc algorithm keyBytes).cipher P key
          (lastCipher iv (blocksOf algorithm.blockLen before))).decrypt packet := by
  apply packet_checkpoint
  · cases algorithm <;> decide
  · exact aligned

theorem des3_checkpoint (P : Prims) (key iv before packet : Bytes)
    (aligned : 8 ∣ before.length) :
    (CipherAlg.des3Cbc.cipher P key iv).decrypt (before ++ packet) =
      (CipherAlg.des3Cbc.cipher P key iv).decrypt before ++
        (CipherAlg.des3Cbc.cipher P key (lastCipher iv (blocksOf 8 before))).decrypt packet :=
  packet_checkpoint (des3Dec P key) (by decide) iv before packet aligned

/-- The collector's full wire includes the MAC. Only the preceding bytes
are encrypted and enter the CBC chaining state. -/
theorem ready_partition {c : PacketFraming.Config} {cipher : Cipher} {wire : Bytes}
    (valid : PacketFraming.Valid c cipher (.ready wire)) :
    ∃ n rest,
      pU32 (cipher.decrypt (wire.take c.header.toNat)) = .ok (n, rest) ∧
      wire.length = n.toNat + 4 + c.mac.toNat ∧
      (wire.take (wire.length - c.mac.toNat)).length = n.toNat + 4 ∧
      (wire.drop (wire.length - c.mac.toNat)).length = c.mac.toNat ∧
      (n.toNat + 4) % c.header.toNat = 0 := by
  obtain ⟨total, size, _, accepted⟩ := valid
  obtain ⟨n, rest, parsed, _, aligned, totalSize, _⟩ := PacketFraming.packetSize_exact accepted
  refine ⟨n, rest, parsed, size.trans totalSize, ?_, ?_, aligned⟩
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- A CBC cursor stays one block across any number of packet boundaries.
The proof counts only encrypted octets, excluding the interleaved MACs. -/
theorem ready_cursor_size {c : PacketFraming.Config} {cipher : Cipher} {wire iv : Bytes}
    (positive : 0 < c.block.toNat) (block : c.header.toNat = c.block.toNat)
    (initial : iv.length = c.block.toNat)
    (valid : PacketFraming.Valid c cipher (.ready wire)) :
    (lastCipher iv (blocksOf c.block.toNat (wire.take (wire.length - c.mac.toNat)))).length =
      c.block.toNat := by
  obtain ⟨n, rest, _, _, length, _, aligned⟩ := ready_partition valid
  apply checkpoint_size positive initial
  rw [length]
  exact Nat.dvd_of_mod_eq_zero (block ▸ aligned)

#print axioms packet_checkpoint
#print axioms checkpoint_size
#print axioms peek_exact
#print axioms snapshot_checkpoint
#print axioms cbc_checkpoint
#print axioms des3_checkpoint
#print axioms ready_partition
#print axioms ready_cursor_size

end SshSpec.ByteStream.PacketCipher
