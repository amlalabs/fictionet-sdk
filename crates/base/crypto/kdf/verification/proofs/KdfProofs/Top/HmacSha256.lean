import KdfProofs.Top.Sha256

/-! # HMAC with the translated SHA-256 implementation

The generic HMAC proof uses a total hash. An arbitrary Lean record can
have `used = 64`, leaving no room for the padding byte. Every state reached
from `start` has fewer than 64 bytes pending. On these states the translated
trait calls agree with `instOf sha256Hash`, including both uses of the
temporary digest buffer and the write into the caller's output.
-/

open Aeneas Aeneas.Std Result

namespace CryptoProofs

open CryptoSpec
open fictionet_kdf.sha256.Sha256.Insts

local notation "State" => fictionet_kdf.sha256.Sha256State

private theorem fits_slice (d : Slice U8) : d.val.length ≤ sliceMax := by
  simpa only [sliceMax, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq] using d.property

private def Live (s : State) : Prop := ∃ m, Sha256Proof.Absorbs m s

private theorem initial : Live sha256Hash.init := by
  obtain ⟨s, _, he, ha⟩ := TableProofs.ok_of_spec sha256_start_spec
  exact ⟨[], by simpa only [he, sha256Hash] using ha⟩

private theorem updated {s : State} (hs : Live s) (d : Slice U8) :
    Live (sha256Hash.update s d.val) := by
  obtain ⟨m, hm⟩ := hs
  exact ⟨m ++ d.val, sha256Hash_update _ _ hm _ (fits_slice d)⟩

private theorem update_eq {s : State} (hs : Live s) (d : Slice U8) :
    Fictionet_kdfIncrementalHashSha256State.update s d = ok (sha256Hash.update s d.val) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨s', run, _⟩ := TableProofs.ok_of_spec (Sha256Proof.update_spec m s hm d)
  have hd : d.val.length ≤ Usize.max := d.property
  have same : Slice.from d.val hd = d := Slice.ext _ _ (Slice.from_val _ _)
  simp only [sha256Hash, hd, ↓reduceDIte, same, run, EntropyProofs.toOption_ok]

private theorem finish_eq {s : State} (hs : Live s) (out : Slice U8) (len : out.val.length = 32) :
    Fictionet_kdfIncrementalHashSha256State.finish s out = (instOf sha256Hash).finish s out := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨r, run, eq⟩ := TableProofs.ok_of_spec (Sha256Proof.finish_spec m s hm out len)
  obtain ⟨z, zero, dig⟩ := TableProofs.ok_of_spec (Sha256Proof.finish_spec m s hm
    (Slice.from (zeros 32) (by simp; scalar_tac)) (by simp [Slice.from_val]))
  simp only [run, instOf, sha256Hash, zero, EntropyProofs.toOption_ok]
  congr 1
  apply Slice.ext
  rw [Slice.from_val, eq, dig, len]
  exact (List.take_of_length_le (le_of_eq (sha256_valid.length_digest m))).symm

private theorem same_block : (instOf sha256Hash).BLOCK = ok 64#usize := by
  simp only [instOf, sha256Hash, usizeOf, small_lt 64 (by have := sliceMax_ge; omega), ↓reduceDIte]

private theorem same_out : (instOf sha256Hash).OUT = ok 32#usize := by
  simp only [instOf, sha256Hash, usizeOf, small_lt 32 (by have := sliceMax_ge; omega), ↓reduceDIte]

private theorem same_hmac (key text out : Slice U8) (len : out.val.length = 32) :
    fictionet_kdf.hmac Fictionet_kdfIncrementalHashSha256State key text out =
      fictionet_kdf.hmac (instOf sha256Hash) key text out := by
  obtain ⟨⟨tmp, back⟩, pad, _, size, _⟩ := TableProofs.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 128#usize 0#u8)
      { «end» := 32#usize } (by scalar_tac))
  have htmp : tmp.val.length = 32 := size
  have start : Fictionet_kdfIncrementalHashSha256State.start = ok sha256Hash.init := rfl
  have refstart : (instOf sha256Hash).start = ok sha256Hash.init := rfl
  have refupdate : (instOf sha256Hash).update = fun s d => ok (sha256Hash.update s d.val) := rfl
  simp only [fictionet_kdf.hmac, fictionet_kdf.hmac_key, fictionet_kdf.hmac_start,
    fictionet_kdf.hmac_finish, same_block, same_out, Fictionet_kdfIncrementalHashSha256State.BLOCK,
    Fictionet_kdfIncrementalHashSha256State.OUT, start, refstart, refupdate,
    bind_ok, Std.bind_assoc, pad, uncurry_apply_pair, update_eq initial,
    fun d e => update_eq (updated initial d) e, finish_eq (updated initial key) tmp htmp,
    fun d e => finish_eq (updated (updated initial d) e) tmp htmp,
    fun d e => finish_eq (updated (updated initial d) e) out len]

/-- For every key and message the Rust HMAC with Rust SHA-256 returns the
RFC 2104 digest in the caller's 32-byte buffer. -/
theorem hmac_sha256 (key text out : Slice U8) (len : out.val.length = 32) :
    fictionet_kdf.hmac Fictionet_kdfIncrementalHashSha256State key text out ⦃ r =>
      r.val = CryptoSpec.hmac CryptoSpec.sha256 key.val text.val ⦄ := by
  rw [same_hmac key text out len]
  exact hmac_spec (hashHyp_of sha256Hash sha256 sha256_valid (by decide) sha256_computes)
    key text out (fits_slice key) (fits_slice text) len

end CryptoProofs
