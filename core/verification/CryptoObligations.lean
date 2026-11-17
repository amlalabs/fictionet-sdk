import CryptoTls13
import Entropy

/-! # The constructions' obligations, for the translation

`translated` is the spec's `Constructions` with each function the
translation of its Rust function (`crypto.hmac`, `crypto.hkdf_extract`,
`crypto.hkdf_expand`, `crypto.expand_label`, `crypto.xor_nonce`,
`crypto.ssh_key`). The glue is conversion only: an octet string becomes a
slice, a Lean incremental hash becomes a trait instance (`instOf`), the
output buffer is a fresh one of the requested length, and `Ok`/`Err` become
`some`/`none`. `translated_obligations` proves every field of
`Constructions.Obligations` for it: for every hash state that computes a
valid hash with a block of at most `blockMax` octets, and every input that
fits in a slice, each function is its RFC definition. It assumes nothing
else.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec

variable {σ : Type}

/-- An octet string as a slice. A string too long for a slice, which no
obligation reaches, becomes the empty slice. -/
def toSlice (b : Wire.Bytes) : Slice U8 :=
  if h : b.length ≤ Usize.max then Slice.from b h else Slice.from [] (by simp)

/-- A length as a `usize`, when it fits. -/
def usizeOf (n : Nat) : Result Usize :=
  if h : n < 2 ^ UScalarTy.Usize.numBits then ok (UScalar.ofNatCore n h) else fail .panic

/-- The trait instance of a Lean incremental hash: `finish` writes the first
`out.len()` octets of the digest into `out`. -/
def instOf (I : CryptoSpec.IncrementalHash σ) : crypto.IncrementalHash Unit σ where
  OUT := usizeOf I.outLen
  BLOCK := usizeOf I.blockLen
  start := ok I.init
  update s d := ok (I.update s d.val)
  finish s out := ok (Slice.from ((I.finish s).take out.val.length) (by
    have := out.property; simp only [List.length_take]; omega))

/-- The output of a call that returns its buffer. -/
def output (r : Result (Slice U8)) : Wire.Bytes :=
  match EntropyProofs.toOption r with
  | some s => s.val
  | none => []

/-- The output of a call that returns `Result<(), Refused>` and its buffer. -/
def answer (r : Result (core.result.Result Unit crypto.Refused × Slice U8)) : Option Wire.Bytes :=
  match EntropyProofs.toOption r with
  | some (.Ok (), s) => some s.val
  | _ => none

/-- The Rust name of each SSH key use. -/
def useBack : SshKeyUse → crypto.SshKeyUse
  | .ivClientToServer => .IvClientToServer
  | .ivServerToClient => .IvServerToClient
  | .encClientToServer => .EncClientToServer
  | .encServerToClient => .EncServerToClient
  | .macClientToServer => .MacClientToServer
  | .macServerToClient => .MacServerToClient

theorem useOf_useBack (u : SshKeyUse) : useOf (useBack u) = u := by cases u <;> rfl

/-- The constructions of `core/src/crypto.rs`, through the translation. -/
def translated : Constructions where
  hmac I key text :=
    output (crypto.hmac (instOf I) (toSlice key) (toSlice text) (toSlice (zeros I.outLen)))
  hkdfExtract I salt ikm :=
    output (crypto.hkdf_extract (instOf I) (salt.map toSlice) (toSlice ikm)
      (toSlice (zeros I.outLen)))
  hkdfExpand I prk info l :=
    answer (crypto.hkdf_expand (instOf I) (toSlice prk) (toSlice info) (toSlice (zeros l)))
  expandLabel I secret label context l :=
    answer (crypto.expand_label (instOf I) (toSlice secret) (toSlice label) (toSlice context)
      (toSlice (zeros l)))
  xorNonce iv n :=
    output (crypto.xor_nonce (toSlice iv) (EntropyProofs.u64Of n) (toSlice (zeros iv.length)))
  sshKey I k h use sessionId need :=
    output (crypto.ssh_key (instOf I) (toSlice k) (toSlice h) (useBack use) (toSlice sessionId)
      (toSlice (zeros need)))

/-! ## The glue is conversion -/

theorem sliceMax_le : sliceMax ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq, sliceMax]

theorem toSlice_val {b : Wire.Bytes} (h : b.length ≤ sliceMax) : (toSlice b).val = b := by
  simp [toSlice, le_trans h sliceMax_le, Slice.from_val]

theorem small_lt (n : Nat) (h : n ≤ sliceMax) : n < 2 ^ UScalarTy.Usize.numBits := by
  have : sliceMax < 2 ^ UScalarTy.Usize.numBits := by
    simp only [sliceMax]
    rcases System.Platform.numBits_eq with hb | hb <;> simp [hb]
  omega

theorem instOf_refines (I : CryptoSpec.IncrementalHash σ) (hb : I.blockLen ≤ sliceMax)
    (ho : I.outLen ≤ sliceMax) : Refines (instOf I) I where
  out := ⟨UScalar.ofNatCore I.outLen (small_lt _ ho),
    by simp only [instOf, usizeOf, small_lt _ ho, ↓reduceDIte], UScalar.ofNatCore_val_eq _⟩
  block := ⟨UScalar.ofNatCore I.blockLen (small_lt _ hb),
    by simp only [instOf, usizeOf, small_lt _ hb, ↓reduceDIte], UScalar.ofNatCore_val_eq _⟩
  start := rfl
  update _ _ := rfl
  finish s out hout := ⟨_, rfl, by simp [Slice.from_val, hout]⟩

/-- The hash assumptions of an obligation give the translation's. -/
theorem hashHyp_of (I : CryptoSpec.IncrementalHash σ) (H : HashFn) (hv : H.Valid)
    (hb : H.blockLen ≤ blockMax) (hc : I.Computes H) : HashHyp (instOf I) I H where
  refines := instOf_refines I (by rw [hc.2.1]; simp [blockMax, sliceMax] at hb ⊢; omega)
    (by rw [hc.1]; have := hv.outLen_le_blockLen; simp [blockMax, sliceMax] at hb ⊢; omega)
  valid := hv
  block_le := hb
  computes := hc

theorem output_of {r : Result (Slice U8)} {v : Wire.Bytes} (h : r ⦃ s => s.val = v ⦄) :
    output r = v := by
  obtain ⟨s, hs, hv⟩ := TableProofs.ok_of_spec h
  rw [hs, output, EntropyProofs.toOption_ok]
  exact hv

theorem answer_of {r : Result (core.result.Result Unit crypto.Refused × Slice U8)} {p : Prop}
    [Decidable p] {v : Wire.Bytes} (h : r ⦃ q => Answers p v q ⦄) :
    answer r = if p then some v else none := by
  obtain ⟨⟨a, s⟩, hs, h1, h2⟩ := TableProofs.ok_of_spec h
  rw [hs, answer, EntropyProofs.toOption_ok]
  by_cases hp : p
  · obtain ⟨ha, hv⟩ := h1 hp
    simp only at ha hv
    simp [ha, hv, hp]
  · have ha := h2 hp
    simp only at ha
    simp [ha, hp]

theorem length_zeros_le {n : Nat} (h : n ≤ sliceMax) : (zeros n).length ≤ sliceMax := by
  simpa using h

/-- The constructions of `core/src/crypto.rs` meet every obligation of
`Constructions.Obligations`, through their Aeneas translation. -/
theorem translated_obligations : translated.Obligations where
  hmac_eq I H hv hb hc key text hk ht := by
    have h := hashHyp_of I H hv hb hc
    have hl : H.outLen ≤ sliceMax := by
      have := hv.outLen_le_blockLen; simp [blockMax, sliceMax] at hb ⊢; omega
    show output _ = _
    apply output_of
    have := hmac_spec h (toSlice key) (toSlice text) (toSlice (zeros I.outLen))
      (by rw [toSlice_val hk]; exact hk) (by rw [toSlice_val ht]; exact ht)
      (by rw [hc.1, toSlice_val (length_zeros_le hl)]; simp)
    rwa [toSlice_val hk, toSlice_val ht] at this
  hkdfExtract_eq I H hv hb hc salt ikm hs hi := by
    have h := hashHyp_of I H hv hb hc
    have hl : H.outLen ≤ sliceMax := by
      have := hv.outLen_le_blockLen; simp [blockMax, sliceMax] at hb ⊢; omega
    show output _ = _
    apply output_of
    have hsalt : (salt.map toSlice).map (·.val) = salt := by
      cases salt with
      | none => rfl
      | some s => simp [toSlice_val (hs s rfl)]
    have := hkdf_extract_spec h (salt.map toSlice) (toSlice ikm) (toSlice (zeros I.outLen))
      (by
        intro s hsm
        cases salt with
        | none => simp at hsm
        | some s' =>
          simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hsm
          rw [← hsm, toSlice_val (hs s' rfl)]; exact hs s' rfl)
      (by rw [toSlice_val hi]; exact hi)
      (by rw [hc.1, toSlice_val (length_zeros_le hl)]; simp)
    rwa [hsalt, toSlice_val hi] at this
  hkdfExpand_eq I H hv hb hc prk info l hp hi hl _ := by
    have h := hashHyp_of I H hv hb hc
    show answer _ = _
    have := hkdf_expand_spec h (toSlice prk) (toSlice info) (toSlice (zeros l))
      (by rw [toSlice_val hp]; exact hp) (by rw [toSlice_val hi]; exact hi)
    rw [toSlice_val hp, toSlice_val hi, toSlice_val (length_zeros_le hl), length_zeros] at this
    exact answer_of this
  expandLabel_eq I H hv hb hc secret label context l hs hla hco hl _ := by
    have h := hashHyp_of I H hv hb hc
    show answer _ = _
    have := expand_label_spec h (toSlice secret) (toSlice label) (toSlice context)
      (toSlice (zeros l)) (by rw [toSlice_val hs]; exact hs)
    rw [toSlice_val hs, toSlice_val hla, toSlice_val hco, toSlice_val (length_zeros_le hl),
      length_zeros] at this
    exact answer_of this
  xorNonce_eq iv n _ hi hn := by
    show output _ = _
    apply output_of
    have := xor_nonce_spec (toSlice iv) (EntropyProofs.u64Of n) (toSlice (zeros iv.length))
      (by rw [toSlice_val hi, toSlice_val (length_zeros_le hi)]; simp)
    have hu : (EntropyProofs.u64Of n).val = n := EntropyProofs.u64Of_val n hn
    rwa [toSlice_val hi, hu] at this
  sshKey_eq I H hv hb hc k hh use sid need hk hhl hs hn := by
    have h := hashHyp_of I H hv hb hc
    show output _ = _
    apply output_of
    have := ssh_key_spec h (toSlice k) (toSlice hh) (useBack use) (toSlice sid)
      (toSlice (zeros need)) (by rw [toSlice_val hk]; exact hk) (by rw [toSlice_val hhl]; exact hhl)
      (by rw [toSlice_val hs]; exact hs) (by rw [toSlice_val (length_zeros_le hn)]; simpa using hn)
    rwa [toSlice_val hk, toSlice_val hhl, toSlice_val hs, toSlice_val (length_zeros_le hn),
      length_zeros, useOf_useBack] at this

#print axioms translated_obligations

end CryptoProofs
