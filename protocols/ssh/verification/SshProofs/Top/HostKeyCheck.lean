import SshProofs.Lemmas.HostKey
import SshProofs.Top.RfcCheck

/-! # Witnesses and mutants for the RSA key and signature theorems

For each of `RsaKey::parse`, `RsaKey::write`, `RsaSignature::parse` and
`RsaSignature::write`, a function of the same type that refuses everything,
and an "ssh-rsa" blob (exponent 3, modulus 15; an empty signature) it
refuses although the theorem says it may not. `ProtoSshAcceptance.lean` hands them
to `#rfc_acceptance`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshHostKeyCheck

open SshRfcCheck

/-- The key blob "ssh-rsa", e = 3, n = 15. -/
def keyBlob : List U8 :=
  [0#u8, 0#u8, 0#u8, 7#u8, 115#u8, 115#u8, 104#u8, 45#u8, 114#u8, 115#u8, 97#u8,
    0#u8, 0#u8, 0#u8, 1#u8, 3#u8, 0#u8, 0#u8, 0#u8, 1#u8, 15#u8]

/-- The signature blob "ssh-rsa" with an empty signature. -/
def sigBlob : List U8 :=
  [0#u8, 0#u8, 0#u8, 7#u8, 115#u8, 115#u8, 104#u8, 45#u8, 114#u8, 115#u8, 97#u8,
    0#u8, 0#u8, 0#u8, 0#u8]

theorem parse_witness : ∃ (_ : Slice U8), True := ⟨sl keyBlob, trivial⟩

theorem write_key_witness : ∃ (_ : ssh_host.RsaKey) (_ : Slice U8) (_ : Slice U8) (_ : Usize), True :=
  ⟨⟨⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩⟩, sl [3#u8, 15#u8], sl (List.replicate 21 0#u8), 0#usize,
    trivial⟩

theorem write_sig_witness :
    ∃ (_ : ssh_host.RsaSignature) (_ : Slice U8) (_ : Slice U8) (_ : Usize), True :=
  ⟨⟨⟨0#usize, 0#usize⟩⟩, sl [], sl (List.replicate 15 0#u8), 0#usize, trivial⟩

/-- A key parser that refuses every blob. -/
def keyNever (_ : Slice U8) : Result (core.result.Result (ssh_host.RsaKey × Usize) ssh.Error) :=
  ok (.Err .Room)

/-- A signature parser that refuses every blob. -/
def sigNever (_ : Slice U8) : Result (core.result.Result (ssh_host.RsaSignature × Usize) ssh.Error) :=
  ok (.Err .Room)

/-- A key writer that refuses every key. -/
def keyWriteNever (_ : ssh_host.RsaKey) (_ out : Slice U8) (_ : Usize) :
    Result ((core.result.Result Usize ssh.Error) × (Slice U8)) :=
  ok (.Err .Room, out)

/-- A signature writer that refuses every signature. -/
def sigWriteNever (_ : ssh_host.RsaSignature) (_ out : Slice U8) (_ : Usize) :
    Result ((core.result.Result Usize ssh.Error) × (Slice U8)) :=
  ok (.Err .Room, out)

theorem key_blob_reads :
    Ssh.decodeHostKey ((sl keyBlob).val.map (fun b => UInt8.ofBitVec b.bv)) = .ok (some (.rsa 3 15)) := by
  rw [sl_val]
  rfl

/-- The key 3, 15 is an "ssh-rsa" key with a positive exponent and modulus,
so a parser that refuses it is false to `rsa_key_parse_rfc`. -/
theorem key_parse_refuted
    (Post : Slice U8 → core.result.Result (ssh_host.RsaKey × Usize) ssh.Error → Prop)
    (hP : ∀ s, Post s (.Err .Room) → s.length ≤ 32768 → ∀ e n,
      Ssh.decodeHostKey (s.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok (some (.rsa e n)) →
        ¬ (0 < e ∧ 0 < n))
    (claim : ∀ s, keyNever s ⦃ r => Post s r ⦄) : False := by
  have h := claim (sl keyBlob)
  simp only [keyNever, WP.spec_ok] at h
  exact hP _ h (by simp [keyBlob]) 3 15 key_blob_reads (by decide)

theorem sig_blob_reads :
    Ssh.decodeSignature ((sl sigBlob).val.map (fun b => UInt8.ofBitVec b.bv)) = .ok ⟨Ssh.nm "ssh-rsa", []⟩ := by
  rw [sl_val]
  rfl

/-- The blob holds an "ssh-rsa" signature, so a parser that refuses it is
false to `rsa_signature_parse_rfc`. -/
theorem sig_parse_refuted
    (Post : Slice U8 → core.result.Result (ssh_host.RsaSignature × Usize) ssh.Error → Prop)
    (hP : ∀ s, Post s (.Err .Room) → s.length ≤ 32768 → ∀ sig,
      Ssh.decodeSignature (s.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok sig →
        ¬ Ssh.signatureFormatMatches (Ssh.nm "ssh-rsa") sig)
    (claim : ∀ s, sigNever s ⦃ r => Post s r ⦄) : False := by
  have h := claim (sl sigBlob)
  simp only [sigNever, WP.spec_ok] at h
  exact hP _ h (by simp [sigBlob]) _ sig_blob_reads rfl

/-- The key 3, 15 from `[3, 15]` fits a 21-octet buffer, so a writer that
refuses it is false to `rsa_key_write_rfc`. -/
theorem key_write_refuted
    (P : ssh_host.RsaKey → Slice U8 → Slice U8 → Usize → core.result.Result Usize ssh.Error →
      Slice U8 → Prop)
    (hP : ∀ i o, P ⟨⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩⟩ i o 0#usize (.Err .Room) o →
      ¬ (((0#usize : Usize).val ≤ (1#usize : Usize).val ∧ (1#usize : Usize).val ≤ i.length) ∧
        ((1#usize : Usize).val ≤ (2#usize : Usize).val ∧ (2#usize : Usize).val ≤ i.length) ∧
        Ssh.mpintMinimal ((i.val.slice (0#usize : Usize).val (1#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
        Ssh.mpintMinimal ((i.val.slice (1#usize : Usize).val (2#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
        0 < Ssh.twosVal ((i.val.slice (0#usize : Usize).val (1#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)) ∧
        0 < Ssh.twosVal ((i.val.slice (1#usize : Usize).val (2#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)) ∧
        19 + ((i.val.slice (0#usize : Usize).val (1#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)).length +
          ((i.val.slice (1#usize : Usize).val (2#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
        (0#usize : Usize).val + 19 + ((i.val.slice (0#usize : Usize).val (1#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)).length +
          ((i.val.slice (1#usize : Usize).val (2#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ o.length))
    (claim : ∀ k i o a, keyWriteNever k i o a ⦃ r o' => P k i o a r o' ⦄) : False := by
  have h := claim ⟨⟨0#usize, 1#usize⟩, ⟨1#usize, 2#usize⟩⟩ (sl [3#u8, 15#u8]) (sl (List.replicate 21 0#u8)) 0#usize
  simp only [keyWriteNever, WP.spec_ok, WP.uncurry'_pair] at h
  apply hP _ _ h
  have e0 : (0#usize : Usize).val = 0 := rfl
  have e1 : (1#usize : Usize).val = 1 := rfl
  have e2 : (2#usize : Usize).val = 2 := rfl
  simp only [e0, e1, e2, sl_val, sl_length, List.length_replicate]
  decide

/-- An empty "ssh-rsa" signature fits a 15-octet buffer, so a writer that
refuses it is false to `rsa_signature_write_rfc`. -/
theorem sig_write_refuted
    (P : ssh_host.RsaSignature → Slice U8 → Slice U8 → Usize → core.result.Result Usize ssh.Error →
      Slice U8 → Prop)
    (hP : ∀ i o, P ⟨⟨0#usize, 0#usize⟩⟩ i o 0#usize (.Err .Room) o →
      ¬ (((0#usize : Usize).val ≤ (0#usize : Usize).val ∧ (0#usize : Usize).val ≤ i.length) ∧
        15 + ((i.val.slice (0#usize : Usize).val (0#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
        (0#usize : Usize).val + 15 + ((i.val.slice (0#usize : Usize).val (0#usize : Usize).val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ o.length))
    (claim : ∀ s i o a, sigWriteNever s i o a ⦃ r o' => P s i o a r o' ⦄) : False := by
  have h := claim ⟨⟨0#usize, 0#usize⟩⟩ (sl []) (sl (List.replicate 15 0#u8)) 0#usize
  simp only [sigWriteNever, WP.spec_ok, WP.uncurry'_pair] at h
  apply hP _ _ h
  have e0 : (0#usize : Usize).val = 0 := rfl
  simp only [e0, sl_val, sl_length, List.length_replicate]
  decide

end SshHostKeyCheck
