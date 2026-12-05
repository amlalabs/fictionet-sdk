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

theorem key_blob_reads :
    Ssh.decodeHostKey ((sl keyBlob).val.map (fun b => UInt8.ofBitVec b.bv)) = .ok (some (.rsa 3 15)) := by
  rw [sl_val]
  rfl

theorem sig_blob_reads :
    Ssh.decodeSignature ((sl sigBlob).val.map (fun b => UInt8.ofBitVec b.bv)) = .ok ⟨Ssh.nm "ssh-rsa", []⟩ := by
  rw [sl_val]
  rfl

private theorem of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ y, m = ok y ∧ p y := by
  cases m with
  | ret y => exact ⟨y, rfl, (WP.spec_ok y).mp h⟩
  | vis _ _ => exact absurd h (by simp)
  | div => exact absurd h (by simp)

/-- Parsing `keyBlob` produces an `ssh_host.RsaKey` whose spans fit a 21-octet buffer. -/
theorem sample_key_exists :
    ∃ k : ssh_host.RsaKey,
      SshHostKey.KeyWriteReq k (sl keyBlob) (sl (List.replicate 21 0#u8)) 0#usize := by
  obtain ⟨res, -, hspec⟩ := of_spec (SshHostKey.key_parse_spec (sl keyBlob))
  rcases res with ⟨k, n⟩ | e
  · have hb := congrArg List.length hspec.bytes_eq
    have h7 : (Ssh.nm "ssh-rsa").length = 7 := by decide
    have hlen : (sl keyBlob).val.length = 21 := by rw [sl_val]; rfl
    simp only [SshPacket.octs_length, hlen, List.length_append, Ssh.WireProps.encStr_length, h7] at hb
    refine ⟨k, {
      e_in := hspec.e_in
      n_in := hspec.n_in
      e_minimal := hspec.e_minimal
      n_minimal := hspec.n_minimal
      e_pos := hspec.e_pos
      n_pos := hspec.n_pos
      total_le := hspec.total_le
      has_room := by
        have h0 : (0#usize : Usize).val = 0 := rfl
        rw [h0, sl_length, List.length_replicate]
        omega
    }⟩
  · exfalso
    obtain ⟨hS, -, -⟩ := SshHostKeyFacts.inv_rsa _ 3 15 key_blob_reads
    obtain ⟨hme, hve⟩ := Ssh.WireProps.mpintBytes_rep 3
    obtain ⟨hmn, hvn⟩ := Ssh.WireProps.mpintBytes_rep 15
    apply hspec (by simp [keyBlob])
    exact ⟨Ssh.mpintBytes 3, Ssh.mpintBytes 15, {
      bytes_eq := hS
      e_minimal := hme
      n_minimal := hmn
      e_pos := by rw [hve]; decide
      n_pos := by rw [hvn]; decide
    }⟩

/-- Parsing `sigBlob` produces an `ssh_host.RsaSignature` that fits a 15-octet buffer. -/
theorem sample_sig_exists :
    ∃ s : ssh_host.RsaSignature,
      SshMessageWriters.SpanIn (sl sigBlob) s.signature ∧
      15 + (SshReaders.spb (sl sigBlob).val s.signature).length ≤ 32768 ∧
      (0#usize : Usize).val + 15 + (SshReaders.spb (sl sigBlob).val s.signature).length ≤
        (sl (List.replicate 15 0#u8)).length := by
  obtain ⟨res, -, hspec⟩ := of_spec (SshHostKey.sig_parse_spec (sl sigBlob))
  rcases res with ⟨s, n⟩ | e
  · have hb := congrArg List.length hspec.bytes_eq
    have h7 : (Ssh.nm "ssh-rsa").length = 7 := by decide
    have hlen : (sl sigBlob).val.length = 15 := by rw [sl_val]; rfl
    simp only [SshPacket.octs_length, hlen, List.length_append, Ssh.WireProps.encStr_length, h7] at hb
    refine ⟨s, hspec.sig_in, hspec.total_le, ?_⟩
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, sl_length, List.length_replicate]
    omega
  · exfalso
    obtain ⟨hS, -, -⟩ := SshHostKeyFacts.inv_sig _ _ sig_blob_reads
    apply hspec (by simp [sigBlob])
    exact ⟨[], hS⟩

theorem parse_witness : ∃ (_ : Slice U8), True := ⟨sl keyBlob, trivial⟩

theorem write_key_witness : ∃ (_ : ssh_host.RsaKey) (_ : Slice U8) (_ : Slice U8) (_ : Usize), True := by
  obtain ⟨k, -⟩ := sample_key_exists
  refine ⟨k, sl keyBlob, ?_⟩
  exact ⟨sl (List.replicate 21 0#u8), 0#usize, trivial⟩

theorem write_sig_witness :
    ∃ (_ : ssh_host.RsaSignature) (_ : Slice U8) (_ : Slice U8) (_ : Usize), True := by
  obtain ⟨s, -⟩ := sample_sig_exists
  refine ⟨s, sl sigBlob, ?_⟩
  exact ⟨sl (List.replicate 15 0#u8), 0#usize, trivial⟩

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

/-- The parsed key 3, 15 fits a 21-octet buffer, so a writer that refuses
it is false to `rsa_key_write_rfc`. -/
theorem key_write_refuted
    (P : ssh_host.RsaKey → Slice U8 → Slice U8 → Usize → core.result.Result Usize ssh.Error →
      Slice U8 → Prop)
    (hP : ∀ k i o, P k i o 0#usize (.Err .Room) o →
      ¬ ((k.e.start.val ≤ k.e.end.val ∧ k.e.end.val ≤ i.length) ∧
        (k.n.start.val ≤ k.n.end.val ∧ k.n.end.val ≤ i.length) ∧
        Ssh.mpintMinimal ((i.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
        Ssh.mpintMinimal ((i.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
        0 < Ssh.twosVal ((i.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
        0 < Ssh.twosVal ((i.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
        19 + ((i.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)).length +
          ((i.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
        (0#usize : Usize).val + 19 + ((i.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)).length +
          ((i.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ o.length))
    (claim : ∀ k i o a, keyWriteNever k i o a ⦃ r o' => P k i o a r o' ⦄) : False := by
  obtain ⟨k, hk⟩ := sample_key_exists
  have h := claim k (sl keyBlob) (sl (List.replicate 21 0#u8)) 0#usize
  simp only [keyWriteNever, WP.spec_ok, WP.uncurry'_pair] at h
  apply hP k _ _ h
  refine ⟨hk.e_in, hk.n_in, hk.e_minimal, ?_⟩
  refine ⟨hk.n_minimal, hk.e_pos, hk.n_pos, ?_⟩
  exact ⟨hk.total_le, hk.has_room⟩

/-- The parsed empty "ssh-rsa" signature fits a 15-octet buffer, so a writer
that refuses it is false to `rsa_signature_write_rfc`. -/
theorem sig_write_refuted
    (P : ssh_host.RsaSignature → Slice U8 → Slice U8 → Usize → core.result.Result Usize ssh.Error →
      Slice U8 → Prop)
    (hP : ∀ s i o, P s i o 0#usize (.Err .Room) o →
      ¬ ((s.signature.start.val ≤ s.signature.end.val ∧ s.signature.end.val ≤ i.length) ∧
        15 + ((i.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
        (0#usize : Usize).val + 15 + ((i.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ o.length))
    (claim : ∀ s i o a, sigWriteNever s i o a ⦃ r o' => P s i o a r o' ⦄) : False := by
  obtain ⟨s, hs⟩ := sample_sig_exists
  have h := claim s (sl sigBlob) (sl (List.replicate 15 0#u8)) 0#usize
  simp only [sigWriteNever, WP.spec_ok, WP.uncurry'_pair] at h
  exact hP s _ _ h hs

end SshHostKeyCheck
