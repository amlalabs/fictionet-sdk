import SshProofs.Effect.HostKey.RsaKey
import SshProofs.Effect.HostKey.RsaSig

/-! # RSA host keys and signatures against the RFC spec

`ssh_host::RsaKey` and `ssh_host::RsaSignature`
(`crates/protocols/ssh/src/ssh/transport/host.rs`, the "ssh-rsa" formats of RFC
4253 section 6.6) against `decodeHostKey`, `PublicKeyBlobOk`,
`decodeSignature`, `encSignature` and `signatureFormatMatches` of the RFC
spec (`rfc/ssh`). A blob the parser reads is a whole blob of that format;
a blob it refuses is not one, is longer than a payload, or (for a key) has
an exponent or modulus that is not positive. The writers write the blob of
their fields. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshHostKey

open Ssh Ssh.WireProps SshPacket SshCodec SshReaders SshMessages SshWriters
open SshMessageWriters SshRfcMessages SshRfcWrite SshHostKeyFacts

/-- What `algorithm` reads at `a`: the string "ssh-rsa". -/
def AlgoRead (source : Slice U8) (a : Usize) : core.result.Result Usize ssh.Error → Prop
  | .Ok n => n.val ≤ source.length ∧
      (octs source.val).drop a.val = encStr (nm "ssh-rsa") ++ (octs source.val).drop n.val
  | .Err _ => ¬ ∃ rest, (octs source.val).drop a.val = encStr (nm "ssh-rsa") ++ rest

/-- What `RsaKey::parse` gives: a whole "ssh-rsa" key blob with a minimal
positive exponent and modulus, no longer than a payload. -/
def KeyPost (source : Slice U8) : core.result.Result (ssh_host.RsaKey × Usize) ssh.Error → Prop
  | .Ok (k, n) => KeyPostOk source k n
  | .Err _ => source.length ≤ 32768 → ¬ ∃ E N, KeyWire source E N

/-- What `RsaSignature::parse` gives: a whole "ssh-rsa" signature blob no
longer than a payload. -/
def SigPost (source : Slice U8) :
    core.result.Result (ssh_host.RsaSignature × Usize) ssh.Error → Prop
  | .Ok (s, n) => SigPostOk source s n
  | .Err _ => source.length ≤ 32768 → ¬ ∃ S, octs source.val = encStr (nm "ssh-rsa") ++ encStr S

/-- `RsaKey::parse` against RFC 4253 section 6.6: a blob it reads is, as a
whole, the "ssh-rsa" key `decodeHostKey` reads, with a positive exponent
and modulus; a blob of at most 32768 octets it refuses is no "ssh-rsa" key
with a positive exponent and modulus. -/
theorem rsa_key_parse_rfc (source : Slice U8) :
    ssh_host.RsaKey.parse source ⦃ r => match r with
      | .Ok (k, n) => n.val = source.length ∧
          Ssh.decodeHostKey (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
            .ok (some (.rsa (Ssh.twosVal ((source.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (Ssh.twosVal ((source.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv))))) ∧
          0 < Ssh.twosVal ((source.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          0 < Ssh.twosVal ((source.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv))
      | .Err _ => source.length ≤ 32768 → ∀ e n,
          Ssh.decodeHostKey (source.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok (some (.rsa e n)) →
            ¬ (0 < e ∧ 0 < n) ⦄ := by
  apply WP.spec_mono (key_parse_spec source)
  intro r h
  rcases r with ⟨k, n⟩ | e
  · have hn := h.len_eq
    have hS := h.bytes_eq
    have hel := h.e_len_le
    have hnl := h.n_len_le
    have hem := h.e_minimal
    have hnm := h.n_minimal
    refine ⟨hn, ?_, h.e_pos, h.n_pos⟩
    show decodeHostKey (octs source.val) = _
    rw [hS, encStr_minimal _ hem, encStr_minimal _ hnm]
    apply dec_rsa
    · rw [← mpint_unique _ _ ⟨hem, rfl⟩]; omega
    · rw [← mpint_unique _ _ ⟨hnm, rfl⟩]; omega
  · intro hl e n hd hpos
    obtain ⟨hS, he, hn⟩ := inv_rsa _ _ _ hd
    obtain ⟨hme, hve⟩ := mpintBytes_rep e
    obtain ⟨hmn, hvn⟩ := mpintBytes_rep n
    apply h hl
    exact ⟨mpintBytes e, mpintBytes n, {
      bytes_eq := hS
      e_minimal := hme
      n_minimal := hmn
      e_pos := by rw [hve]; exact hpos.1
      n_pos := by rw [hvn]; exact hpos.2
    }⟩

/-- `RsaKey::write` against RFC 4253 section 6.6: when it succeeds it
changed only the bytes from `a` to `n` of `out`, and those bytes are the
"ssh-rsa" key blob of the exponent and modulus its spans give, positive
integers, which `decodeHostKey` reads back and which `PublicKeyBlobOk`
allows for every RSA public key algorithm. When it fails, a span is outside
`input`, an integer is not minimal and positive, the key is longer than a
payload, or it does not fit in `out`. -/
theorem rsa_key_write_rfc (k : ssh_host.RsaKey) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaKey.write k input out a ⦃ r out' => match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
          ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) =
            Ssh.encStr (Ssh.nm "ssh-rsa") ++ (Ssh.encMpint (Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv))) ++
              Ssh.encMpint (Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)))) ∧
          Ssh.decodeHostKey (((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val)) =
            .ok (some (.rsa (Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)))
              (Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv))))) ∧
          0 < Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          0 < Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          ∀ alg ∈ [Ssh.nm "ssh-rsa", Ssh.nm "rsa-sha2-256", Ssh.nm "rsa-sha2-512"],
            Ssh.PublicKeyBlobOk alg (((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val))
      | .Err _ => ¬ ((k.e.start.val ≤ k.e.end.val ∧ k.e.end.val ≤ input.length) ∧
          (k.n.start.val ≤ k.n.end.val ∧ k.n.end.val ≤ input.length) ∧
          Ssh.mpintMinimal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
          Ssh.mpintMinimal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) = true ∧
          0 < Ssh.twosVal ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          0 < Ssh.twosVal ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)) ∧
          19 + ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)).length +
            ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
          a.val + 19 + ((input.val.slice k.e.start.val k.e.end.val).map (fun b => UInt8.ofBitVec b.bv)).length +
            ((input.val.slice k.n.start.val k.n.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ out.length) ⦄ := by
  apply WP.spec_mono (key_write_spec k input out a)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · have hf := h.frame
    have hb := h.bytes_eq
    have hem := h.e_minimal
    have hnm := h.n_minimal
    have hle := h.total_le
    have hb' : ((octs out'.val).drop a.val).take (n.val - a.val) = encStr (nm "ssh-rsa") ++
        (encMpint (twosVal (spb input.val k.e)) ++ encMpint (twosVal (spb input.val k.n))) := by
      rw [hb, encStr_minimal _ hem, encStr_minimal _ hnm]
    have hd : decodeHostKey (((octs out'.val).drop a.val).take (n.val - a.val)) =
        .ok (some (.rsa (twosVal (spb input.val k.e)) (twosVal (spb input.val k.n)))) := by
      rw [hb']
      apply dec_rsa
      · rw [← mpint_unique _ _ ⟨hem, rfl⟩]; omega
      · rw [← mpint_unique _ _ ⟨hnm, rfl⟩]; omega
    refine ⟨?_, hb', hd, ?_⟩
    · refine ⟨hf.ordered, hf.in_bounds, hf.len_eq, ?_⟩
      exact ⟨hf.prefix_eq, hf.suffix_eq⟩
    · refine ⟨h.e_pos, h.n_pos, ?_⟩
      intro alg halg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at halg
      have hdss1 : ¬ nm "ssh-rsa" = nm "ssh-dss" := by decide
      have hdss2 : ¬ nm "rsa-sha2-256" = nm "ssh-dss" := by decide
      have hdss3 : ¬ nm "rsa-sha2-512" = nm "ssh-dss" := by decide
      rcases halg with rfl | rfl | rfl <;>
        simp only [PublicKeyBlobOk, hdss1, hdss2, hdss3, ↓reduceIte, true_or, or_true] <;>
        exact ⟨_, _, hd⟩
  · intro hreq
    apply h
    casesm* _ ∧ _
    exact {
      e_in := ⟨by assumption, by assumption⟩
      n_in := ⟨by assumption, by assumption⟩
      e_minimal := by assumption
      n_minimal := by assumption
      e_pos := by assumption
      n_pos := by assumption
      total_le := by assumption
      has_room := by assumption
    }

/-- `RsaSignature::parse` against RFC 4253 section 6.6: a blob it reads is,
as a whole, the signature `decodeSignature` reads, whose format matches the
"ssh-rsa" key format; every signature a blob of at most 32768 octets it
refuses decodes to has another format. -/
theorem rsa_signature_parse_rfc (source : Slice U8) :
    ssh_host.RsaSignature.parse source ⦃ r => match r with
      | .Ok (s, n) => n.val = source.length ∧
          Ssh.decodeSignature (source.val.map (fun b => UInt8.ofBitVec b.bv)) =
            .ok ⟨Ssh.nm "ssh-rsa", (source.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩ ∧
          Ssh.signatureFormatMatches (Ssh.nm "ssh-rsa")
            ⟨Ssh.nm "ssh-rsa", (source.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩
      | .Err _ => source.length ≤ 32768 → ∀ sig,
          Ssh.decodeSignature (source.val.map (fun b => UInt8.ofBitVec b.bv)) = .ok sig →
            ¬ Ssh.signatureFormatMatches (Ssh.nm "ssh-rsa") sig ⦄ := by
  apply WP.spec_mono (sig_parse_spec source)
  intro r h
  rcases r with ⟨s, n⟩ | e
  · have hn := h.len_eq
    have hS := h.bytes_eq
    have hl := h.len_le
    refine ⟨hn, ?_, rfl⟩
    show decodeSignature (octs source.val) = _
    rw [hS]
    exact dec_sig _ _ (by decide) (by omega)
  · intro hl sig hd hf
    obtain ⟨hS, -, -⟩ := inv_sig _ _ hd
    apply h hl
    refine ⟨sig.blob, ?_⟩
    have hS' : octs source.val = encStr sig.format ++ encStr sig.blob := hS
    rw [hS', show sig.format = nm "ssh-rsa" from hf]

/-- `RsaSignature::write` against RFC 4253 section 6.6: when it succeeds it
changed only the bytes from `a` to `n` of `out`, and those bytes are
`encSignature` of the "ssh-rsa" signature its span gives, which
`decodeSignature` reads back. When it fails, the span is outside `input`,
the signature is longer than a payload, or it does not fit in `out`. -/
theorem rsa_signature_write_rfc (s : ssh_host.RsaSignature) (input out : Slice U8) (a : Usize) :
    ssh_host.RsaSignature.write s input out a ⦃ r out' => match r with
      | .Ok n => (a.val ≤ n.val ∧ n.val ≤ out.length ∧ out'.length = out.length ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).take a.val ∧
          (out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val = (out.val.map (fun b => UInt8.ofBitVec b.bv)).drop n.val) ∧
          ((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val) =
            Ssh.encSignature ⟨Ssh.nm "ssh-rsa", (input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩ ∧
          Ssh.decodeSignature (((out'.val.map (fun b => UInt8.ofBitVec b.bv)).drop a.val).take (n.val - a.val)) =
            .ok ⟨Ssh.nm "ssh-rsa", (input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)⟩
      | .Err _ => ¬ ((s.signature.start.val ≤ s.signature.end.val ∧ s.signature.end.val ≤ input.length) ∧
          15 + ((input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ 32768 ∧
          a.val + 15 + ((input.val.slice s.signature.start.val s.signature.end.val).map (fun b => UInt8.ofBitVec b.bv)).length ≤ out.length) ⦄ := by
  apply WP.spec_mono (sig_write_spec s input out a)
  rintro ⟨r, out'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  rcases r with n | e
  · obtain ⟨hf, hb, hle⟩ := h
    refine ⟨?_, hb, ?_⟩
    · refine ⟨hf.ordered, hf.in_bounds, hf.len_eq, ?_⟩
      exact ⟨hf.prefix_eq, hf.suffix_eq⟩
    · show decodeSignature (((octs out'.val).drop a.val).take (n.val - a.val)) = _
      rw [hb]
      exact dec_sig _ _ (by decide) (by omega)
  · exact h

end SshHostKey
