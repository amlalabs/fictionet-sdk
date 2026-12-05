import RfcAcceptance
import TlsProofs.Lemmas.Record
import TlsProofs.Lemmas.Ciphertext13
import TlsProofs.Lemmas.Extensions
import TlsProofs.Top.Hellos
import TlsProofs.Top.Fixed
import TlsProofs.Top.StatusRequest

/-! # TLS: the acceptance test against RFC 8446 (`rfc/tls`)

The top theorems of `protocols/tls/verification`, each stated with nothing
but the Aeneas translation of `protocols/tls/src/tls.rs`, the RFC spec
(`TlsProtoSpec`), Aeneas's library and Lean's core, and each checked by
`#rfc_acceptance` (`core/verification/rfc-acceptance`): a witness that its
hypotheses can hold, and a mutant of the translated function it is about
for which it is false. The proofs are the theorems of `TlsRecord` and
`TlsCiphertext13`; the macros below only spell out, in place, how a
translated octet, record, message or protected record is the spec's.
`#rfc_coverage` at the end lists the codec rules of the spec with the
theorem that covers each, or "not covered". -/

open Aeneas Aeneas.Std Result fictionet_proto_tls

namespace TlsAcceptance

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => (UInt8.ofBitVec b.bv)) $l)

/-- A translated plaintext record as the spec's `TLSPlaintext`. -/
local macro "plain(" r:term ")" : term =>
  `(({ ctype := UInt8.ofBitVec ($r).content_type.bv,
       legacyRecordVersion := UInt16.ofBitVec ($r).legacy_version.bv,
       fragment := wire(($r).fragment.val) } : Tls.TLSPlaintext))

/-- A translated handshake message as the spec's `Handshake`. -/
local macro "msg(" m:term ")" : term =>
  `(({ msgType := UInt8.ofBitVec ($m).kind.bv, body := wire(($m).body.val) } : Tls.Handshake))

/-- A protected record `read_from` gives on `b` as the spec's
`TLSCiphertext`: its opaque type, its legacy version, and the octets of `b`
its span covers. -/
local macro "cipher(" b:term ", " v:term ")" : term =>
  `(({ opaqueType := UInt8.ofBitVec ($v).opaque_type.bv,
       legacyRecordVersion := UInt16.ofBitVec ($v).legacy_version.bv,
       encryptedRecord := wire((($b).val.drop ($v).encrypted_record.start.val).take
         (($v).encrypted_record.end.val - ($v).encrypted_record.start.val)) } : Tls.TLSCiphertext))

/-! ## Values for the witnesses and the refutations -/

/-- A slice of the given octets. -/
def sl (l : List U8) (h : l.length ≤ Usize.max) : Slice U8 :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList l, h⟩

@[simp] theorem sl_val (l : List U8) (h : l.length ≤ Usize.max) : (sl l h).val = l := by
  simp only [sl, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

/-- The empty slice. -/
def none0 : Slice U8 := sl [] (by simp)

/-- A handshake record of four octets: `22, 0x0303, 4, 1 0 0 0`. -/
def hsRecord : List U8 := [22#u8, 3#u8, 3#u8, 0#u8, 4#u8, 1#u8, 0#u8, 0#u8, 0#u8]

def hsRecordS : Slice U8 := sl hsRecord (by simp [hsRecord]; scalar_tac)

/-- The spec's record `hsRecord` encodes. -/
def hsRecordSpec : Tls.TLSPlaintext :=
  { ctype := 22, legacyRecordVersion := 0x0303, fragment := [1, 0, 0, 0] }

theorem hsRecord_enc : TlsRecord.octs hsRecordS.val = Tls.tlsPlaintextG.enc hsRecordSpec ++ TlsRecord.octs [] := by
  simp only [hsRecordS, sl_val]; decide

/-- A record of type 25, which RFC 8446 does not define. -/
def badRecord : List U8 := [25#u8, 3#u8, 3#u8, 0#u8, 1#u8, 0#u8]

def badRecordS : Slice U8 := sl badRecord (by simp [badRecord]; scalar_tac)

def badRecordSpec : Tls.TLSPlaintext :=
  { ctype := 25, legacyRecordVersion := 0x0303, fragment := [0] }

theorem badRecord_enc : TlsRecord.octs badRecordS.val = Tls.tlsPlaintextG.enc badRecordSpec ++ TlsRecord.octs [] := by
  simp only [badRecordS, sl_val]; decide

/-- A receiver's state with no flag set: plaintext, not skipping. -/
def quiet : Tls.RecordCtx :=
  { readKey := .plaintext, readSeq := 0, ccsWindow := false, statelessServerStart := false,
    handshakePending := false, skippingEarlyFailures := false, skippingEarlyCiphertext := false }

theorem hsRecord_no_fault : ∀ a, ¬ Tls.PlainRecordFault quiet hsRecordSpec .must a := by
  intro a h
  cases h <;> simp_all [quiet, hsRecordSpec, Tls.ContentType.Defined, Tls.ContentType.changeCipherSpec,
    Tls.ContentType.alert, Tls.ContentType.handshake, Tls.ContentType.applicationData]

theorem hsRecord_reads : ∃ r rest,
    tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read hsRecordS = ok (.Ok (r, rest)) ∧
      TlsRecord.specOf r = hsRecordSpec ∧ rest.val = [] :=
  TlsRecord.plain_complete quiet rfl hsRecordSpec hsRecord_no_fault hsRecordS [] hsRecord_enc

/-- The translated record `hsRecord` encodes. -/
def hsRecordT : tls.PlaintextRecord :=
  { content_type := 22#u8, legacy_version := 771#u16,
    fragment := sl [1#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac) }

theorem hsRecordT_ok : Tls.PlainRecordOk false (TlsRecord.specOf hsRecordT) := by
  simp only [TlsRecord.specOf, hsRecordT, TlsRecord.octs, sl_val]
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl, by decide, by decide, by decide, by decide,
    by decide⟩

/-- The translated record `badRecord` encodes. -/
def badRecordT : tls.PlaintextRecord :=
  { content_type := 25#u8, legacy_version := 771#u16, fragment := sl [0#u8] (by simp; scalar_tac) }

theorem undefined25 : ¬ Tls.ContentType.Defined (TlsRecord.oct 25#u8) := fun h => by
  have := (TlsRecord.defined_iff 25#u8).mp h
  revert this; decide

/-- A record whose translation reads it as any type with the slice as its
fragment: the mutant of the plaintext reader. -/
def anyRecord (t : U8) (s : Slice U8) :
    Result (core.result.Result (tls.PlaintextRecord × Slice U8) tls.Error) :=
  ok (.Ok ({ content_type := t, legacy_version := 0#u16, fragment := s }, s))

theorem none0_not_plain : ∀ n (r : Tls.TLSPlaintext),
    ¬ Tls.tlsPlaintextG.Parses (TlsRecord.octs (none0.val.take n)) r := by
  intro n r ⟨_, h⟩
  have := congrArg List.length h
  simp [none0, TlsRecord.octs, Tls.tlsPlaintextG, Tls.u8] at this

/-- An empty handshake message of type 1: `1, 0 0 0`. -/
def hsMsgS : Slice U8 := sl [1#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

def hsMsgSpec : Tls.Handshake := { msgType := 1, body := [] }

theorem hsMsg_syn : Tls.handshakeG.syn hsMsgSpec := by simp [Tls.handshakeG, hsMsgSpec]

theorem hsMsg_enc : TlsRecord.octs hsMsgS.val = Tls.handshakeG.enc hsMsgSpec ++ TlsRecord.octs [] := by
  simp only [hsMsgS, sl_val]; decide

def hsMsgT : tls.Handshake := { kind := 1#u8, body := none0 }

theorem hsMsgT_syn : Tls.handshakeG.syn (TlsRecord.hsSpec hsMsgT) := by
  simp [Tls.handshakeG, TlsRecord.hsSpec, hsMsgT, TlsRecord.octs, none0]

/-- `n` zero octets, built with their length in the type, so that no proof
about them computes a list of `n` elements. -/
def zeros : (n : Nat) → Aeneas.Data.ListN.ListN U8 n
  | 0 => .nil
  | k + 1 => .cons 0#u8 (zeros k)

/-- A body of 2^24 octets, one more than a handshake message can carry. -/
def bigMsgT : tls.Handshake :=
  { kind := 1#u8, body := ⟨2 ^ 24, zeros (2 ^ 24), by scalar_tac⟩ }

theorem bigMsgT_not_syn : ¬ Tls.handshakeG.syn (TlsRecord.hsSpec bigMsgT) := by
  show ¬ (TlsRecord.octs (zeros (2 ^ 24)).toList).length < 2 ^ 24
  rw [TlsRecord.octs_length, Aeneas.Data.ListN.ListN_length]
  exact Nat.lt_irrefl _

def anyMsg (s : Slice U8) : Result (core.result.Result (tls.Handshake × Slice U8) tls.Error) :=
  ok (.Ok ({ kind := 0#u8, body := s }, s))

theorem none0_not_msg : ∀ n (m : Tls.Handshake),
    ¬ Tls.handshakeG.Parses (TlsRecord.octs (none0.val.take n)) m := by
  intro n m ⟨_, h⟩
  have := congrArg List.length h
  simp [none0, TlsRecord.octs, Tls.handshakeG, Tls.u8, Tls.be] at this

/-- A stapled OCSP status of one response octet: `1, 0 0 1, 30`. -/
def ocspS : Slice U8 := sl [1#u8, 0#u8, 0#u8, 1#u8, 48#u8] (by simp; scalar_tac)

def ocspBody : Tls.Bytes := [48]

theorem ocspBody_holds : (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds ocspBody := by
  simp [Tls.Bound.Holds, ocspBody]

theorem ocsp_enc : TlsRecord.octs ocspS.val = Tls.certificateStatusG.enc ocspBody ++ TlsRecord.octs [] := by
  simp only [ocspS, sl_val]; decide

/-- A status of type 2, which RFC 6066 section 8 does not define for a
certificate entry. -/
def badStatusS : Slice U8 := sl [2#u8] (by simp; scalar_tac)

def anyStatus (s : Slice U8) : Result (core.result.Result (tls.EntryStatus × Slice U8) tls.Error) :=
  ok (.Ok (.Ocsp { response := s }, s))

theorem none0_not_status : ∀ n (r : Tls.Bytes),
    ¬ ((Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r ∧
      Tls.certificateStatusG.enc r = TlsRecord.octs (none0.val.take n)) := by
  intro n r ⟨_, h⟩
  have := congrArg List.length h
  simp [none0, TlsRecord.octs, Tls.certificateStatusG, Tls.u8, Tls.vec] at this

/-- An empty protected record: `23, 0x0303, 0`. -/
def ctS : Slice U8 := sl [23#u8, 3#u8, 3#u8, 0#u8, 0#u8] (by simp; scalar_tac)

def ctSpec0 : Tls.TLSCiphertext := { opaqueType := 23, legacyRecordVersion := 0x0303, encryptedRecord := [] }

theorem ct_enc0 : TlsRecord.octs ctS.val = Tls.tlsCiphertextG.enc ctSpec0 ++ TlsRecord.octs [] := by
  simp only [ctS, sl_val]; decide

/-- A protected record whose opaque type is handshake (22). -/
def ctBadS : Slice U8 := sl [22#u8, 3#u8, 3#u8, 0#u8, 0#u8] (by simp; scalar_tac)

def ctBad : Tls.TLSCiphertext := { opaqueType := 22, legacyRecordVersion := 0x0303, encryptedRecord := [] }

theorem ctBad_enc : TlsRecord.octs ctBadS.val = Tls.tlsCiphertextG.enc ctBad ++ TlsRecord.octs [] := by
  simp only [ctBadS, sl_val]; decide

/-- The mutant of the protected-record reader: a record of opaque type 0
whatever the octets. -/
def anyCipher (rd : tls.wire.Reader) : Result (core.result.Result tls.Ciphertext13 tls.Error × tls.wire.Reader) :=
  ok (.Ok { opaque_type := 0#u8, legacy_version := 0#u16,
            encrypted_record := { start := 0#usize, «end» := 0#usize } }, rd)

theorem none0_not_cipher : ∀ n (c : Tls.TLSCiphertext),
    ¬ Tls.tlsCiphertextG.Parses (TlsRecord.octs (none0.val.take n)) c := by
  intro n c ⟨_, h⟩
  have := congrArg List.length h
  simp [none0, TlsRecord.octs, Tls.tlsCiphertextG, Tls.u8] at this

/-! ## Plaintext records (RFC 8446 section 5.1) -/

/-- Decode: a record `read` gives is a valid `tlsPlaintextG` encoding at the
front of the octets, with a defined type, at most 2^14 octets, and a
non-empty handshake fragment; the rest is what follows. -/
theorem plaintext_decode : ∀ (s : Slice U8) (r : tls.PlaintextRecord) (rest : Slice U8),
    tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r, rest)) →
    ∃ n, Tls.tlsPlaintextG.Parses (wire(s.val.take n)) plain(r) ∧ rest.val = s.val.drop n ∧
      Tls.ContentType.Defined plain(r).ctype ∧ plain(r).fragment.length ≤ 2 ^ 14 ∧
      (plain(r).ctype = Tls.ContentType.handshake → plain(r).fragment ≠ []) :=
  TlsRecord.plain_sound

#rfc_acceptance plaintext_decode
  (witness := by
    obtain ⟨r, rest, h, -, -⟩ := hsRecord_reads
    exact ⟨_, r, rest, h, trivial⟩)
  (mutant tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read := anyRecord 99#u8)
  (refutes := fun claim => by
    obtain ⟨n, -, -, hd, -⟩ := claim none0 _ none0 rfl
    have := (TlsRecord.defined_iff 99#u8).mp hd
    revert this; decide)
  (pin := 3059989271519435460)

/-- Decode, the other way (`Tls.ReceiveRecord`): every valid encoding of a
record a receiver outside early-data skipping may take, one with no MUST
fault of `Tls.PlainRecordFault`, followed by anything, is read back. -/
theorem plaintext_complete : ∀ (ctx : Tls.RecordCtx), ctx.skippingEarlyCiphertext = false →
    ∀ (r : Tls.TLSPlaintext), (∀ a, ¬ Tls.PlainRecordFault ctx r .must a) →
    ∀ (s : Slice U8) (tail : List U8), wire(s.val) = Tls.tlsPlaintextG.enc r ++ wire(tail) →
    ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
      plain(r') = r ∧ rest.val = tail :=
  TlsRecord.plain_complete

#rfc_acceptance plaintext_complete
  (witness := ⟨quiet, rfl, hsRecordSpec, hsRecord_no_fault, hsRecordS, [], hsRecord_enc, trivial⟩)
  (mutant tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read := fun _ => ok (.Err .Value))
  (refutes := fun claim => by
    obtain ⟨r', rest, h, -⟩ :=
      claim quiet rfl hsRecordSpec hsRecord_no_fault hsRecordS [] hsRecord_enc
    simp at h)
  (pin := 4501727980799715771)

/-- Rejection (sections 5 and 5.1): the encoding of a record with a fault of
`Tls.PlainRecordFault` that holds in every state (an undefined type, more
than 2^14 octets, an empty handshake fragment), followed by anything, is
refused. -/
theorem plaintext_refuses : ∀ (r : Tls.TLSPlaintext), Tls.tlsPlaintextG.syn r →
    ∀ (s : Slice U8) (tail : List U8), wire(s.val) = Tls.tlsPlaintextG.enc r ++ wire(tail) →
    (¬ Tls.ContentType.Defined r.ctype ∨ 2 ^ 14 < r.fragment.length ∨
      (r.ctype = Tls.ContentType.handshake ∧ r.fragment = [])) →
    ∃ e, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Err e) :=
  TlsRecord.plain_refuses

#rfc_acceptance plaintext_refuses
  (witness := ⟨badRecordSpec, by simp [Tls.tlsPlaintextG, badRecordSpec], badRecordS, [],
    badRecord_enc, Or.inl undefined25, trivial⟩)
  (mutant tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read := anyRecord 0#u8)
  (refutes := fun claim => by
    obtain ⟨e, h⟩ := claim badRecordSpec (by simp [Tls.tlsPlaintextG, badRecordSpec]) badRecordS []
      badRecord_enc (Or.inl undefined25)
    simp [anyRecord] at h)
  (pin := 3197189385913306590)

/-- Rejection of what does not parse (section 6, `decode_error`): octets
no front of which is a valid `tlsPlaintextG` encoding are refused. -/
theorem plaintext_unparsed : ∀ (s : Slice U8),
    (∀ n r, ¬ Tls.tlsPlaintextG.Parses (wire(s.val.take n)) r) →
    ∃ e, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Err e) :=
  TlsRecord.plain_refuses_unparsed

#rfc_acceptance plaintext_unparsed
  (witness := ⟨none0, none0_not_plain, trivial⟩)
  (mutant tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read := anyRecord 0#u8)
  (refutes := fun claim => by
    obtain ⟨e, h⟩ := claim none0 none0_not_plain
    simp [anyRecord] at h)
  (pin := 7507866840483718166)

/-- The rule `Tls.PlainRecordFault` as far as a record reader can see it: the reader has no
connection state. For every valid `tlsPlaintextG` encoding followed by anything: if some
receive state outside early-data skipping gives the record no MUST fault, it is read back with
the rest; if every receive state gives it a MUST fault (a type RFC 8446 does not define, a
fragment over the limit, an empty handshake fragment, an alert record of other than one alert,
or a change_cipher_spec record other than the single octet 0x01), it is refused. -/
theorem plaintext_rfc : ∀ (r : Tls.TLSPlaintext), Tls.tlsPlaintextG.syn r →
    ∀ (s : Slice U8) (tail : List U8), wire(s.val) = Tls.tlsPlaintextG.enc r ++ wire(tail) →
    ((∃ ctx : Tls.RecordCtx, ctx.skippingEarlyCiphertext = false ∧
        ∀ a, ¬ Tls.PlainRecordFault ctx r .must a) →
      ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
        plain(r') = r ∧ rest.val = tail) ∧
    ((∀ ctx, ∃ a, Tls.PlainRecordFault ctx r .must a) →
      ∃ e, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Err e)) :=
  fun r hs s tail hb =>
    ⟨fun ⟨ctx, hk, hf⟩ => TlsRecord.plain_complete ctx hk r hf s tail hb,
     fun hall => TlsRecord.plain_refuses_faulty r hs s tail hb hall⟩

#rfc_acceptance plaintext_rfc
  (witness := ⟨hsRecordSpec, by simp [Tls.tlsPlaintextG, hsRecordSpec], hsRecordS, [],
    hsRecord_enc, trivial⟩)
  (mutant tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read := anyRecord 0#u8)
  (refutes := fun claim => by
    have h := claim badRecordSpec (by simp [Tls.tlsPlaintextG, badRecordSpec]) badRecordS []
      badRecord_enc
    obtain ⟨e, he⟩ := h.2 (fun _ => ⟨_, .undefinedType undefined25⟩)
    simp [anyRecord] at he)
  (pin := 10817972102793297542)

/-- Encode (`Tls.PlainRecordOk`): for a record a sender may put on the wire
unprotected, `header` writes five octets that, then the fragment, are the
record's `tlsPlaintextG` encoding. -/
theorem plaintext_encode : ∀ (initialClientHello : Bool) (r : tls.PlaintextRecord),
    Tls.PlainRecordOk initialClientHello plain(r) →
    ∃ h, tls.PlaintextRecord.header r = ok (.Ok h) ∧
      wire(h.val) ++ wire(r.fragment.val) = Tls.tlsPlaintextG.enc plain(r) :=
  TlsRecord.plain_header_spec

#rfc_acceptance plaintext_encode
  (witness := ⟨false, hsRecordT, hsRecordT_ok, trivial⟩)
  (mutant tls.PlaintextRecord.header := fun _ => ok (.Err .Value))
  (refutes := fun claim => by
    obtain ⟨h, hh, -⟩ := claim false hsRecordT hsRecordT_ok
    simp at hh)
  (pin := 4928182148007180305)

/-- Encoding refused: `header` refuses a record with an undefined type, more
than 2^14 octets, or an empty handshake fragment. -/
theorem plaintext_encode_refuses : ∀ (r : tls.PlaintextRecord),
    (¬ Tls.ContentType.Defined plain(r).ctype ∨ 2 ^ 14 < plain(r).fragment.length ∨
      (plain(r).ctype = Tls.ContentType.handshake ∧ plain(r).fragment = [])) →
    ∃ e, tls.PlaintextRecord.header r = ok (.Err e) :=
  TlsRecord.plain_header_refuses

#rfc_acceptance plaintext_encode_refuses
  (witness := ⟨badRecordT, Or.inl undefined25, trivial⟩)
  (mutant tls.PlaintextRecord.header := fun _ => ok (.Ok (Std.Array.make 5#usize [0#u8, 0#u8, 0#u8, 0#u8, 0#u8])))
  (refutes := fun claim => by
    obtain ⟨e, h⟩ := claim badRecordT (Or.inl undefined25)
    simp at h)
  (pin := 15705284324114835822)

/-- Round trip: for a record a sender may put on the wire unprotected, the
octets `header` writes, then the fragment, then anything, are read back as
the same record and the rest. -/
theorem plaintext_roundtrip : ∀ (initialClientHello : Bool) (r : tls.PlaintextRecord),
    Tls.PlainRecordOk initialClientHello plain(r) →
    ∃ h, tls.PlaintextRecord.header r = ok (.Ok h) ∧
      ∀ (s : Slice U8) (tail : List U8), s.val = h.val ++ r.fragment.val ++ tail →
        ∃ r' rest, tls.PlaintextRecord.Insts.Fictionet_pzReadAError.read s = ok (.Ok (r', rest)) ∧
          plain(r') = plain(r) ∧ rest.val = tail :=
  TlsRecord.plain_roundtrip

#rfc_acceptance plaintext_roundtrip
  (witness := ⟨false, hsRecordT, hsRecordT_ok, trivial⟩)
  (mutant tls.PlaintextRecord.header := fun _ => ok (.Err .Value))
  (refutes := fun claim => by
    obtain ⟨h, hh, -⟩ := claim false hsRecordT hsRecordT_ok
    simp at hh)
  (pin := 9229497141635280690)

/-! ## Handshake messages (RFC 8446 section 4) -/

/-- Decode: a message `read` gives is a valid `handshakeG` encoding at the
front of the octets; the rest is what follows. -/
theorem handshake_decode : ∀ (s : Slice U8) (m : tls.Handshake) (rest : Slice U8),
    tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m, rest)) →
    ∃ n, Tls.handshakeG.Parses (wire(s.val.take n)) msg(m) ∧ rest.val = s.val.drop n :=
  TlsRecord.hs_sound

#rfc_acceptance handshake_decode
  (witness := by
    obtain ⟨m, rest, h, -⟩ := TlsRecord.hs_complete hsMsgSpec hsMsg_syn hsMsgS [] hsMsg_enc
    exact ⟨_, m, rest, h, trivial⟩)
  (mutant tls.Handshake.Insts.Fictionet_pzReadAError.read := anyMsg)
  (refutes := fun claim => by
    obtain ⟨n, ⟨-, h⟩, -⟩ := claim none0 _ none0 rfl
    have := congrArg List.length h
    simp [none0, Tls.handshakeG, Tls.u8, Tls.be] at this)
  (pin := 2561777728668678580)

/-- Decode, the other way: every valid `handshakeG` encoding, followed by
anything, is read back. -/
theorem handshake_complete : ∀ (m : Tls.Handshake), Tls.handshakeG.syn m →
    ∀ (s : Slice U8) (tail : List U8), wire(s.val) = Tls.handshakeG.enc m ++ wire(tail) →
    ∃ m' rest, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m', rest)) ∧
      msg(m') = m ∧ rest.val = tail :=
  TlsRecord.hs_complete

#rfc_acceptance handshake_complete
  (witness := ⟨hsMsgSpec, hsMsg_syn, hsMsgS, [], hsMsg_enc, trivial⟩)
  (mutant tls.Handshake.Insts.Fictionet_pzReadAError.read := fun _ => ok (.Err .Cut))
  (refutes := fun claim => by
    obtain ⟨m, rest, h, -⟩ := claim hsMsgSpec hsMsg_syn hsMsgS [] hsMsg_enc
    simp at h)
  (pin := 12991560533345426240)

/-- Rejection of what does not parse (section 6, `decode_error`). -/
theorem handshake_unparsed : ∀ (s : Slice U8),
    (∀ n m, ¬ Tls.handshakeG.Parses (wire(s.val.take n)) m) →
    ∃ e, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Err e) :=
  TlsRecord.hs_refuses_unparsed

#rfc_acceptance handshake_unparsed
  (witness := ⟨none0, none0_not_msg, trivial⟩)
  (mutant tls.Handshake.Insts.Fictionet_pzReadAError.read := anyMsg)
  (refutes := fun claim => by
    obtain ⟨e, h⟩ := claim none0 none0_not_msg
    simp [anyMsg] at h)
  (pin := 11551141689581983745)

/-- Encode: for a message `handshakeG` can encode, `header` writes four
octets that, then the body, are its encoding. -/
theorem handshake_encode : ∀ (m : tls.Handshake), Tls.handshakeG.syn msg(m) →
    ∃ h, tls.Handshake.header m = ok (.Ok h) ∧
      wire(h.val) ++ wire(m.body.val) = Tls.handshakeG.enc msg(m) :=
  fun m hs => TlsRecord.hs_header_spec m (by simpa [Tls.handshakeG] using hs)

#rfc_acceptance handshake_encode
  (witness := ⟨hsMsgT, hsMsgT_syn, trivial⟩)
  (mutant tls.Handshake.header := fun _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨h, hh, -⟩ := claim hsMsgT hsMsgT_syn
    simp at hh)
  (pin := 18335828249391060787)

/-- Encoding refused: `header` refuses a body `handshakeG` cannot encode
(2^24 octets or more). -/
theorem handshake_encode_refuses : ∀ (m : tls.Handshake), ¬ Tls.handshakeG.syn msg(m) →
    tls.Handshake.header m = ok (.Err .Length) :=
  fun m hs => TlsRecord.hs_header_refuses m (by simpa [Tls.handshakeG] using hs)

#rfc_acceptance handshake_encode_refuses
  (witness := ⟨bigMsgT, bigMsgT_not_syn, trivial⟩)
  (mutant tls.Handshake.header := fun _ => ok (.Ok (Std.Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8])))
  (refutes := fun claim => by
    have h := claim bigMsgT bigMsgT_not_syn
    simp at h)
  (pin := 16088366155445148153)

/-- Round trip: for a message `handshakeG` can encode, the octets `header`
writes, then the body, then anything, are read back as the same message. -/
theorem handshake_roundtrip : ∀ (m : tls.Handshake), Tls.handshakeG.syn msg(m) →
    ∃ h, tls.Handshake.header m = ok (.Ok h) ∧
      ∀ (s : Slice U8) (tail : List U8), s.val = h.val ++ m.body.val ++ tail →
        ∃ m' rest, tls.Handshake.Insts.Fictionet_pzReadAError.read s = ok (.Ok (m', rest)) ∧
          msg(m') = msg(m) ∧ rest.val = tail :=
  TlsRecord.hs_roundtrip

#rfc_acceptance handshake_roundtrip
  (witness := ⟨hsMsgT, hsMsgT_syn, trivial⟩)
  (mutant tls.Handshake.header := fun _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨h, hh, -⟩ := claim hsMsgT hsMsgT_syn
    simp at hh)
  (pin := 6938977114752307128)

/-! ## A certificate entry's status (RFC 8446 section 4.4.2.1, RFC 6066 section 8)

The reader keeps the stapled OCSP response as a span and does not decode its DER, so it
accepts responses that are not one complete DER OCSPResponse
(`X509Spec.Ocsp.OcspResponseDer`, part of `Tls.certificateStatusG.syn`). The theorems below
state the TLS framing only, and `Tls.certificateStatusG` is listed as not covered. -/

/-- Decode: a status `read` gives is, at the front of the octets, the
`certificateStatusG` encoding of an OCSP response of `<1..2^24-1>` octets;
the rest is what follows. -/
theorem status_decode : ∀ (s : Slice U8) (o : tls.StapledOcsp) (rest : Slice U8),
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (.Ocsp o, rest)) →
    ∃ n, (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds (wire(o.response.val)) ∧
      Tls.certificateStatusG.enc (wire(o.response.val)) = wire(s.val.take n) ∧
      rest.val = s.val.drop n :=
  fun s o rest h => TlsRecord.status_sound s (.Ocsp o) rest h

#rfc_acceptance status_decode
  (witness := by
    obtain ⟨e, rest, h, -, -⟩ := TlsRecord.status_complete ocspBody ocspBody_holds ocspS [] ocsp_enc
    cases e with
    | Ocsp o => exact ⟨_, o, rest, h, trivial⟩)
  (mutant tls.EntryStatus.Insts.Fictionet_pzReadAError.read := anyStatus)
  (refutes := fun claim => by
    obtain ⟨n, hb, -⟩ := claim none0 _ none0 rfl
    simp [Tls.Bound.Holds, none0] at hb)
  (pin := 12727010501888766362)

/-- Decode, the other way: the `certificateStatusG` encoding of every OCSP
response of `<1..2^24-1>` octets, followed by anything, is read back. -/
theorem status_complete : ∀ (r : Tls.Bytes), (Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r →
    ∀ (s : Slice U8) (tail : List U8), wire(s.val) = Tls.certificateStatusG.enc r ++ wire(tail) →
    ∃ o rest, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Ok (.Ocsp o, rest)) ∧
      wire(o.response.val) = r ∧ rest.val = tail := by
  intro r hr s tail hb
  obtain ⟨e, rest, h, he, hrest⟩ := TlsRecord.status_complete r hr s tail hb
  cases e with
  | Ocsp o => exact ⟨o, rest, h, he, hrest⟩

#rfc_acceptance status_complete
  (witness := ⟨ocspBody, ocspBody_holds, ocspS, [], ocsp_enc, trivial⟩)
  (mutant tls.EntryStatus.Insts.Fictionet_pzReadAError.read := fun _ => ok (.Err .Value))
  (refutes := fun claim => by
    obtain ⟨o, rest, h, -⟩ := claim ocspBody ocspBody_holds ocspS [] ocsp_enc
    simp at h)
  (pin := 11154819026223553818)

/-- Rejection: a status type other than `Tls.statusTypeOcsp` is refused
with `Error.Value`. -/
theorem status_refuses : ∀ (s : Slice U8), s.val ≠ [] →
    UInt8.ofBitVec s.val[0]!.bv ≠ Tls.statusTypeOcsp →
    tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err .Value) :=
  TlsRecord.status_refuses

#rfc_acceptance status_refuses
  (witness := ⟨badStatusS, by simp [badStatusS], by simp only [badStatusS, sl_val]; decide, trivial⟩)
  (mutant tls.EntryStatus.Insts.Fictionet_pzReadAError.read := anyStatus)
  (refutes := fun claim => by
    have h := claim badStatusS (by simp [badStatusS]) (by simp only [badStatusS, sl_val]; decide)
    simp [anyStatus] at h)
  (pin := 14143327965177511478)

/-- Rejection of what does not parse: octets no front of which is the
`certificateStatusG` encoding of a response of `<1..2^24-1>` octets are
refused. -/
theorem status_unparsed : ∀ (s : Slice U8),
    (∀ n r, ¬ ((Tls.Bound.mk 1 (2 ^ 24 - 1)).Holds r ∧
      Tls.certificateStatusG.enc r = wire(s.val.take n))) →
    ∃ e, tls.EntryStatus.Insts.Fictionet_pzReadAError.read s = ok (.Err e) :=
  TlsRecord.status_refuses_unparsed

#rfc_acceptance status_unparsed
  (witness := ⟨none0, none0_not_status, trivial⟩)
  (mutant tls.EntryStatus.Insts.Fictionet_pzReadAError.read := anyStatus)
  (refutes := fun claim => by
    obtain ⟨e, h⟩ := claim none0 none0_not_status
    simp [anyStatus] at h)
  (pin := 17481252748477989695)

/-! ## Protected records (RFC 8446 section 5.2) -/

/-- Decode: a protected record `read_from` gives is a valid `tlsCiphertextG`
encoding at the front of the octets, the reader past it, of opaque type
application_data, legacy version 0x0303 and at most 2^14 + 256 octets. -/
theorem ciphertext_decode : ∀ (b : Slice U8),
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v →
        Tls.tlsCiphertextG.Parses (wire(b.val.take r.at.val)) cipher(b, v) ∧
        cipher(b, v).opaqueType = Tls.ContentType.applicationData ∧
        cipher(b, v).legacyRecordVersion = Tls.Version.tls12 ∧
        cipher(b, v).encryptedRecord.length ≤ 2 ^ 14 + 256 ⦄ :=
  TlsCiphertext13.ct_sound

#rfc_acceptance ciphertext_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := anyCipher)
  (refutes := fun claim => by
    have h := claim none0
    simp only [anyCipher, WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨-, ho, -⟩ := h _ rfl
    revert ho; decide)
  (pin := 2591153084137174016)

/-- Decode, the other way: the `tlsCiphertextG` encoding of every protected
record of opaque type application_data, legacy version 0x0303 and at most
2^14 + 256 octets, followed by anything, is read back. -/
theorem ciphertext_complete : ∀ (c : Tls.TLSCiphertext),
    c.opaqueType = Tls.ContentType.applicationData → c.legacyRecordVersion = Tls.Version.tls12 →
    c.encryptedRecord.length ≤ 2 ^ 14 + 256 →
    ∀ (b : Slice U8) (tail : List U8), wire(b.val) = Tls.tlsCiphertextG.enc c ++ wire(tail) →
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ cipher(b, v) = c ∧ r.at.val = b.length - tail.length ⦄ :=
  TlsCiphertext13.ct_complete

#rfc_acceptance ciphertext_complete
  (witness := ⟨ctSpec0, rfl, rfl, by simp [ctSpec0], ctS, [], ct_enc0, trivial⟩)
  (mutant tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from :=
    fun rd => ok (.Err .Value, rd))
  (refutes := fun claim => by
    have h := claim ctSpec0 rfl rfl (by simp [ctSpec0]) ctS [] ct_enc0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    simp at hv)
  (pin := 14113157010983022123)

/-- Rejection: the encoding of a protected record whose opaque type is not
application_data, whose legacy version is not 0x0303, or whose encrypted
record is over 2^14 + 256 octets, followed by anything, is refused. -/
theorem ciphertext_refuses : ∀ (c : Tls.TLSCiphertext), Tls.tlsCiphertextG.syn c →
    ∀ (b : Slice U8) (tail : List U8), wire(b.val) = Tls.tlsCiphertextG.enc c ++ wire(tail) →
    (c.opaqueType ≠ Tls.ContentType.applicationData ∨
      c.legacyRecordVersion ≠ Tls.Version.tls12 ∨ 2 ^ 14 + 256 < c.encryptedRecord.length) →
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r =>
      ∃ e, out = .Err e ⦄ :=
  TlsCiphertext13.ct_refuses

#rfc_acceptance ciphertext_refuses
  (witness := ⟨ctBad, by simp [Tls.tlsCiphertextG, ctBad], ctBadS, [], ctBad_enc,
    Or.inl (by simp only [ctBad]; decide), trivial⟩)
  (mutant tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := anyCipher)
  (refutes := fun claim => by
    have h := claim ctBad (by simp [Tls.tlsCiphertextG, ctBad]) ctBadS [] ctBad_enc
      (Or.inl (by simp only [ctBad]; decide))
    simp only [anyCipher, WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    simp at he)
  (pin := 16883476753201391622)

/-- Rejection of what does not parse (section 6, `decode_error`). -/
theorem ciphertext_unparsed : ∀ (b : Slice U8),
    (∀ n c, ¬ Tls.tlsCiphertextG.Parses (wire(b.val.take n)) c) →
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r =>
      ∃ e, out = .Err e ⦄ :=
  TlsCiphertext13.ct_refuses_unparsed

#rfc_acceptance ciphertext_unparsed
  (witness := ⟨none0, none0_not_cipher, trivial⟩)
  (mutant tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := anyCipher)
  (refutes := fun claim => by
    have h := claim none0 none0_not_cipher
    simp only [anyCipher, WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    simp at he)
  (pin := 1607604992852918615)

/-! ### RFC 8446 sections 5.2 to 5.4, `Tls.ProtectedRecordFault`: the faults of a protected record. -/

/-- A receiver that skips records that fail to deprotect (section 4.2.10),
with no other flag set. -/
def skipping : Tls.RecordCtx := { quiet with skippingEarlyFailures := true }

/-- A read side whose decryption never succeeds. -/
def noDecrypt : Tls.ReadCrypto :=
  { decrypt := fun _ _ _ _ => none, iv := fun _ => List.replicate 12 0,
    nonceMin := fun _ => 12, nonceMax := fun _ => 12,
    nonceParameters := fun _ _ => by simp [Tls.AeadNonceParametersOk, Tls.ivLength],
    ivSize := fun _ _ => by simp [Tls.ivLength] }

theorem ctSpec0_no_fault : ∀ a, ¬ Tls.ProtectedRecordFault skipping noDecrypt ctSpec0 .must a := by
  intro a h
  cases h <;> simp_all [skipping, quiet, noDecrypt, ctSpec0, Tls.deprotectWith,
    Tls.ContentType.applicationData, Tls.ContentType.changeCipherSpec]

/-- Decode, the other way (`Tls.ProtectedRecordFault`): every valid encoding
of an application_data record with the fixed legacy version (which
Appendix D lets a receiver validate) that has no MUST fault, followed by
anything, is read back. -/
theorem protected_complete : ∀ (ctx : Tls.RecordCtx) (rc : Tls.ReadCrypto) (c : Tls.TLSCiphertext),
    c.opaqueType = Tls.ContentType.applicationData → c.legacyRecordVersion = Tls.Version.tls12 →
    (∀ a, ¬ Tls.ProtectedRecordFault ctx rc c .must a) →
    ∀ (b : Slice U8) (tail : List U8), wire(b.val) = Tls.tlsCiphertextG.enc c ++ wire(tail) →
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ cipher(b, v) = c ∧ r.at.val = b.length - tail.length ⦄ := by
  intro ctx rc c ht hv hf b tail hb
  have hlen : c.encryptedRecord.length ≤ 2 ^ 14 + 256 := by
    by_contra hc
    exact hf _ (.overflow ht (by omega))
  exact ciphertext_complete c ht hv hlen b tail hb

#rfc_acceptance protected_complete
  (witness := ⟨skipping, noDecrypt, ctSpec0, rfl, rfl, ctSpec0_no_fault, ctS, [], ct_enc0, trivial⟩)
  (mutant tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from :=
    fun rd => ok (.Err .Value, rd))
  (refutes := fun claim => by
    have h := claim skipping noDecrypt ctSpec0 rfl rfl ctSpec0_no_fault ctS [] ct_enc0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 5726678204386216228)

/-- An application_data record of at most 2^14 + 256 octets has no MUST fault for a receiver
that skips records that fail to deprotect, at read sequence 0, with a read side that never
decrypts. -/
theorem skipping_no_fault (c : Tls.TLSCiphertext) (ht : c.opaqueType = Tls.ContentType.applicationData)
    (hl : c.encryptedRecord.length ≤ 2 ^ 14 + 256) :
    ∀ a, ¬ Tls.ProtectedRecordFault skipping noDecrypt c .must a := by
  intro a h
  cases h <;> simp_all [skipping, quiet, noDecrypt, Tls.deprotectWith,
    Tls.ContentType.applicationData, Tls.ContentType.changeCipherSpec]
  omega

/-- The rule `Tls.ProtectedRecordFault` as far as a record reader can see it: the reader has
neither the connection state nor the read keys. For every valid `tlsCiphertextG` encoding
followed by anything: if the record is application_data with the fixed legacy version
(which Appendix D lets a receiver validate) and some connection state and read keys give it
no MUST fault, it is read back exactly; if every connection state and read keys give it a
MUST fault (an outer type other than application_data and change_cipher_spec, a
change_cipher_spec other than the single octet 0x01, or more than 2^14 + 256 octets), it is
refused. -/
theorem protected_rfc : ∀ (c : Tls.TLSCiphertext), Tls.tlsCiphertextG.syn c →
    ∀ (b : Slice U8) (tail : List U8), wire(b.val) = Tls.tlsCiphertextG.enc c ++ wire(tail) →
    tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ((c.opaqueType = Tls.ContentType.applicationData ∧
          c.legacyRecordVersion = Tls.Version.tls12 ∧
          ∃ ctx rc, ∀ a, ¬ Tls.ProtectedRecordFault ctx rc c .must a) →
        ∃ v, out = .Ok v ∧ cipher(b, v) = c ∧ r.at.val = b.length - tail.length) ∧
      ((∀ ctx rc, ∃ a, Tls.ProtectedRecordFault ctx rc c .must a) → ∃ e, out = .Err e) ⦄ := by
  intro c hs b tail hb
  by_cases hok : c.opaqueType = Tls.ContentType.applicationData ∧
      c.legacyRecordVersion = Tls.Version.tls12 ∧ c.encryptedRecord.length ≤ 2 ^ 14 + 256
  · obtain ⟨ht, hv, hl⟩ := hok
    refine WP.spec_mono (ciphertext_complete c ht hv hl b tail hb) ?_
    rintro ⟨out, r⟩ h
    rw [WP.uncurry'_pair] at h ⊢
    refine ⟨fun _ => h, fun hall => ?_⟩
    obtain ⟨a, ha⟩ := hall skipping noDecrypt
    exact absurd ha (skipping_no_fault c ht hl a)
  · have hbad : c.opaqueType ≠ Tls.ContentType.applicationData ∨
        c.legacyRecordVersion ≠ Tls.Version.tls12 ∨ 2 ^ 14 + 256 < c.encryptedRecord.length := by
      by_contra hc
      simp only [not_or, not_not, not_lt] at hc
      exact hok hc
    refine WP.spec_mono (ciphertext_refuses c hs b tail hb hbad) ?_
    rintro ⟨out, r⟩ h
    rw [WP.uncurry'_pair] at h ⊢
    refine ⟨fun ⟨ht, hv, ctx, rc, hf⟩ => ?_, fun _ => h⟩
    have hl : c.encryptedRecord.length ≤ 2 ^ 14 + 256 := by
      by_contra hc
      exact hf _ (.overflow ht (by omega))
    exact absurd ⟨ht, hv, hl⟩ hok

theorem ctBad_fault : ∀ (ctx : Tls.RecordCtx) (rc : Tls.ReadCrypto),
    ∃ a, Tls.ProtectedRecordFault ctx rc ctBad .must a :=
  fun _ _ => ⟨_, .outerType (by simp only [ctBad]; decide) (by simp only [ctBad]; decide)⟩

#rfc_acceptance protected_rfc
  (witness := ⟨ctSpec0, by simp [Tls.tlsCiphertextG, ctSpec0], ctS, [], ct_enc0, trivial⟩)
  (mutant tls.Ciphertext13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := anyCipher)
  (refutes := fun claim => by
    have h := claim ctBad (by simp [Tls.tlsCiphertextG, ctBad]) ctBadS [] ctBad_enc
    simp only [anyCipher, WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h.2 ctBad_fault
    simp at he)
  (pin := 3157081208392929902)

/-! ## Extension data and handshake bodies (`TlsBodies`, `TlsExtensions`) -/

/-- The spec's octets at a translated span of `b`. -/
local macro "spanOf(" b:term ", " s:term ")" : term =>
  `(wire((($b).val.drop ($s).start.val).take (($s).end.val - ($s).start.val)))

/-- Soundness from the start of a slice, with the relation spelled out. -/
local macro "decode_from " t:term : tactic => `(tactic| (
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound $t b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, hp, hr⟩ := h v hv
  first | exact ⟨x, hx, hr⟩ | exact ⟨x, hx, hp, hr⟩))

theorem nil_take (n : Nat) : wire(none0.val.take n) = [] := by simp [none0]

/-- One octet. -/
def oneS : Slice U8 := sl [0#u8] (by simp; scalar_tac)

/-! ### RFC 8446 section 4.2.2, `Cookie`: `opaque cookie<1..2^16-1>`. -/

def cookieS : Slice U8 := sl [0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem cookie_syn : Tls.cookieG.syn ([1] : Tls.Bytes) := by simp [Tls.cookieG, Tls.opaqueVec, Tls.Bound.Holds]

theorem cookie_enc : wire(cookieS.val) = Tls.cookieG.enc ([1] : Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [cookieS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem cookie_decode : ∀ (b : Slice U8),
    tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.cookieG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.cookie) = x ⦄ := by
  decode_from TlsBodies.cookie_sound

#rfc_acceptance cookie_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ cookie := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 17902532694605164170)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem cookie_complete : ∀ (x : Tls.Bytes), Tls.cookieG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.cookieG.enc x ++ wire(tail) →
    tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.cookie) = x) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.cookie_complete b x tail hx trivial hb

#rfc_acceptance cookie_complete
  (witness := ⟨([1] : Tls.Bytes), cookie_syn, cookieS, [], cookie_enc, trivial⟩)
  (mutant tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([1] : Tls.Bytes) cookie_syn cookieS [] cookie_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 1275795200394755750)

/-! ### RFC 8446 section 4.2.1, a ClientHello's `supported_versions`: `ProtocolVersion versions<2..254>`. -/

def supportedVersionsS : Slice U8 := sl [2#u8, 3#u8, 4#u8] (by simp; scalar_tac)

theorem supportedVersions_syn : Tls.supportedVersionsCH.syn ([0x0304] : List UInt16) := by simp [Tls.supportedVersionsCH, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem supportedVersions_enc : wire(supportedVersionsS.val) = Tls.supportedVersionsCH.enc ([0x0304] : List UInt16) ++ wire(([] : List U8)) := by
  simp only [supportedVersionsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem supportedVersions_decode : ∀ (b : Slice U8),
    tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.supportedVersionsCH.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.versions.span) = x.flatMap Tls.u16 ∧ v.versions.count.val = x.length ⦄ := by
  decode_from TlsBodies.supportedVersions_sound

#rfc_acceptance supportedVersions_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ versions := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 7634312300203576165)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem supportedVersions_complete : ∀ (x : List UInt16), Tls.supportedVersionsCH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.supportedVersionsCH.enc x ++ wire(tail) →
    tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.versions.span) = x.flatMap Tls.u16 ∧ v.versions.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.supportedVersions_complete b x tail hx trivial hb

#rfc_acceptance supportedVersions_complete
  (witness := ⟨([0x0304] : List UInt16), supportedVersions_syn, supportedVersionsS, [], supportedVersions_enc, trivial⟩)
  (mutant tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0x0304] : List UInt16) supportedVersions_syn supportedVersionsS [] supportedVersions_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 8587561391157166200)

/-! ### RFC 8446 section 4.2.3, `SignatureSchemeList`: `SignatureScheme supported_signature_algorithms<2..2^16-2>`. -/

def signatureSchemesS : Slice U8 := sl [0#u8, 2#u8, 4#u8, 3#u8] (by simp; scalar_tac)

theorem signatureSchemes_syn : Tls.signatureSchemeListG.syn ([0x0403] : List UInt16) := by simp [Tls.signatureSchemeListG, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem signatureSchemes_enc : wire(signatureSchemesS.val) = Tls.signatureSchemeListG.enc ([0x0403] : List UInt16) ++ wire(([] : List U8)) := by
  simp only [signatureSchemesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem signatureSchemes_decode : ∀ (b : Slice U8),
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.signatureSchemeListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length ⦄ := by
  decode_from TlsBodies.algorithms_sound

#rfc_acceptance signatureSchemes_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 4573670984018580617)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem signatureSchemes_complete : ∀ (x : List UInt16), Tls.signatureSchemeListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.signatureSchemeListG.enc x ++ wire(tail) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.algorithms_complete b x tail hx trivial hb

#rfc_acceptance signatureSchemes_complete
  (witness := ⟨([0x0403] : List UInt16), signatureSchemes_syn, signatureSchemesS, [], signatureSchemes_enc, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0x0403] : List UInt16) signatureSchemes_syn signatureSchemesS [] signatureSchemes_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 190764105947847034)

/-! ### RFC 8446 section 4.2.7, `NamedGroupList`: `NamedGroup named_group_list<2..2^16-1>`. -/

def namedGroupsS : Slice U8 := sl [0#u8, 2#u8, 0#u8, 29#u8] (by simp; scalar_tac)

theorem namedGroups_syn : Tls.namedGroupListG.syn ([0x001d] : List UInt16) := by simp [Tls.namedGroupListG, Tls.u16Vec, Tls.Bound.Holds, Tls.u16, Tls.be]

theorem namedGroups_enc : wire(namedGroupsS.val) = Tls.namedGroupListG.enc ([0x001d] : List UInt16) ++ wire(([] : List U8)) := by
  simp only [namedGroupsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem namedGroups_decode : ∀ (b : Slice U8),
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.namedGroupListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length ⦄ := by
  decode_from TlsBodies.namedGroups_sound

#rfc_acceptance namedGroups_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 7956522127653176390)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem namedGroups_complete : ∀ (x : List UInt16), Tls.namedGroupListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.namedGroupListG.enc x ++ wire(tail) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.algorithms.span) = x.flatMap Tls.u16 ∧ v.algorithms.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.namedGroups_complete b x tail hx trivial hb

#rfc_acceptance namedGroups_complete
  (witness := ⟨([0x001d] : List UInt16), namedGroups_syn, namedGroupsS, [], namedGroups_enc, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0x001d] : List UInt16) namedGroups_syn namedGroupsS [] namedGroups_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 5995447962132174363)

/-! ### RFC 7250 section 3, a client's certificate types: `CertificateType client_certificate_types<1..2^8-1>`. -/

def certificateTypesS : Slice U8 := sl [1#u8, 0#u8] (by simp; scalar_tac)

theorem certificateTypes_syn : Tls.certificateTypesG.syn ([0] : List UInt8) := by simp [Tls.certificateTypesG, Tls.u8Vec, Tls.Bound.Holds]

theorem certificateTypes_enc : wire(certificateTypesS.val) = Tls.certificateTypesG.enc ([0] : List UInt8) ++ wire(([] : List U8)) := by
  simp only [certificateTypesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateTypes_decode : ∀ (b : Slice U8),
    tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateTypesG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.types.span) = x.flatMap Tls.u8 ∧ v.types.count.val = x.length ⦄ := by
  decode_from TlsBodies.certificateTypes_sound

#rfc_acceptance certificateTypes_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ types := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 11452349988403231908)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateTypes_complete : ∀ (x : List UInt8), Tls.certificateTypesG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateTypesG.enc x ++ wire(tail) →
    tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.types.span) = x.flatMap Tls.u8 ∧ v.types.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.certificateTypes_complete b x tail hx trivial hb

#rfc_acceptance certificateTypes_complete
  (witness := ⟨([0] : List UInt8), certificateTypes_syn, certificateTypesS, [], certificateTypes_enc, trivial⟩)
  (mutant tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([0] : List UInt8) certificateTypes_syn certificateTypesS [] certificateTypes_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 9821317842516068)

/-! ### RFC 8446 section 4.2.9, `PskKeyExchangeModes`: `PskKeyExchangeMode ke_modes<1..255>`. -/

def pskModesS : Slice U8 := sl [1#u8, 1#u8] (by simp; scalar_tac)

theorem pskModes_syn : Tls.pskModesG.syn ([1] : List UInt8) := by simp [Tls.pskModesG, Tls.u8Vec, Tls.Bound.Holds]

theorem pskModes_enc : wire(pskModesS.val) = Tls.pskModesG.enc ([1] : List UInt8) ++ wire(([] : List U8)) := by
  simp only [pskModesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem pskModes_decode : ∀ (b : Slice U8),
    tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.pskModesG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.modes.span) = x.flatMap Tls.u8 ∧ v.modes.count.val = x.length ⦄ := by
  decode_from TlsBodies.pskModes_sound

#rfc_acceptance pskModes_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ modes := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 16536581503067211064)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem pskModes_complete : ∀ (x : List UInt8), Tls.pskModesG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.pskModesG.enc x ++ wire(tail) →
    tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.modes.span) = x.flatMap Tls.u8 ∧ v.modes.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.pskModes_complete b x tail hx trivial hb

#rfc_acceptance pskModes_complete
  (witness := ⟨([1] : List UInt8), pskModes_syn, pskModesS, [], pskModes_enc, trivial⟩)
  (mutant tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([1] : List UInt8) pskModes_syn pskModesS [] pskModes_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 14740842118667814560)

/-! ### RFC 7250 section 3, a server's certificate type: one `CertificateType`. -/

def certificateTypeS : Slice U8 := sl [2#u8] (by simp; scalar_tac)

theorem certificateType_syn : Tls.certificateTypeG.syn (2 : UInt8) := trivial

theorem certificateType_enc : wire(certificateTypeS.val) = Tls.certificateTypeG.enc (2 : UInt8) ++ wire(([] : List U8)) := by
  simp only [certificateTypeS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateType_decode : ∀ (b : Slice U8),
    tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateTypeG.Parses (wire(b.val.take r.at.val)) x ∧
        x.toNat = v.certificate_type.val ⦄ := by
  decode_from TlsBodies.selectedCertificateType_sound

#rfc_acceptance certificateType_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { certificate_type := 9#u8 }, { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim certificateTypeS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, hr⟩ := h _ rfl
    simp [certificateTypeS, sl_val, Tls.certificateTypeG, Tls.u8] at he
    subst he
    revert hr; decide)
  (pin := 15391121697704063579)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateType_complete : ∀ (x : UInt8), Tls.certificateTypeG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateTypeG.enc x ++ wire(tail) →
    tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.toNat = v.certificate_type.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.selectedCertificateType_complete b x tail hx trivial hb

#rfc_acceptance certificateType_complete
  (witness := ⟨(2 : UInt8), certificateType_syn, certificateTypeS, [], certificateType_enc, trivial⟩)
  (mutant tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (2 : UInt8) certificateType_syn certificateTypeS [] certificateType_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16648109709319027132)

/-! ### RFC 8446 section 4.6.3, `KeyUpdate`: `KeyUpdateRequest request_update`, update_not_requested(0) or update_requested(1); any other value is refused (illegal_parameter). -/

def keyUpdateS : Slice U8 := sl [0#u8] (by simp; scalar_tac)

theorem keyUpdate_syn : Tls.keyUpdateG.syn (0 : UInt8) := trivial

theorem keyUpdate_enc : wire(keyUpdateS.val) = Tls.keyUpdateG.enc (0 : UInt8) ++ wire(([] : List U8)) := by
  simp only [keyUpdateS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyUpdate_decode : ∀ (b : Slice U8),
    tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyUpdateG.Parses (wire(b.val.take r.at.val)) x ∧
        (x = Tls.KeyUpdateRequest.updateNotRequested ∨ x = Tls.KeyUpdateRequest.updateRequested) ∧ x.toNat = v.request_update.val ⦄ := by
  decode_from TlsBodies.keyUpdate_sound

#rfc_acceptance keyUpdate_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { request_update := 9#u8 }, { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim keyUpdateS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -, hr⟩ := h _ rfl
    simp [keyUpdateS, sl_val, Tls.keyUpdateG, Tls.u8] at he
    subst he
    revert hr; decide)
  (pin := 8235183556957716079)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyUpdate_complete : ∀ (x : UInt8), Tls.keyUpdateG.syn x → (x = Tls.KeyUpdateRequest.updateNotRequested ∨ x = Tls.KeyUpdateRequest.updateRequested) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyUpdateG.enc x ++ wire(tail) →
    tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.toNat = v.request_update.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.keyUpdate_complete b x tail hx hq hb

#rfc_acceptance keyUpdate_complete
  (witness := ⟨(0 : UInt8), keyUpdate_syn, (Or.inl rfl), keyUpdateS, [], keyUpdate_enc, trivial⟩)
  (mutant tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0 : UInt8) keyUpdate_syn (Or.inl rfl) keyUpdateS [] keyUpdate_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 14860599160883090820)

/-! ### RFC 8446 section 4.4.3, `CertificateVerify`: `SignatureScheme algorithm; opaque signature<0..2^16-1>`. -/

def certificateVerifyS : Slice U8 := sl [4#u8, 3#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem certificateVerify_syn : Tls.certificateVerifyG.syn ({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify) := by simp [Tls.certificateVerifyG, Tls.Bound.Holds]

theorem certificateVerify_enc : wire(certificateVerifyS.val) = Tls.certificateVerifyG.enc ({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify) ++ wire(([] : List U8)) := by
  simp only [certificateVerifyS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateVerify_decode : ∀ (b : Slice U8),
    tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateVerifyG.Parses (wire(b.val.take r.at.val)) x ∧
        x.algorithm.toNat = v.algorithm.val ∧ spanOf(b, v.signature) = x.signature ⦄ := by
  decode_from TlsBodies.certificateVerify_sound

#rfc_acceptance certificateVerify_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithm := 0#u16, signature := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 2963167558411483208)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateVerify_complete : ∀ (x : Tls.CertificateVerify), Tls.certificateVerifyG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateVerifyG.enc x ++ wire(tail) →
    tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.algorithm.toNat = v.algorithm.val ∧ spanOf(b, v.signature) = x.signature) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.certificateVerify_complete b x tail hx trivial hb

#rfc_acceptance certificateVerify_complete
  (witness := ⟨({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify), certificateVerify_syn, certificateVerifyS, [], certificateVerify_enc, trivial⟩)
  (mutant tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ algorithm := 0x0403, signature := [] } : Tls.CertificateVerify) certificateVerify_syn certificateVerifyS [] certificateVerify_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16429609791669341816)

/-! ### RFC 8446 section 4.2, `Extension`: `ExtensionType extension_type; opaque extension_data<0..2^16-1>`. -/

def extensionS : Slice U8 := sl [0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem extension_syn : Tls.extensionG.syn ({ etype := 0, data := [] } : Tls.Extension) := by simp [Tls.extensionG, Tls.Bound.Holds]

theorem extension_enc : wire(extensionS.val) = Tls.extensionG.enc ({ etype := 0, data := [] } : Tls.Extension) ++ wire(([] : List U8)) := by
  simp only [extensionS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem extension_decode : ∀ (b : Slice U8),
    tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.extensionG.Parses (wire(b.val.take r.at.val)) x ∧
        x.etype.toNat = v.kind.val ∧ spanOf(b, v.data) = x.data ⦄ := by
  decode_from TlsBodies.extension_sound

#rfc_acceptance extension_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ kind := 0#u16, data := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 4523798346244483557)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem extension_complete : ∀ (x : Tls.Extension), Tls.extensionG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.extensionG.enc x ++ wire(tail) →
    tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.etype.toNat = v.kind.val ∧ spanOf(b, v.data) = x.data) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.extension_complete b x tail hx trivial hb

#rfc_acceptance extension_complete
  (witness := ⟨({ etype := 0, data := [] } : Tls.Extension), extension_syn, extensionS, [], extension_enc, trivial⟩)
  (mutant tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ etype := 0, data := [] } : Tls.Extension) extension_syn extensionS [] extension_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 17173332099136964505)

/-! ### RFC 8446 section 4.2.8, `KeyShareEntry`: `NamedGroup group; opaque key_exchange<1..2^16-1>`. -/

def keyShareEntryS : Slice U8 := sl [0#u8, 29#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem keyShareEntry_syn : Tls.keyShareEntryG.syn ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) := by simp [Tls.keyShareEntryG, Tls.Bound.Holds]

theorem keyShareEntry_enc : wire(keyShareEntryS.val) = Tls.keyShareEntryG.enc ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) ++ wire(([] : List U8)) := by
  simp only [keyShareEntryS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareEntry_decode : ∀ (b : Slice U8),
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareEntryG.Parses (wire(b.val.take r.at.val)) x ∧
        x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange ⦄ := by
  decode_from TlsBodies.keyShare_sound

#rfc_acceptance keyShareEntry_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 9625601999126198946)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareEntry_complete : ∀ (x : Tls.KeyShareEntry), Tls.keyShareEntryG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareEntryG.enc x ++ wire(tail) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.keyShare_complete b x tail hx trivial hb

#rfc_acceptance keyShareEntry_complete
  (witness := ⟨({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry), keyShareEntry_syn, keyShareEntryS, [], keyShareEntry_enc, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) keyShareEntry_syn keyShareEntryS [] keyShareEntry_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 9222538720402762464)

/-! ### RFC 8446 section 4.2.8, a ServerHello's `key_share`: `KeyShareEntry server_share`. -/

def keyShareServerS : Slice U8 := sl [0#u8, 29#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem keyShareServer_syn : Tls.keyShareSH.syn ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) := by simp [Tls.keyShareSH, Tls.keyShareEntryG, Tls.Bound.Holds]

theorem keyShareServer_enc : wire(keyShareServerS.val) = Tls.keyShareSH.enc ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) ++ wire(([] : List U8)) := by
  simp only [keyShareServerS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareServer_decode : ∀ (b : Slice U8),
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareSH.Parses (wire(b.val.take r.at.val)) x ∧
        x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange ⦄ := by
  decode_from TlsBodies.keyShare_sound

#rfc_acceptance keyShareServer_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 17991992697690795286)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareServer_complete : ∀ (x : Tls.KeyShareEntry), Tls.keyShareSH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareSH.enc x ++ wire(tail) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.group.toNat = v.group.val ∧ spanOf(b, v.key_exchange) = x.keyExchange) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.keyShare_complete b x tail hx trivial hb

#rfc_acceptance keyShareServer_complete
  (witness := ⟨({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry), keyShareServer_syn, keyShareServerS, [], keyShareServer_enc, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ group := 0x001d, keyExchange := [1] } : Tls.KeyShareEntry) keyShareServer_syn keyShareServerS [] keyShareServer_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 3819390808891316697)

/-! ### RFC 8446 section 4.2.8, a ClientHello's `key_share`: `KeyShareEntry client_shares<0..2^16-1>`. -/

def keyShareClientS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem keyShareClient_syn : Tls.keyShareCH.syn ([] : List Tls.KeyShareEntry) := by simp [Tls.keyShareCH, Tls.listVec, Tls.Bound.Holds]

theorem keyShareClient_enc : wire(keyShareClientS.val) = Tls.keyShareCH.enc ([] : List Tls.KeyShareEntry) ++ wire(([] : List U8)) := by
  simp only [keyShareClientS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareClient_decode : ∀ (b : Slice U8),
    tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareCH.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.shares.span) = x.flatMap Tls.keyShareEntryG.enc ∧ v.shares.count.val = x.length ⦄ := by
  decode_from TlsBodies.keyShares_sound

#rfc_acceptance keyShareClient_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ shares := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 9433310992322221130)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareClient_complete : ∀ (x : List Tls.KeyShareEntry), Tls.keyShareCH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareCH.enc x ++ wire(tail) →
    tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.shares.span) = x.flatMap Tls.keyShareEntryG.enc ∧ v.shares.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.keyShares_complete b x tail hx trivial hb

#rfc_acceptance keyShareClient_complete
  (witness := ⟨([] : List Tls.KeyShareEntry), keyShareClient_syn, keyShareClientS, [], keyShareClient_enc, trivial⟩)
  (mutant tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.KeyShareEntry) keyShareClient_syn keyShareClientS [] keyShareClient_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 9759754052468523381)

/-! ### RFC 8446 section 4.2.5, `OIDFilter`: `opaque certificate_extension_oid<1..2^8-1>; opaque certificate_extension_values<0..2^16-1>`. -/

def oidFilterS : Slice U8 := sl [1#u8, 1#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem oidFilter_syn : Tls.oidFilterG.syn ({ oid := [1], values := [] } : Tls.OidFilter) := by simp [Tls.oidFilterG, Tls.Bound.Holds]

theorem oidFilter_enc : wire(oidFilterS.val) = Tls.oidFilterG.enc ({ oid := [1], values := [] } : Tls.OidFilter) ++ wire(([] : List U8)) := by
  simp only [oidFilterS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem oidFilter_decode : ∀ (b : Slice U8),
    tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.oidFilterG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.oid) = x.oid ∧ spanOf(b, v.values) = x.values ⦄ := by
  decode_from TlsBodies.oidFilter_sound

#rfc_acceptance oidFilter_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ oid := { start := 0#usize, «end» := 0#usize }, values := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 16948065894845686821)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem oidFilter_complete : ∀ (x : Tls.OidFilter), Tls.oidFilterG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.oidFilterG.enc x ++ wire(tail) →
    tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.oid) = x.oid ∧ spanOf(b, v.values) = x.values) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.oidFilter_complete b x tail hx trivial hb

#rfc_acceptance oidFilter_complete
  (witness := ⟨({ oid := [1], values := [] } : Tls.OidFilter), oidFilter_syn, oidFilterS, [], oidFilter_enc, trivial⟩)
  (mutant tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ oid := [1], values := [] } : Tls.OidFilter) oidFilter_syn oidFilterS [] oidFilter_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 15198880489513741976)

/-! ### RFC 8446 section 4.2.5, `OIDFilterExtension`: `OIDFilter filters<0..2^16-1>`. -/

def oidFiltersS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem oidFilters_syn : Tls.oidFiltersG.syn ([] : List Tls.OidFilter) := by simp [Tls.oidFiltersG, Tls.listVec, Tls.Bound.Holds]

theorem oidFilters_enc : wire(oidFiltersS.val) = Tls.oidFiltersG.enc ([] : List Tls.OidFilter) ++ wire(([] : List U8)) := by
  simp only [oidFiltersS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem oidFilters_decode : ∀ (b : Slice U8),
    tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.oidFiltersG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.filters.span) = x.flatMap Tls.oidFilterG.enc ∧ v.filters.count.val = x.length ⦄ := by
  decode_from TlsBodies.oidFilters_sound

#rfc_acceptance oidFilters_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ filters := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 1730036547912452830)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem oidFilters_complete : ∀ (x : List Tls.OidFilter), Tls.oidFiltersG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.oidFiltersG.enc x ++ wire(tail) →
    tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.filters.span) = x.flatMap Tls.oidFilterG.enc ∧ v.filters.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.oidFilters_complete b x tail hx trivial hb

#rfc_acceptance oidFilters_complete
  (witness := ⟨([] : List Tls.OidFilter), oidFilters_syn, oidFiltersS, [], oidFilters_enc, trivial⟩)
  (mutant tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.OidFilter) oidFilters_syn oidFiltersS [] oidFilters_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 1606718457561800478)

/-! ### RFC 8446 section 4.2.4, `CertificateAuthoritiesExtension`: `DistinguishedName authorities<3..2^16-1>`, each `opaque DistinguishedName<1..2^16-1>`. -/

def certificateAuthoritiesS : Slice U8 := sl [0#u8, 3#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem certificateAuthorities_syn : Tls.certificateAuthoritiesG.syn ([[1]] : List Tls.Bytes) := by simp [Tls.certificateAuthoritiesG, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem certificateAuthorities_enc : wire(certificateAuthoritiesS.val) = Tls.certificateAuthoritiesG.enc ([[1]] : List Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [certificateAuthoritiesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateAuthorities_decode : ∀ (b : Slice U8),
    tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateAuthoritiesG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.authorities.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.authorities.count.val = x.length ⦄ := by
  decode_from TlsBodies.certificateAuthorities_sound

#rfc_acceptance certificateAuthorities_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ authorities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 8534795177980627881)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateAuthorities_complete : ∀ (x : List Tls.Bytes), Tls.certificateAuthoritiesG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateAuthoritiesG.enc x ++ wire(tail) →
    tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.authorities.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.authorities.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.certificateAuthorities_complete b x tail hx trivial hb

#rfc_acceptance certificateAuthorities_complete
  (witness := ⟨([[1]] : List Tls.Bytes), certificateAuthorities_syn, certificateAuthoritiesS, [], certificateAuthorities_enc, trivial⟩)
  (mutant tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([[1]] : List Tls.Bytes) certificateAuthorities_syn certificateAuthoritiesS [] certificateAuthorities_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 8339686689727774354)

/-! ### RFC 7301 section 3.1, `ProtocolNameList`: `ProtocolName protocol_name_list<2..2^16-1>`, each `opaque ProtocolName<1..2^8-1>`. -/

def protocolNamesS : Slice U8 := sl [0#u8, 2#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem protocolNames_syn : Tls.protocolNameListG.syn ([[1]] : List Tls.Bytes) := by simp [Tls.protocolNameListG, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem protocolNames_enc : wire(protocolNamesS.val) = Tls.protocolNameListG.enc ([[1]] : List Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [protocolNamesS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem protocolNames_decode : ∀ (b : Slice U8),
    tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.protocolNameListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.protocols.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩).enc ∧ v.protocols.count.val = x.length ⦄ := by
  decode_from TlsBodies.protocolNames_sound

#rfc_acceptance protocolNames_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ protocols := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 12097146001055112264)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem protocolNames_complete : ∀ (x : List Tls.Bytes), Tls.protocolNameListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.protocolNameListG.enc x ++ wire(tail) →
    tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.protocols.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 8 - 1⟩).enc ∧ v.protocols.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.protocolNames_complete b x tail hx trivial hb

#rfc_acceptance protocolNames_complete
  (witness := ⟨([[1]] : List Tls.Bytes), protocolNames_syn, protocolNamesS, [], protocolNames_enc, trivial⟩)
  (mutant tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([[1]] : List Tls.Bytes) protocolNames_syn protocolNamesS [] protocolNames_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 1355041655591587395)

/-! ### RFC 6962 section 3.3, `SignedCertificateTimestampList`: `SerializedSCT sct_list<1..2^16-1>`, each `opaque SerializedSCT<1..2^16-1>`. -/

def sctsS : Slice U8 := sl [0#u8, 3#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem scts_syn : Tls.sctListG.syn ([[1]] : List Tls.Bytes) := by simp [Tls.sctListG, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth]

theorem scts_enc : wire(sctsS.val) = Tls.sctListG.enc ([[1]] : List Tls.Bytes) ++ wire(([] : List U8)) := by
  simp only [sctsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem scts_decode : ∀ (b : Slice U8),
    tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.sctListG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.timestamps.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.timestamps.count.val = x.length ⦄ := by
  decode_from TlsBodies.scts_sound

#rfc_acceptance scts_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ timestamps := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 11958830476554542944)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem scts_complete : ∀ (x : List Tls.Bytes), Tls.sctListG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.sctListG.enc x ++ wire(tail) →
    tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.timestamps.span) = x.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧ v.timestamps.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.scts_complete b x tail hx trivial hb

#rfc_acceptance scts_complete
  (witness := ⟨([[1]] : List Tls.Bytes), scts_syn, sctsS, [], scts_enc, trivial⟩)
  (mutant tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([[1]] : List Tls.Bytes) scts_syn sctsS [] scts_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 222802282257855909)

/-! ### RFC 8446 section 4.2.11, `PskIdentity`: `opaque identity<1..2^16-1>; uint32 obfuscated_ticket_age`. -/

def pskIdentityS : Slice U8 := sl [0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem pskIdentity_syn : Tls.pskIdentityG.syn ({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity) := by simp [Tls.pskIdentityG, Tls.Bound.Holds]

theorem pskIdentity_enc : wire(pskIdentityS.val) = Tls.pskIdentityG.enc ({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity) ++ wire(([] : List U8)) := by
  simp only [pskIdentityS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem pskIdentity_decode : ∀ (b : Slice U8),
    tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.pskIdentityG.Parses (wire(b.val.take r.at.val)) x ∧
        spanOf(b, v.identity) = x.identity ∧ x.obfuscatedTicketAge.toNat = v.obfuscated_ticket_age.val ⦄ := by
  decode_from TlsBodies.pskIdentity_sound

#rfc_acceptance pskIdentity_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := { start := 0#usize, «end» := 0#usize }, obfuscated_ticket_age := 0#u32 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 1451908592247583134)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem pskIdentity_complete : ∀ (x : Tls.PskIdentity), Tls.pskIdentityG.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.pskIdentityG.enc x ++ wire(tail) →
    tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.identity) = x.identity ∧ x.obfuscatedTicketAge.toNat = v.obfuscated_ticket_age.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsBodies.pskIdentity_complete b x tail hx trivial hb

#rfc_acceptance pskIdentity_complete
  (witness := ⟨({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity), pskIdentity_syn, pskIdentityS, [], pskIdentity_enc, trivial⟩)
  (mutant tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ identity := [1], obfuscatedTicketAge := 0 } : Tls.PskIdentity) pskIdentity_syn pskIdentityS [] pskIdentity_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 1007382449119674551)

/-! ### RFC 8446 section 4.2.11, `OfferedPsks`: `PskIdentity identities<7..2^16-1>; PskBinderEntry binders<33..2^16-1>`, a binder for each identity. -/

def offeredPsksS : Slice U8 := sl [0#u8, 7#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 33#u8, 32#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem offeredPsks_syn : Tls.offeredPsksG.syn ({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks) := by simp [Tls.offeredPsksG, Tls.identitiesG, Tls.bindersG, Tls.listVec, Tls.pskIdentityG, Tls.opaqueVec, Tls.Bound.Holds, Tls.vec, Tls.be, Tls.lenWidth, Tls.u32]

theorem offeredPsks_enc : wire(offeredPsksS.val) = Tls.offeredPsksG.enc ({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks) ++ wire(([] : List U8)) := by
  simp only [offeredPsksS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem offeredPsks_decode : ∀ (b : Slice U8),
    tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.offeredPsksG.Parses (wire(b.val.take r.at.val)) x ∧
        x.identities.length = x.binders.length ∧ (spanOf(b, v.identities.span) = x.identities.flatMap Tls.pskIdentityG.enc ∧ v.identities.count.val = x.identities.length) ∧ (spanOf(b, v.binders.span) = x.binders.flatMap (Tls.opaqueVec ⟨32, 255⟩).enc ∧ v.binders.count.val = x.binders.length) ⦄ := by
  decode_from TlsBodies.offeredPsks_sound

#rfc_acceptance offeredPsks_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, binders := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 2773097631133887279)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem offeredPsks_complete : ∀ (x : Tls.OfferedPsks), Tls.offeredPsksG.syn x → x.identities.length = x.binders.length → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.offeredPsksG.enc x ++ wire(tail) →
    tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ ((spanOf(b, v.identities.span) = x.identities.flatMap Tls.pskIdentityG.enc ∧ v.identities.count.val = x.identities.length) ∧ (spanOf(b, v.binders.span) = x.binders.flatMap (Tls.opaqueVec ⟨32, 255⟩).enc ∧ v.binders.count.val = x.binders.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.offeredPsks_complete b x tail hx hq hb

#rfc_acceptance offeredPsks_complete
  (witness := ⟨({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks), offeredPsks_syn, (rfl), offeredPsksS, [], offeredPsks_enc, trivial⟩)
  (mutant tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ identities := [{ identity := [1], obfuscatedTicketAge := 0 }], binders := [List.replicate 32 0] } : Tls.OfferedPsks) offeredPsks_syn (rfl) offeredPsksS [] offeredPsks_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16936778086276391595)

/-! ### RFC 6066 section 3, `ServerName`: `NameType name_type; select (name_type) { case host_name: HostName; }`, `opaque HostName<1..2^16-1>`; the reader takes host_name (0), the one type RFC 6066 defines. -/

def serverNameS : Slice U8 := sl [0#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem serverName_syn : Tls.serverNameG.syn ({ nameType := 0, «name» := [1] } : Tls.ServerName) := by simp [Tls.serverNameG, Tls.Bound.Holds, Tls.hostNameType]

theorem serverName_enc : wire(serverNameS.val) = Tls.serverNameG.enc ({ nameType := 0, «name» := [1] } : Tls.ServerName) ++ wire(([] : List U8)) := by
  simp only [serverNameS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem serverName_decode : ∀ (b : Slice U8),
    tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.serverNameG.Parses (wire(b.val.take r.at.val)) x ∧
        x.nameType = Tls.hostNameType ∧ spanOf(b, (match v with | .HostName h => h.name)) = x.name ⦄ := by
  decode_from TlsBodies.serverName_sound

#rfc_acceptance serverName_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (.HostName { «name» := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2)
  (pin := 11035894512906694108)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem serverName_complete : ∀ (x : Tls.ServerName), Tls.serverNameG.syn x → x.nameType = Tls.hostNameType → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverNameG.enc x ++ wire(tail) →
    tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, (match v with | .HostName h => h.name)) = x.name) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.serverName_complete b x tail hx hq hb

#rfc_acceptance serverName_complete
  (witness := ⟨({ nameType := 0, «name» := [1] } : Tls.ServerName), serverName_syn, (rfl), serverNameS, [], serverName_enc, trivial⟩)
  (mutant tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ nameType := 0, «name» := [1] } : Tls.ServerName) serverName_syn (rfl) serverNameS [] serverName_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 4615167272127454041)

/-! ### RFC 6066 section 3, `ServerNameList`: `ServerName server_name_list<1..2^16-1>`; RFC 6066 forbids two names of one type and defines one type, so the reader takes exactly one host_name. -/

def serverNameListS : Slice U8 := sl [0#u8, 4#u8, 0#u8, 0#u8, 1#u8, 1#u8] (by simp; scalar_tac)

theorem serverNameList_syn : Tls.serverNameListG.syn ([{ nameType := 0, «name» := [1] }] : List Tls.ServerName) := by simp [Tls.serverNameListG, Tls.listVec, Tls.serverNameG, Tls.Bound.Holds, Tls.hostNameType, Tls.u8, Tls.vec, Tls.be, Tls.lenWidth]

theorem serverNameList_enc : wire(serverNameListS.val) = Tls.serverNameListG.enc ([{ nameType := 0, «name» := [1] }] : List Tls.ServerName) ++ wire(([] : List U8)) := by
  simp only [serverNameListS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem serverNameList_decode : ∀ (b : Slice U8),
    tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.serverNameListG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.length = 1 ∧ ∀ n ∈ x, n.nameType = Tls.hostNameType) ∧ spanOf(b, v.names.span) = x.flatMap Tls.serverNameG.enc ∧ v.names.count.val = x.length ⦄ := by
  decode_from TlsBodies.serverNames_sound

#rfc_acceptance serverNameList_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ names := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 13673668209896220794)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem serverNameList_complete : ∀ (x : List Tls.ServerName), Tls.serverNameListG.syn x → (x.length = 1 ∧ ∀ n ∈ x, n.nameType = Tls.hostNameType) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverNameListG.enc x ++ wire(tail) →
    tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.names.span) = x.flatMap Tls.serverNameG.enc ∧ v.names.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsBodies.serverNames_complete b x tail hx hq hb

#rfc_acceptance serverNameList_complete
  (witness := ⟨([{ nameType := 0, «name» := [1] }] : List Tls.ServerName), serverNameList_syn, (⟨rfl, by simp [Tls.hostNameType]⟩), serverNameListS, [], serverNameList_enc, trivial⟩)
  (mutant tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([{ nameType := 0, «name» := [1] }] : List Tls.ServerName) serverNameList_syn (⟨rfl, by simp [Tls.hostNameType]⟩) serverNameListS [] serverNameList_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 856125951370653399)

/-! ### RFC 8446 section 4.2, an extension block `Extension extensions<0..2^16-1>`, with no extension type twice (`Tls.NoDupExts`). -/

def extensionsS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem extensions_syn : (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).syn ([] : List Tls.Extension) := by simp [Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem extensions_enc : wire(extensionsS.val) = (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc ([] : List Tls.Extension) ++ wire(([] : List U8)) := by
  simp only [extensionsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem extensions_decode : ∀ (b : Slice U8),
    tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x ∧ spanOf(b, v.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.entries.count.val = x.length ⦄ := by
  decode_from TlsExtensions.extensions_sound

#rfc_acceptance extensions_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 880829725638272354)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem extensions_complete : ∀ (x : List Tls.Extension), (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).syn x → Tls.NoDupExts x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).enc x ++ wire(tail) →
    tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.entries.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsExtensions.extensions_complete b x tail hx hq hb

#rfc_acceptance extensions_complete
  (witness := ⟨([] : List Tls.Extension), extensions_syn, (by simp [Tls.NoDupExts]), extensionsS, [], extensions_enc, trivial⟩)
  (mutant tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.Extension) extensions_syn (by simp [Tls.NoDupExts]) extensionsS [] extensions_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16232734515159840508)

/-! ### RFC 8446 section 4.2.6, `PostHandshakeAuth`: `struct {}`. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem postHandshakeAuth_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.postHandshakeAuthG.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance postHandshakeAuth_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.postHandshakeAuthG] at he)
  (pin := 3548429953773192673)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem postHandshakeAuth_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.postHandshakeAuthG.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance postHandshakeAuth_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.postHandshakeAuthG], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.postHandshakeAuthG])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 2218943712865217530)

/-! ### RFC 8446 section 4.5, `EndOfEarlyData`: `struct {}`. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem endOfEarlyData_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.endOfEarlyDataG.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance endOfEarlyData_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.endOfEarlyDataG] at he)
  (pin := 14640168024964630808)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem endOfEarlyData_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.endOfEarlyDataG.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance endOfEarlyData_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.endOfEarlyDataG], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.endOfEarlyDataG])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 17928225970364660744)

/-! ### RFC 8446 section 4.2.10, `early_data` in a ClientHello or EncryptedExtensions: `struct {} Empty`. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem earlyDataEmpty_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.earlyDataEmpty.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance earlyDataEmpty_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.earlyDataEmpty] at he)
  (pin := 3169439783958849991)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem earlyDataEmpty_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.earlyDataEmpty.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance earlyDataEmpty_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.earlyDataEmpty], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.earlyDataEmpty])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 10545901163875775364)

/-! ### RFC 6066 section 3, a server's `server_name`: empty extension data. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem serverNameEE_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.serverNameEE.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance serverNameEE_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.serverNameEE] at he)
  (pin := 7170617086218954720)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem serverNameEE_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverNameEE.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance serverNameEE_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.serverNameEE], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.serverNameEE])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 15785931047556146331)

/-! ### RFC 8446 section 4.4.2.1, `status_request` in a CertificateRequest: empty extension data. -/

/-- Decode: `EmptyExtension` reads nothing, which is the encoding of `struct {}`. -/
theorem statusRequestCR_decode : ∀ (b : Slice U8),
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.statusRequestCR.Parses (wire(b.val.take r.at.val)) () ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsBodies.empty_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, hx, -⟩ := h v hv
  exact hx

#rfc_acceptance statusRequestCR_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (), { rd with «at» := 1#usize }))
  (refutes := fun claim => by
    have h := claim oneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have he := (h () trivial).2
    simp [oneS, Tls.emptyG, Tls.statusRequestCR] at he)
  (pin := 1458758695345307741)

/-- Decode, the other way: the encoding of `struct {}`, followed by
anything, is read. -/
theorem statusRequestCR_complete : ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.statusRequestCR.enc () ++ wire(tail) →
    tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ r.at.val = b.length - tail.length ⦄ := by
  intro b tail hb
  refine WP.spec_mono (TlsWireRead.top_complete TlsBodies.empty_complete b () tail trivial trivial hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, -, hr⟩ := h
  exact ⟨v, hv, hr⟩

#rfc_acceptance statusRequestCR_complete
  (witness := ⟨none0, [], by simp [none0, Tls.emptyG, Tls.statusRequestCR], trivial⟩)
  (mutant tls.EmptyExtension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 [] (by simp [none0, Tls.emptyG, Tls.statusRequestCR])
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16830293157983909581)

/-! ### RFC 8446 section 4.3.1, `EncryptedExtensions`: `Extension extensions<0..2^16-1>`, no type twice. -/

def encryptedExtensionsS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem encryptedExtensions_syn : Tls.encryptedExtensionsG.syn ([] : List Tls.Extension) := by simp [Tls.encryptedExtensionsG, Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem encryptedExtensions_enc : wire(encryptedExtensionsS.val) = Tls.encryptedExtensionsG.enc ([] : List Tls.Extension) ++ wire(([] : List U8)) := by
  simp only [encryptedExtensionsS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem encryptedExtensions_decode : ∀ (b : Slice U8),
    tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.encryptedExtensionsG.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x ∧ spanOf(b, v.extensions.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.length ⦄ := by
  decode_from TlsMessages.encryptedExtensions_sound

#rfc_acceptance encryptedExtensions_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he)
  (pin := 15996688704747614447)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem encryptedExtensions_complete : ∀ (x : List Tls.Extension), Tls.encryptedExtensionsG.syn x → Tls.NoDupExts x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.encryptedExtensionsG.enc x ++ wire(tail) →
    tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.extensions.entries.span) = x.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.length) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.encryptedExtensions_complete b x tail hx hq hb

#rfc_acceptance encryptedExtensions_complete
  (witness := ⟨([] : List Tls.Extension), encryptedExtensions_syn, (by simp [Tls.NoDupExts]), encryptedExtensionsS, [], encryptedExtensions_enc, trivial⟩)
  (mutant tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ([] : List Tls.Extension) encryptedExtensions_syn (by simp [Tls.NoDupExts]) encryptedExtensionsS [] encryptedExtensions_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13767290746407254662)

/-! ### RFC 8446 section 4.4.2, `CertificateEntry`: `opaque cert_data<1..2^24-1>; Extension extensions<0..2^16-1>`. -/

def certificateEntryS : Slice U8 := sl [0#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem certificateEntry_syn : Tls.certificateEntryG.syn ({ certData := [1], extensions := [] } : Tls.CertificateEntry) := by simp [Tls.certificateEntryG, Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem certificateEntry_enc : wire(certificateEntryS.val) = Tls.certificateEntryG.enc ({ certData := [1], extensions := [] } : Tls.CertificateEntry) ++ wire(([] : List U8)) := by
  simp only [certificateEntryS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateEntry_decode : ∀ (b : Slice U8),
    tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateEntryG.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x.extensions ∧ spanOf(b, v.certificate) = x.certData ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length) ⦄ := by
  decode_from TlsMessages.certificateEntry_sound

#rfc_acceptance certificateEntry_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ certificate := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 17530895071569090055)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateEntry_complete : ∀ (x : Tls.CertificateEntry), Tls.certificateEntryG.syn x → Tls.NoDupExts x.extensions → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateEntryG.enc x ++ wire(tail) →
    tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.certificate) = x.certData ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.certificateEntry_complete b x tail hx hq hb

#rfc_acceptance certificateEntry_complete
  (witness := ⟨({ certData := [1], extensions := [] } : Tls.CertificateEntry), certificateEntry_syn, (by simp [Tls.NoDupExts]), certificateEntryS, [], certificateEntry_enc, trivial⟩)
  (mutant tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ certData := [1], extensions := [] } : Tls.CertificateEntry) certificateEntry_syn (by simp [Tls.NoDupExts]) certificateEntryS [] certificateEntry_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16366247542064246011)

/-! ### RFC 8446 section 4.4.2, `Certificate`: `opaque certificate_request_context<0..2^8-1>; CertificateEntry certificate_list<0..2^24-1>`. -/

def certificateS : Slice U8 := sl [0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem certificate_syn : Tls.certificateG.syn ({ context := [], certificateList := [] } : Tls.Certificate) := by simp [Tls.certificateG, Tls.listVec, Tls.Bound.Holds]

theorem certificate_enc : wire(certificateS.val) = Tls.certificateG.enc ({ context := [], certificateList := [] } : Tls.Certificate) ++ wire(([] : List U8)) := by
  simp only [certificateS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificate_decode : ∀ (b : Slice U8),
    tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateG.Parses (wire(b.val.take r.at.val)) x ∧
        (∀ e ∈ x.certificateList, Tls.NoDupExts e.extensions) ∧ spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.certificates.span) = x.certificateList.flatMap Tls.certificateEntryG.enc ∧ v.certificates.count.val = x.certificateList.length) ⦄ := by
  decode_from TlsMessages.certificate_sound

#rfc_acceptance certificate_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, certificates := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 2987695702243797958)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificate_complete : ∀ (x : Tls.Certificate), Tls.certificateG.syn x → (∀ e ∈ x.certificateList, Tls.NoDupExts e.extensions) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateG.enc x ++ wire(tail) →
    tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.certificates.span) = x.certificateList.flatMap Tls.certificateEntryG.enc ∧ v.certificates.count.val = x.certificateList.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.certificate_complete b x tail hx hq hb

#rfc_acceptance certificate_complete
  (witness := ⟨({ context := [], certificateList := [] } : Tls.Certificate), certificate_syn, (by simp), certificateS, [], certificate_enc, trivial⟩)
  (mutant tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ context := [], certificateList := [] } : Tls.Certificate) certificate_syn (by simp) certificateS [] certificate_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 13046177312499375987)

/-! ### RFC 8446 section 4.3.2, `CertificateRequest`: `opaque certificate_request_context<0..2^8-1>; Extension extensions<2..2^16-1>`. -/

def certificateRequestS : Slice U8 := sl [0#u8, 0#u8, 8#u8, 0#u8, 13#u8, 0#u8, 4#u8, 0#u8, 2#u8, 4#u8, 3#u8] (by simp; scalar_tac)

theorem certificateRequest_syn : Tls.certificateRequestG.syn ({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest) := by simp [Tls.certificateRequestG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]

theorem certificateRequest_enc : wire(certificateRequestS.val) = Tls.certificateRequestG.enc ({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest) ++ wire(([] : List U8)) := by
  simp only [certificateRequestS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem certificateRequest_decode : ∀ (b : Slice U8),
    tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.certificateRequestG.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.NoDupExts x.extensions ∧ spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length) ⦄ := by
  decode_from TlsMessages.certificateRequest_sound

#rfc_acceptance certificateRequest_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1)
  (pin := 6602784704046346025)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem certificateRequest_complete : ∀ (x : Tls.CertificateRequest), Tls.certificateRequestG.syn x → Tls.NoDupExts x.extensions → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.certificateRequestG.enc x ++ wire(tail) →
    tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (spanOf(b, v.request_context) = x.context ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsMessages.certificateRequest_complete b x tail hx hq hb

#rfc_acceptance certificateRequest_complete
  (witness := ⟨({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest), certificateRequest_syn, (by simp [Tls.NoDupExts]), certificateRequestS, [], certificateRequest_enc, trivial⟩)
  (mutant tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ context := [], extensions := [{ etype := 13, data := [0, 2, 4, 3] }] } : Tls.CertificateRequest) certificateRequest_syn (by simp [Tls.NoDupExts]) certificateRequestS [] certificateRequest_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16274291620390782040)

/-! ### RFC 8446 section 4.1.2, `ClientHello`, as a TLS 1.3 reader takes it: legacy_version 0x0303, the null compression method alone, and an extension block of at least 8 octets with no type twice. -/

def clientHelloS : Slice U8 := sl [3#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 19#u8, 1#u8, 1#u8, 0#u8, 0#u8, 11#u8, 0#u8, 43#u8, 0#u8, 3#u8, 2#u8, 3#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem clientHello_syn : Tls.clientHelloG.syn ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello) := by simp [Tls.clientHelloG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]

theorem clientHello_enc : wire(clientHelloS.val) = Tls.clientHelloG.enc ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello) ++ wire(([] : List U8)) := by
  simp only [clientHelloS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem clientHello_decode : ∀ (b : Slice U8),
    tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.clientHelloG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethods = [0] ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 8 ≤ (es.flatMap Tls.extensionG.enc).length) ∧ x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id) = x.legacySessionId ∧ (spanOf(b, v.cipher_suites.span) = x.cipherSuites.flatMap Tls.u16 ∧ v.cipher_suites.count.val = x.cipherSuites.length) ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length) ⦄ := by
  decode_from TlsHellos.clientHello_sound

#rfc_acceptance clientHello_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id := { start := 0#usize, «end» := 0#usize }, cipher_suites := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, compression_length := 0#u8, compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2)
  (pin := 9322553479702086310)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem clientHello_complete : ∀ (x : Tls.ClientHello), Tls.clientHelloG.syn x → (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethods = [0] ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 8 ≤ (es.flatMap Tls.extensionG.enc).length) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.clientHelloG.enc x ++ wire(tail) →
    tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id) = x.legacySessionId ∧ (spanOf(b, v.cipher_suites.span) = x.cipherSuites.flatMap Tls.u16 ∧ v.cipher_suites.count.val = x.cipherSuites.length) ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsHellos.clientHello_complete b x tail hx hq hb

#rfc_acceptance clientHello_complete
  (witness := ⟨({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello), clientHello_syn, (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩), clientHelloS, [], clientHello_enc, trivial⟩)
  (mutant tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionId := [], cipherSuites := [0x1301], legacyCompressionMethods := [0], extensions := some [{ etype := 43, data := [2, 3, 4] }, { etype := 0, data := [] }] } : Tls.ClientHello) clientHello_syn (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩) clientHelloS [] clientHello_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 2783485134499071704)

/-! ### RFC 8446 section 4.1.3, `ServerHello`, as a TLS 1.3 reader takes it: legacy_version 0x0303, legacy_compression_method 0, and an extension block of at least 6 octets with no type twice. -/

def serverHelloS : Slice U8 := sl [3#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 19#u8, 1#u8, 0#u8, 0#u8, 10#u8, 0#u8, 43#u8, 0#u8, 2#u8, 3#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem serverHello_syn : Tls.serverHelloG.syn ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello) := by simp [Tls.serverHelloG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]

theorem serverHello_enc : wire(serverHelloS.val) = Tls.serverHelloG.enc ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello) ++ wire(([] : List U8)) := by
  simp only [serverHelloS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem serverHello_decode : ∀ (b : Slice U8),
    tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.serverHelloG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethod = 0 ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 6 ≤ (es.flatMap Tls.extensionG.enc).length) ∧ x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id_echo) = x.legacySessionIdEcho ∧ x.cipherSuite.toNat = v.cipher_suite.val ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length) ⦄ := by
  decode_from TlsHellos.serverHello_sound

#rfc_acceptance serverHello_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id_echo := { start := 0#usize, «end» := 0#usize }, cipher_suite := 0#u16, legacy_compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2)
  (pin := 11214135819569892496)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem serverHello_complete : ∀ (x : Tls.ServerHello), Tls.serverHelloG.syn x → (x.legacyVersion = Tls.Version.tls12 ∧ x.legacyCompressionMethod = 0 ∧ ∃ es, x.extensions = some es ∧ Tls.NoDupExts es ∧ 6 ≤ (es.flatMap Tls.extensionG.enc).length) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.serverHelloG.enc x ++ wire(tail) →
    tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.legacyVersion.toNat = v.legacy_version.val ∧ x.random = wire(v.random.val) ∧ spanOf(b, v.legacy_session_id_echo) = x.legacySessionIdEcho ∧ x.cipherSuite.toNat = v.cipher_suite.val ∧ ∃ es, x.extensions = some es ∧ (spanOf(b, v.extensions.entries.span) = es.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = es.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsHellos.serverHello_complete b x tail hx hq hb

#rfc_acceptance serverHello_complete
  (witness := ⟨({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello), serverHello_syn, (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩), serverHelloS, [], serverHello_enc, trivial⟩)
  (mutant tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ legacyVersion := 0x0303, random := List.replicate 32 0, legacySessionIdEcho := [], cipherSuite := 0x1301, legacyCompressionMethod := 0, extensions := some [{ etype := 43, data := [3, 4] }, { etype := 0, data := [] }] } : Tls.ServerHello) serverHello_syn (⟨rfl, rfl, _, rfl, by simp [Tls.NoDupExts], by decide⟩) serverHelloS [] serverHello_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 8105349040835941114)

/-! ### RFC 8446 section 4.6.1, `NewSessionTicket`: `uint32 ticket_lifetime; uint32 ticket_age_add; opaque ticket_nonce<0..255>; opaque ticket<1..2^16-1>; Extension extensions<0..2^16-2>`, a lifetime of at most 604800 seconds ("Servers MUST NOT use any value greater than 604800 seconds"). -/

def newSessionTicketS : Slice U8 := sl [0#u8, 0#u8, 14#u8, 16#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 1#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem newSessionTicket_syn : Tls.newSessionTicketG.syn ({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket) := by simp [Tls.newSessionTicketG, Tls.extsG, Tls.listVec, Tls.Bound.Holds]

theorem newSessionTicket_enc : wire(newSessionTicketS.val) = Tls.newSessionTicketG.enc ({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket) ++ wire(([] : List U8)) := by
  simp only [newSessionTicketS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem newSessionTicket_decode : ∀ (b : Slice U8),
    tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.newSessionTicketG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.ticketLifetime.toNat ≤ 604800 ∧ Tls.NoDupExts x.extensions) ∧ x.ticketLifetime.toNat = v.lifetime.val ∧ x.ticketAgeAdd.toNat = v.age_add.val ∧ spanOf(b, v.nonce) = x.ticketNonce ∧ spanOf(b, v.ticket) = x.ticket ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length) ⦄ := by
  decode_from TlsHellos.ticket_sound

#rfc_acceptance newSessionTicket_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ lifetime := 0#u32, age_add := 0#u32, nonce := { start := 0#usize, «end» := 0#usize }, ticket := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).2)
  (pin := 4567039696298606405)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem newSessionTicket_complete : ∀ (x : Tls.NewSessionTicket), Tls.newSessionTicketG.syn x → (x.ticketLifetime.toNat ≤ 604800 ∧ Tls.NoDupExts x.extensions) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.newSessionTicketG.enc x ++ wire(tail) →
    tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.ticketLifetime.toNat = v.lifetime.val ∧ x.ticketAgeAdd.toNat = v.age_add.val ∧ spanOf(b, v.nonce) = x.ticketNonce ∧ spanOf(b, v.ticket) = x.ticket ∧ (spanOf(b, v.extensions.entries.span) = x.extensions.flatMap Tls.extensionG.enc ∧ v.extensions.entries.count.val = x.extensions.length)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsHellos.ticket_complete b x tail hx hq hb

#rfc_acceptance newSessionTicket_complete
  (witness := ⟨({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket), newSessionTicket_syn, (⟨by decide, by simp [Tls.NoDupExts]⟩), newSessionTicketS, [], newSessionTicket_enc, trivial⟩)
  (mutant tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ ticketLifetime := 3600, ticketAgeAdd := 0, ticketNonce := [], ticket := [1], extensions := [] } : Tls.NewSessionTicket) newSessionTicket_syn (⟨by decide, by simp [Tls.NoDupExts]⟩) newSessionTicketS [] newSessionTicket_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 141473413530702051)

/-! ### RFC 8446 section 4.2.8, a HelloRetryRequest’s `key_share`: `NamedGroup selected_group`. -/

def keyShareRetryS : Slice U8 := sl [0#u8, 29#u8] (by simp; scalar_tac)

theorem keyShareRetry_syn : Tls.keyShareHRR.syn (0x001d : UInt16) := trivial

theorem keyShareRetry_enc : wire(keyShareRetryS.val) = Tls.keyShareHRR.enc (0x001d : UInt16) ++ wire(([] : List U8)) := by
  simp only [keyShareRetryS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem keyShareRetry_decode : ∀ (b : Slice U8),
    tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.keyShareHRR.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.u16 x = wire(v.selected_group.val) ⦄ := by
  decode_from TlsFixed.retryKeyShare_sound

#rfc_acceptance keyShareRetry_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ selected_group := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.keyShareHRR, Tls.u16G, Tls.u16, TlsWireRead.be_length]))
  (pin := 11245864738110586215)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem keyShareRetry_complete : ∀ (x : UInt16), Tls.keyShareHRR.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.keyShareHRR.enc x ++ wire(tail) →
    tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u16 x = wire(v.selected_group.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsFixed.retryKeyShare_complete b x tail hx trivial hb

#rfc_acceptance keyShareRetry_complete
  (witness := ⟨(0x001d : UInt16), keyShareRetry_syn, keyShareRetryS, [], keyShareRetry_enc, trivial⟩)
  (mutant tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0x001d : UInt16) keyShareRetry_syn keyShareRetryS [] keyShareRetry_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 6140282984506863480)

/-! ### RFC 8446 section 4.2.11, a ServerHello’s `pre_shared_key`: `uint16 selected_identity`. -/

def preSharedKeyServerS : Slice U8 := sl [0#u8, 0#u8] (by simp; scalar_tac)

theorem preSharedKeyServer_syn : Tls.preSharedKeySH.syn (0 : UInt16) := trivial

theorem preSharedKeyServer_enc : wire(preSharedKeyServerS.val) = Tls.preSharedKeySH.enc (0 : UInt16) ++ wire(([] : List U8)) := by
  simp only [preSharedKeyServerS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem preSharedKeyServer_decode : ∀ (b : Slice U8),
    tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.preSharedKeySH.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.u16 x = wire(v.identity.val) ⦄ := by
  decode_from TlsFixed.selectedPsk_sound

#rfc_acceptance preSharedKeyServer_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.preSharedKeySH, Tls.u16G, Tls.u16, TlsWireRead.be_length]))
  (pin := 13441651290969668886)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem preSharedKeyServer_complete : ∀ (x : UInt16), Tls.preSharedKeySH.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.preSharedKeySH.enc x ++ wire(tail) →
    tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u16 x = wire(v.identity.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsFixed.selectedPsk_complete b x tail hx trivial hb

#rfc_acceptance preSharedKeyServer_complete
  (witness := ⟨(0 : UInt16), preSharedKeyServer_syn, preSharedKeyServerS, [], preSharedKeyServer_enc, trivial⟩)
  (mutant tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0 : UInt16) preSharedKeyServer_syn preSharedKeyServerS [] preSharedKeyServer_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 16482665600441739687)

/-! ### RFC 8446 section 4.2.10, a NewSessionTicket’s `early_data`: `uint32 max_early_data_size`. -/

def earlyDataTicketS : Slice U8 := sl [0#u8, 0#u8, 64#u8, 0#u8] (by simp; scalar_tac)

theorem earlyDataTicket_syn : Tls.earlyDataNST.syn (16384 : UInt32) := trivial

theorem earlyDataTicket_enc : wire(earlyDataTicketS.val) = Tls.earlyDataNST.enc (16384 : UInt32) ++ wire(([] : List U8)) := by
  simp only [earlyDataTicketS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem earlyDataTicket_decode : ∀ (b : Slice U8),
    tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.earlyDataNST.Parses (wire(b.val.take r.at.val)) x ∧
        Tls.u32 x = wire(v.max_early_data_size.val) ⦄ := by
  decode_from TlsFixed.earlyDataLimit_sound

#rfc_acceptance earlyDataTicket_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ max_early_data_size := Std.Array.repeat 4#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.earlyDataNST, Tls.u32G, Tls.u32, TlsWireRead.be_length]))
  (pin := 6153043882254563751)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem earlyDataTicket_complete : ∀ (x : UInt32), Tls.earlyDataNST.syn x → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.earlyDataNST.enc x ++ wire(tail) →
    tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u32 x = wire(v.max_early_data_size.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx b tail hb => TlsWireRead.top_complete TlsFixed.earlyDataLimit_complete b x tail hx trivial hb

#rfc_acceptance earlyDataTicket_complete
  (witness := ⟨(16384 : UInt32), earlyDataTicket_syn, earlyDataTicketS, [], earlyDataTicket_enc, trivial⟩)
  (mutant tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (16384 : UInt32) earlyDataTicket_syn earlyDataTicketS [] earlyDataTicket_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 10926278675187877667)

/-! ### RFC 8446 section 4.2.1, a ServerHello’s `supported_versions`: `ProtocolVersion selected_version`, which in TLS 1.3 is 0x0304. -/

def supportedVersionServerS : Slice U8 := sl [3#u8, 4#u8] (by simp; scalar_tac)

theorem supportedVersionServer_syn : Tls.supportedVersionsSH.syn (0x0304 : UInt16) := trivial

theorem supportedVersionServer_enc : wire(supportedVersionServerS.val) = Tls.supportedVersionsSH.enc (0x0304 : UInt16) ++ wire(([] : List U8)) := by
  simp only [supportedVersionServerS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem supportedVersionServer_decode : ∀ (b : Slice U8),
    tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.supportedVersionsSH.Parses (wire(b.val.take r.at.val)) x ∧
        x = Tls.Version.tls13 ∧ Tls.u16 x = wire(v.version.val) ⦄ := by
  decode_from TlsFixed.selectedVersion_sound

#rfc_acceptance supportedVersionServer_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ version := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact absurd (congrArg List.length he) (by simp [Tls.supportedVersionsSH, Tls.u16G, Tls.u16, TlsWireRead.be_length]))
  (pin := 8673021914903403848)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem supportedVersionServer_complete : ∀ (x : UInt16), Tls.supportedVersionsSH.syn x → x = Tls.Version.tls13 → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.supportedVersionsSH.enc x ++ wire(tail) →
    tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (Tls.u16 x = wire(v.version.val)) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsFixed.selectedVersion_complete b x tail hx hq hb

#rfc_acceptance supportedVersionServer_complete
  (witness := ⟨(0x0304 : UInt16), supportedVersionServer_syn, (rfl), supportedVersionServerS, [], supportedVersionServer_enc, trivial⟩)
  (mutant tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (0x0304 : UInt16) supportedVersionServer_syn (rfl) supportedVersionServerS [] supportedVersionServer_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 11391142976145704123)

/-! ### RFC 8446 section 6, `Alert`: `AlertLevel level; AlertDescription description`, with level warning(1) or fatal(2). -/

def alertS : Slice U8 := sl [2#u8, 40#u8] (by simp; scalar_tac)

theorem alert_syn : Tls.alertG.syn ({ level := 2, description := 40 } : Tls.AlertMsg) := trivial

theorem alert_enc : wire(alertS.val) = Tls.alertG.enc ({ level := 2, description := 40 } : Tls.AlertMsg) ++ wire(([] : List U8)) := by
  simp only [alertS, sl_val]; decide

/-- Decode: a value `read_from` gives is, at the front of the octets, a
valid encoding of a spec value it carries. -/
theorem alert_decode : ∀ (b : Slice U8),
    tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.alertG.Parses (wire(b.val.take r.at.val)) x ∧
        (x.level = Tls.AlertLevel.warning ∨ x.level = Tls.AlertLevel.fatal) ∧ x.level.toNat = v.level.val ∧ x.description.toNat = v.description.val ⦄ := by
  decode_from TlsFixed.alert_sound

#rfc_acceptance alert_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ level := 1#u8, description := 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, ⟨-, he⟩, -⟩ := h _ rfl
    rw [nil_take] at he
    exact List.cons_ne_nil _ _ he)
  (pin := 16080268056378174918)

/-- Decode, the other way: every valid encoding, followed by anything, is
read back. -/
theorem alert_complete : ∀ (x : Tls.AlertMsg), Tls.alertG.syn x → (x.level = Tls.AlertLevel.warning ∨ x.level = Tls.AlertLevel.fatal) → ∀ (b : Slice U8) (tail : List U8),
    wire(b.val) = Tls.alertG.enc x ++ wire(tail) →
    tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ (x.level.toNat = v.level.val ∧ x.description.toNat = v.description.val) ∧ r.at.val = b.length - tail.length ⦄ :=
  fun x hx hq b tail hb => TlsWireRead.top_complete TlsFixed.alert_complete b x tail hx hq hb

#rfc_acceptance alert_complete
  (witness := ⟨({ level := 2, description := 40 } : Tls.AlertMsg), alert_syn, (Or.inr rfl), alertS, [], alert_enc, trivial⟩)
  (mutant tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim ({ level := 2, description := 40 } : Tls.AlertMsg) alert_syn (Or.inr rfl) alertS [] alert_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 17900577520692149736)

/-! ### RFC 8446 section 4.4.4, `Finished`: `opaque verify_data[Hash.length]`. The reader takes every
octet of the body (read from its handshake envelope); the length is checked against the negotiated hash
by the engine. -/

/-- Decode: `Finished` takes every octet as `verify_data`; when that is a hash's length, it is the
`finishedG` encoding. -/
theorem finished_decode : ∀ (b : Slice U8),
    tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → r.at.val = b.length ∧ spanOf(b, v.verify_data) = wire(b.val) ∧
        ∀ (h : Tls.HashAlg), (wire(b.val)).length = h.length →
          (Tls.finishedG h).Parses (wire(b.val.take r.at.val)) (spanOf(b, v.verify_data)) ⦄ := by
  intro b
  refine WP.spec_mono (TlsMessages.finished_spec _ (TlsWireRead.wf_start b)) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨v', hv', hspan, hm⟩ := h
  rw [hv] at hv'
  cases hv'
  have hat : r.at.val = b.length := by
    rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]
  have hsp : spanOf(b, v.verify_data) = wire(b.val) := by
    rw [hspan]; simp
  refine ⟨hat, hsp, fun h hl => ⟨?_, ?_⟩⟩
  · show (spanOf(b, v.verify_data)).length = h.length
    rw [hsp]; exact hl
  · show spanOf(b, v.verify_data) = wire(b.val.take r.at.val)
    rw [hsp, hat]; simp [Slice.length]

def oneS2 : Slice U8 := sl [0#u8] (by simp; scalar_tac)

#rfc_acceptance finished_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { verify_data := { start := 0#usize, «end» := 0#usize } }, rd))
  (refutes := fun claim => by
    have h := claim oneS2
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    have := (h _ rfl).1
    simp [oneS2, Slice.length] at this)
  (pin := 6844413637588727973)

def thirtyTwoS : Slice U8 := sl (List.replicate 32 0#u8) (by simp; scalar_tac)

theorem thirtyTwo_syn : (Tls.finishedG .sha256).syn (List.replicate 32 0) := by
  simp [Tls.finishedG, Tls.HashAlg.length]

theorem thirtyTwo_enc : wire(thirtyTwoS.val) = (Tls.finishedG .sha256).enc (List.replicate 32 0) := by
  simp only [thirtyTwoS, sl_val]; decide

/-- Decode, the other way: the `finishedG` encoding of every `verify_data` of a hash's length, as the whole
body, is read as it. -/
theorem finished_complete : ∀ (h : Tls.HashAlg) (vd : Tls.Bytes), (Tls.finishedG h).syn vd →
    ∀ (b : Slice U8), wire(b.val) = (Tls.finishedG h).enc vd →
    tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ spanOf(b, v.verify_data) = vd ∧ r.at.val = b.length ⦄ := by
  intro h vd _ b hb
  refine WP.spec_mono (TlsMessages.finished_spec _ (TlsWireRead.wf_start b)) ?_
  rintro ⟨out, r⟩ hh
  rw [WP.uncurry'_pair] at hh ⊢
  obtain ⟨v, hv, hspan, hm⟩ := hh
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hspan]; simp only [Slice.len_val]
    show wire((b.val.drop 0).take (b.val.length - 0)) = vd
    simp only [List.drop_zero, Nat.sub_zero, List.take_length]
    exact hb
  · rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]

#rfc_acceptance finished_complete
  (witness := ⟨.sha256, List.replicate 32 0, thirtyTwo_syn, thirtyTwoS, thirtyTwo_enc, trivial⟩)
  (mutant tls.Finished.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim .sha256 (List.replicate 32 0) thirtyTwo_syn thirtyTwoS thirtyTwo_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 5716541604289906216)

/-! ### RFC 7685 section 3, `padding`: "The padding extension MUST be filled with zero bytes". The
reader takes every octet of the extension data. -/

/-- Decode: padding `read_from` gives is all zero octets, the whole data. -/
theorem padding_decode : ∀ (b : Slice U8),
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → Tls.PaddingBody (wire(b.val)) ∧ spanOf(b, v.zeros.span) = wire(b.val) ∧
        r.at.val = b.length ⦄ := by
  intro b
  refine WP.spec_mono (TlsHellos.padding_sound _ (TlsWireRead.wf_start b)) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨hm, hv⟩ := h
  intro v hv'
  obtain ⟨hp, hs⟩ := hv v hv'
  rw [TlsWireRead.win_start] at hp hs
  refine ⟨hp, hs, ?_⟩
  rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]

def oneOneS : Slice U8 := sl [1#u8] (by simp; scalar_tac)

theorem oneOne_not : ¬ Tls.PaddingBody (wire(oneOneS.val)) := by
  intro h
  have h1 := h (UInt8.ofBitVec (1#u8).bv) (by simp [oneOneS])
  exact absurd h1 (by decide)

#rfc_acceptance padding_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { zeros := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }, rd))
  (refutes := fun claim => by
    have h := claim oneOneS
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    exact oneOne_not (h _ rfl).1)
  (pin := 10387289077910325626)

/-- Decode, the other way: zero octets are read whole as padding. -/
theorem padding_complete : ∀ (b : Slice U8), Tls.PaddingBody (wire(b.val)) →
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧ spanOf(b, v.zeros.span) = wire(b.val) ∧ r.at.val = b.length ⦄ := by
  intro b hb
  refine WP.spec_mono (TlsHellos.padding_complete _ (TlsWireRead.wf_start b)
    (by rw [TlsWireRead.win_start]; exact hb)) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, hm, hs⟩ := h
  rw [TlsWireRead.win_start] at hs
  refine ⟨v, hv, hs, ?_⟩
  rw [hm.2.2, TlsWireRead.win_start]; simp [Slice.length]

theorem none0_padding : Tls.PaddingBody (wire(none0.val)) := by simp [Tls.PaddingBody, none0]

#rfc_acceptance padding_complete
  (witness := ⟨none0, none0_padding, trivial⟩)
  (mutant tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim none0 none0_padding
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 4904211603197912616)

/-- Rejection: padding with an octet other than zero is refused. -/
theorem padding_refuses : ∀ (b : Slice U8), ¬ Tls.PaddingBody (wire(b.val)) →
    tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ := by
  intro b hb
  refine WP.spec_mono (padding_decode b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  cases out with
  | Ok v => exact absurd (h v rfl).1 hb
  | Err e => exact ⟨e, rfl⟩

#rfc_acceptance padding_refuses
  (witness := ⟨oneOneS, oneOne_not, trivial⟩)
  (mutant tls.Padding.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok { zeros := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }, rd))
  (refutes := fun claim => by
    have h := claim oneOneS oneOne_not
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 1610391847594384366)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem cookie_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.cookieG.Parses (wire(b.val.take n)) x) →
    tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.cookie_sound b h

theorem cookie_none0 : ∀ n x, ¬ Tls.cookieG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance cookie_unparsed
  (witness := ⟨none0, cookie_none0, trivial⟩)
  (mutant tls.Cookie.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ cookie := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 cookie_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 879090216107148146)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem supportedVersions_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.supportedVersionsCH.Parses (wire(b.val.take n)) x) →
    tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.supportedVersions_sound b h

theorem supportedVersions_none0 : ∀ n x, ¬ Tls.supportedVersionsCH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance supportedVersions_unparsed
  (witness := ⟨none0, supportedVersions_none0, trivial⟩)
  (mutant tls.SupportedVersions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ versions := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 supportedVersions_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 10621163337122064643)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem signatureSchemes_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.signatureSchemeListG.Parses (wire(b.val.take n)) x) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.algorithms_sound b h

theorem signatureSchemes_none0 : ∀ n x, ¬ Tls.signatureSchemeListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance signatureSchemes_unparsed
  (witness := ⟨none0, signatureSchemes_none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 signatureSchemes_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 15891524018583970826)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem namedGroups_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.namedGroupListG.Parses (wire(b.val.take n)) x) →
    tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.namedGroups_sound b h

theorem namedGroups_none0 : ∀ n x, ¬ Tls.namedGroupListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance namedGroups_unparsed
  (witness := ⟨none0, namedGroups_none0, trivial⟩)
  (mutant tls.Algorithms.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithms := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 namedGroups_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11343717623390598785)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateTypes_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateTypesG.Parses (wire(b.val.take n)) x) →
    tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.certificateTypes_sound b h

theorem certificateTypes_none0 : ∀ n x, ¬ Tls.certificateTypesG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance certificateTypes_unparsed
  (witness := ⟨none0, certificateTypes_none0, trivial⟩)
  (mutant tls.CertificateTypes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ types := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateTypes_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 12750451090694016764)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem pskModes_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.pskModesG.Parses (wire(b.val.take n)) x) →
    tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.pskModes_sound b h

theorem pskModes_none0 : ∀ n x, ¬ Tls.pskModesG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance pskModes_unparsed
  (witness := ⟨none0, pskModes_none0, trivial⟩)
  (mutant tls.PskModes.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ modes := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 pskModes_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 8658515120876909513)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateType_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateTypeG.Parses (wire(b.val.take n)) x) →
    tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.selectedCertificateType_sound b h

theorem certificateType_none0 : ∀ n x, ¬ Tls.certificateTypeG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact List.cons_ne_nil _ _ he

#rfc_acceptance certificateType_unparsed
  (witness := ⟨none0, certificateType_none0, trivial⟩)
  (mutant tls.SelectedCertificateType.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ certificate_type := 9#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateType_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 17340176378337121315)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyUpdate_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyUpdateG.Parses (wire(b.val.take n)) x) →
    tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyUpdate_sound b h

theorem keyUpdate_none0 : ∀ n x, ¬ Tls.keyUpdateG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact List.cons_ne_nil _ _ he

#rfc_acceptance keyUpdate_unparsed
  (witness := ⟨none0, keyUpdate_none0, trivial⟩)
  (mutant tls.KeyUpdate.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_update := 9#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyUpdate_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 11441834877269256305)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateVerify_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateVerifyG.Parses (wire(b.val.take n)) x) →
    tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.certificateVerify_sound b h

theorem certificateVerify_none0 : ∀ n x, ¬ Tls.certificateVerifyG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance certificateVerify_unparsed
  (witness := ⟨none0, certificateVerify_none0, trivial⟩)
  (mutant tls.CertificateVerify.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ algorithm := 0#u16, signature := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateVerify_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 14255289685577214041)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem extension_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.extensionG.Parses (wire(b.val.take n)) x) →
    tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.extension_sound b h

theorem extension_none0 : ∀ n x, ¬ Tls.extensionG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance extension_unparsed
  (witness := ⟨none0, extension_none0, trivial⟩)
  (mutant tls.Extension.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ kind := 0#u16, data := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 extension_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 7725569195552620381)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareEntry_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareEntryG.Parses (wire(b.val.take n)) x) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyShare_sound b h

theorem keyShareEntry_none0 : ∀ n x, ¬ Tls.keyShareEntryG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance keyShareEntry_unparsed
  (witness := ⟨none0, keyShareEntry_none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareEntry_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 2876503567665992886)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareServer_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareSH.Parses (wire(b.val.take n)) x) →
    tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyShare_sound b h

theorem keyShareServer_none0 : ∀ n x, ¬ Tls.keyShareSH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance keyShareServer_unparsed
  (witness := ⟨none0, keyShareServer_none0, trivial⟩)
  (mutant tls.KeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ group := 0#u16, key_exchange := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareServer_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 17912325861079199794)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareClient_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareCH.Parses (wire(b.val.take n)) x) →
    tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.keyShares_sound b h

theorem keyShareClient_none0 : ∀ n x, ¬ Tls.keyShareCH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance keyShareClient_unparsed
  (witness := ⟨none0, keyShareClient_none0, trivial⟩)
  (mutant tls.KeyShares.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ shares := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareClient_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 8493165213635077189)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem oidFilter_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.oidFilterG.Parses (wire(b.val.take n)) x) →
    tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.oidFilter_sound b h

theorem oidFilter_none0 : ∀ n x, ¬ Tls.oidFilterG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance oidFilter_unparsed
  (witness := ⟨none0, oidFilter_none0, trivial⟩)
  (mutant tls.OidFilter.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ oid := { start := 0#usize, «end» := 0#usize }, values := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 oidFilter_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4976370557219824202)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem oidFilters_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.oidFiltersG.Parses (wire(b.val.take n)) x) →
    tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.oidFilters_sound b h

theorem oidFilters_none0 : ∀ n x, ¬ Tls.oidFiltersG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance oidFilters_unparsed
  (witness := ⟨none0, oidFilters_none0, trivial⟩)
  (mutant tls.OidFilters.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ filters := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 oidFilters_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 15298020931788569497)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateAuthorities_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateAuthoritiesG.Parses (wire(b.val.take n)) x) →
    tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.certificateAuthorities_sound b h

theorem certificateAuthorities_none0 : ∀ n x, ¬ Tls.certificateAuthoritiesG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance certificateAuthorities_unparsed
  (witness := ⟨none0, certificateAuthorities_none0, trivial⟩)
  (mutant tls.CertificateAuthorities.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ authorities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateAuthorities_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4289866483313584740)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem protocolNames_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.protocolNameListG.Parses (wire(b.val.take n)) x) →
    tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.protocolNames_sound b h

theorem protocolNames_none0 : ∀ n x, ¬ Tls.protocolNameListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance protocolNames_unparsed
  (witness := ⟨none0, protocolNames_none0, trivial⟩)
  (mutant tls.ProtocolNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ protocols := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 protocolNames_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 10829478787318240027)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem scts_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.sctListG.Parses (wire(b.val.take n)) x) →
    tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.scts_sound b h

theorem scts_none0 : ∀ n x, ¬ Tls.sctListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance scts_unparsed
  (witness := ⟨none0, scts_none0, trivial⟩)
  (mutant tls.SignedCertificateTimestamps.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ timestamps := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 scts_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4061409402942303891)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem pskIdentity_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.pskIdentityG.Parses (wire(b.val.take n)) x) →
    tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.pskIdentity_sound b h

theorem pskIdentity_none0 : ∀ n x, ¬ Tls.pskIdentityG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance pskIdentity_unparsed
  (witness := ⟨none0, pskIdentity_none0, trivial⟩)
  (mutant tls.PskIdentity.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := { start := 0#usize, «end» := 0#usize }, obfuscated_ticket_age := 0#u32 }), rd))
  (refutes := fun claim => by
    have h := claim none0 pskIdentity_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 15238537444988709873)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem offeredPsks_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.offeredPsksG.Parses (wire(b.val.take n)) x) →
    tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.offeredPsks_sound b h

theorem offeredPsks_none0 : ∀ n x, ¬ Tls.offeredPsksG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance offeredPsks_unparsed
  (witness := ⟨none0, offeredPsks_none0, trivial⟩)
  (mutant tls.OfferedPsks.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identities := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, binders := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 offeredPsks_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9603141648291951557)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem serverName_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.serverNameG.Parses (wire(b.val.take n)) x) →
    tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.serverName_sound b h

theorem serverName_none0 : ∀ n x, ¬ Tls.serverNameG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).2

#rfc_acceptance serverName_unparsed
  (witness := ⟨none0, serverName_none0, trivial⟩)
  (mutant tls.ServerName.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok (.HostName { «name» := { start := 0#usize, «end» := 0#usize } }), rd))
  (refutes := fun claim => by
    have h := claim none0 serverName_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4531138111520196798)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem serverNameList_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.serverNameListG.Parses (wire(b.val.take n)) x) →
    tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsBodies.serverNames_sound b h

theorem serverNameList_none0 : ∀ n x, ¬ Tls.serverNameListG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance serverNameList_unparsed
  (witness := ⟨none0, serverNameList_none0, trivial⟩)
  (mutant tls.ServerNames.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ names := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 serverNameList_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 10144349082960168166)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem extensions_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses (wire(b.val.take n)) x) →
    tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsExtensions.extensions_sound b h

theorem extensions_none0 : ∀ n x, ¬ (Tls.extsG ⟨0, 2 ^ 16 - 1⟩).Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance extensions_unparsed
  (witness := ⟨none0, extensions_none0, trivial⟩)
  (mutant tls.Extensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 extensions_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 14759537571460064081)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem encryptedExtensions_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.encryptedExtensionsG.Parses (wire(b.val.take n)) x) →
    tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.encryptedExtensions_sound b h

theorem encryptedExtensions_none0 : ∀ n x, ¬ Tls.encryptedExtensionsG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) he

#rfc_acceptance encryptedExtensions_unparsed
  (witness := ⟨none0, encryptedExtensions_none0, trivial⟩)
  (mutant tls.EncryptedExtensions.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 encryptedExtensions_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 7663688353791171094)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateEntry_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateEntryG.Parses (wire(b.val.take n)) x) →
    tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.certificateEntry_sound b h

theorem certificateEntry_none0 : ∀ n x, ¬ Tls.certificateEntryG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance certificateEntry_unparsed
  (witness := ⟨none0, certificateEntry_none0, trivial⟩)
  (mutant tls.CertificateEntry13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ certificate := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateEntry_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9166651506125902472)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificate_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateG.Parses (wire(b.val.take n)) x) →
    tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.certificate_sound b h

theorem certificate_none0 : ∀ n x, ¬ Tls.certificateG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance certificate_unparsed
  (witness := ⟨none0, certificate_none0, trivial⟩)
  (mutant tls.Certificate13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, certificates := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificate_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 14560239515884927382)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem certificateRequest_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.certificateRequestG.Parses (wire(b.val.take n)) x) →
    tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsMessages.certificateRequest_sound b h

theorem certificateRequest_none0 : ∀ n x, ¬ Tls.certificateRequestG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp he).1

#rfc_acceptance certificateRequest_unparsed
  (witness := ⟨none0, certificateRequest_none0, trivial⟩)
  (mutant tls.CertificateRequest13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ request_context := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 certificateRequest_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 3930822218057837472)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem clientHello_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.clientHelloG.Parses (wire(b.val.take n)) x) →
    tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsHellos.clientHello_sound b h

theorem clientHello_none0 : ∀ n x, ¬ Tls.clientHelloG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2

#rfc_acceptance clientHello_unparsed
  (witness := ⟨none0, clientHello_none0, trivial⟩)
  (mutant tls.ClientHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id := { start := 0#usize, «end» := 0#usize }, cipher_suites := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () }, compression_length := 0#u8, compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 clientHello_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 8759278046797041826)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem serverHello_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.serverHelloG.Parses (wire(b.val.take n)) x) →
    tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsHellos.serverHello_sound b h

theorem serverHello_none0 : ∀ n x, ¬ Tls.serverHelloG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).1).2

#rfc_acceptance serverHello_unparsed
  (witness := ⟨none0, serverHello_none0, trivial⟩)
  (mutant tls.ServerHello13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ legacy_version := 0#u16, random := Std.Array.repeat 32#usize 0#u8, legacy_session_id_echo := { start := 0#usize, «end» := 0#usize }, cipher_suite := 0#u16, legacy_compression_method := 0#u8, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 serverHello_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 5522074267448701088)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem newSessionTicket_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.newSessionTicketG.Parses (wire(b.val.take n)) x) →
    tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsHellos.ticket_sound b h

theorem newSessionTicket_none0 : ∀ n x, ¬ Tls.newSessionTicketG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact TlsBodies.vec_ne _ _ (TlsBodies.lenWidth_pos _) (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1).2

#rfc_acceptance newSessionTicket_unparsed
  (witness := ⟨none0, newSessionTicket_none0, trivial⟩)
  (mutant tls.NewSessionTicket13.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ lifetime := 0#u32, age_add := 0#u32, nonce := { start := 0#usize, «end» := 0#usize }, ticket := { start := 0#usize, «end» := 0#usize }, extensions := { entries := { span := { start := 0#usize, «end» := 0#usize }, count := 0#usize, item := () } } }), rd))
  (refutes := fun claim => by
    have h := claim none0 newSessionTicket_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 4928134687830519311)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem keyShareRetry_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.keyShareHRR.Parses (wire(b.val.take n)) x) →
    tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.retryKeyShare_sound b h

theorem keyShareRetry_none0 : ∀ n x, ¬ Tls.keyShareHRR.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.keyShareHRR, Tls.u16G, Tls.u16, TlsWireRead.be_length])

#rfc_acceptance keyShareRetry_unparsed
  (witness := ⟨none0, keyShareRetry_none0, trivial⟩)
  (mutant tls.RetryKeyShare.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ selected_group := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 keyShareRetry_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 9741033970153093184)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem preSharedKeyServer_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.preSharedKeySH.Parses (wire(b.val.take n)) x) →
    tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.selectedPsk_sound b h

theorem preSharedKeyServer_none0 : ∀ n x, ¬ Tls.preSharedKeySH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.preSharedKeySH, Tls.u16G, Tls.u16, TlsWireRead.be_length])

#rfc_acceptance preSharedKeyServer_unparsed
  (witness := ⟨none0, preSharedKeyServer_none0, trivial⟩)
  (mutant tls.SelectedPsk.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ identity := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 preSharedKeyServer_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 15756623884555504457)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem earlyDataTicket_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.earlyDataNST.Parses (wire(b.val.take n)) x) →
    tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.earlyDataLimit_sound b h

theorem earlyDataTicket_none0 : ∀ n x, ¬ Tls.earlyDataNST.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.earlyDataNST, Tls.u32G, Tls.u32, TlsWireRead.be_length])

#rfc_acceptance earlyDataTicket_unparsed
  (witness := ⟨none0, earlyDataTicket_none0, trivial⟩)
  (mutant tls.EarlyDataLimit.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ max_early_data_size := Std.Array.repeat 4#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 earlyDataTicket_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 18262163825043070093)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem supportedVersionServer_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.supportedVersionsSH.Parses (wire(b.val.take n)) x) →
    tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.selectedVersion_sound b h

theorem supportedVersionServer_none0 : ∀ n x, ¬ Tls.supportedVersionsSH.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact absurd (congrArg List.length he) (by simp [Tls.supportedVersionsSH, Tls.u16G, Tls.u16, TlsWireRead.be_length])

#rfc_acceptance supportedVersionServer_unparsed
  (witness := ⟨none0, supportedVersionServer_none0, trivial⟩)
  (mutant tls.SelectedVersion.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ version := Std.Array.repeat 2#usize 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 supportedVersionServer_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 10817984146366824652)

/-- Rejection of what does not parse (RFC 8446 section 6, `decode_error`): octets no front of
which is a valid encoding are refused. -/
theorem alert_unparsed : ∀ (b : Slice U8), (∀ n x, ¬ Tls.alertG.Parses (wire(b.val.take n)) x) →
    tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out _r => ∃ e, out = .Err e ⦄ :=
  fun b h => TlsWireRead.top_unparsed TlsFixed.alert_sound b h

theorem alert_none0 : ∀ n x, ¬ Tls.alertG.Parses (wire(none0.val.take n)) x := by
  intro n x hx
  obtain ⟨-, he⟩ := hx
  rw [nil_take] at he
  exact List.cons_ne_nil _ _ he

#rfc_acceptance alert_unparsed
  (witness := ⟨none0, alert_none0, trivial⟩)
  (mutant tls.Alert.Insts.Fictionet_proto_tlsTlsWireWire.read_from := fun rd => ok (.Ok ({ level := 1#u8, description := 0#u8 }), rd))
  (refutes := fun claim => by
    have h := claim none0 alert_none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨e, he⟩ := h
    cases he)
  (pin := 114705619147815937)

/-! ## Coverage of the RFC spec's codec rules -/

/-! ### RFC 6066 section 8, `CertificateStatusRequest` in a ClientHello (`Tls.statusRequestCH`):
the status type, then for OCSP `ResponderID responder_id_list<0..2^16-1>` (each `opaque
ResponderID<1..2^16-1>`) and `opaque Extensions<0..2^16-1>`, and for another type the rest
of the data. The reader keeps the responder IDs and the extensions as spans: the DER content
RFC 6066 asks of them (`Tls.OcspResponderId`, `Tls.OcspRequestExtensions`) is not read. -/

/-- Decode: a status request `read_from` gives is, at the front of the octets, the encoding
of a status request with the framing of `Tls.statusRequestCH`, carrying what the reader gives.
It does not state the DER conditions of `Tls.statusRequestCH.syn`, which the reader does not
check, so `Tls.statusRequestCH` is listed as not covered. -/
theorem statusRequest_decode : ∀ (b : Slice U8),
    tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∀ v, out = .Ok v → ∃ x, Tls.statusRequestCH.enc x = wire(b.val.take r.at.val) ∧
        (match x with
         | .ocsp ids exts => (Tls.listVec ⟨0, 2 ^ 16 - 1⟩ (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩)).syn ids ∧
             (Tls.Bound.mk 0 (2 ^ 16 - 1)).Holds exts
         | .other t _ => t ≠ Tls.statusTypeOcsp) ∧
        (match v, x with
         | .Ocsp o, .ocsp ids exts =>
             (spanOf(b, o.responders.span) = ids.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧
               o.responders.count.val = ids.length) ∧ spanOf(b, o.request_extensions) = exts
         | .Other t s, .other t' d => t'.toNat = t.val ∧ spanOf(b, s) = d
         | _, _ => False) ⦄ := by
  intro b
  refine WP.spec_mono (TlsWireRead.top_sound TlsStatusRequest.statusRequest_sound b) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  intro v hv
  obtain ⟨x, ⟨hs, he⟩, -, hr⟩ := h v hv
  refine ⟨x, he, ?_, ?_⟩
  · cases x <;> exact hs
  · cases v <;> cases x <;> exact hr

#rfc_acceptance statusRequest_decode
  (witness := ⟨none0, trivial⟩)
  (mutant tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from :=
    fun rd => ok (.Ok (.Other 1#u8 { start := 0#usize, «end» := 0#usize }), rd))
  (refutes := fun claim => by
    have h := claim none0
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨x, he, -⟩ := h _ rfl
    rw [nil_take] at he
    cases x <;> simp [Tls.statusRequestCH, Tls.u8] at he)
  (pin := 18157217910545216911)

/-- An OCSP request with no responder IDs and no extensions: `1, 0 0, 0 0`. -/
def statusRequestS : Slice U8 := sl [1#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by simp; scalar_tac)

theorem statusRequest_syn : Tls.statusRequestCH.syn (.ocsp [] []) := by
  simp [Tls.statusRequestCH, Tls.listVec, Tls.opaqueVec, Tls.Bound.Holds, Tls.OcspRequestExtensions]

theorem statusRequest_enc : wire(statusRequestS.val) = Tls.statusRequestCH.enc (.ocsp [] []) := by
  simp only [statusRequestS, sl_val]; decide

/-- Decode, the other way: the whole data of every valid status request (RFC 6066's DER
conditions included) is read back, with what it carries, to its end. -/
theorem statusRequest_complete : ∀ (x : Tls.StatusRequest), Tls.statusRequestCH.syn x →
    ∀ (b : Slice U8), wire(b.val) = Tls.statusRequestCH.enc x →
    tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from
        { bytes := b, «at» := 0#usize, «end» := Slice.len b } ⦃ out r =>
      ∃ v, out = .Ok v ∧
        (match v, x with
         | .Ocsp o, .ocsp ids exts =>
             (spanOf(b, o.responders.span) = ids.flatMap (Tls.opaqueVec ⟨1, 2 ^ 16 - 1⟩).enc ∧
               o.responders.count.val = ids.length) ∧ spanOf(b, o.request_extensions) = exts
         | .Other t s, .other t' d => t'.toNat = t.val ∧ spanOf(b, s) = d
         | _, _ => False) ∧ r.at.val = b.length ⦄ := by
  intro x hx b hb
  have hf : TlsStatusRequest.statusFrame.syn x := by
    cases x with
    | ocsp ids exts => exact ⟨hx.1, hx.2.1⟩
    | other t d => exact hx
  refine WP.spec_mono (TlsStatusRequest.statusRequest_top_complete x hf b hb) ?_
  rintro ⟨out, r⟩ h
  rw [WP.uncurry'_pair] at h ⊢
  obtain ⟨v, hv, hr, hat⟩ := h
  refine ⟨v, hv, ?_, hat⟩
  cases v <;> cases x <;> exact hr

#rfc_acceptance statusRequest_complete
  (witness := ⟨.ocsp [] [], statusRequest_syn, statusRequestS, statusRequest_enc, trivial⟩)
  (mutant tls.StatusRequest.Insts.Fictionet_proto_tlsTlsWireWire.read_from :=
    fun rd => ok (.Err .Cut, rd))
  (refutes := fun claim => by
    have h := claim (.ocsp [] []) statusRequest_syn statusRequestS statusRequest_enc
    simp only [WP.spec_ok, WP.uncurry'_pair] at h
    obtain ⟨v, hv, -⟩ := h
    cases hv)
  (pin := 1870289210369211560)

#rfc_coverage (spec := Tls.Spec.Presentation, Tls.Spec.VersionAndTypes, Tls.Spec.ExtensionTypes,
    Tls.Spec.AlertCodes, Tls.Spec.AlertErrorCodes, Tls.Spec.CipherSuites, Tls.Spec.NamedGroups,
    Tls.Spec.SignatureSchemes, Tls.Spec.ModesGreaseSentinels, Tls.Spec.ExtensionContainer,
    Tls.Spec.ExtensionBodies, Tls.Spec.ExtensionBodiesNameStatus, Tls.Spec.HandshakeMessages,
    Tls.Spec.Transcript, Tls.Spec.KeyShares, Tls.Spec.ReceiverOutcomes,
    Tls.Spec.ExtensionBlockRules, Tls.Spec.ClientHelloViews, Tls.Spec.ClientHelloContext,
    Tls.Spec.ClientHelloFaults, Tls.Spec.ServerHelloRetry, Tls.Spec.ServerHelloFaults,
    Tls.Spec.EncryptedExtensions, Tls.Spec.CertificateRequestContext, Tls.Spec.SignatureParameters,
    Tls.Spec.CertificateRequestFaults, Tls.Spec.CertificateChecks, Tls.Spec.SchemeKeys,
    Tls.Spec.SignatureVerify, Tls.Spec.CertFacts, Tls.Spec.CertificateFaults,
    Tls.Spec.CertificateVerify, Tls.Spec.Finished, Tls.Spec.NewSessionTicket, Tls.Spec.KeyUpdate,
    Tls.Spec.EndOfEarlyData, Tls.Spec.MessageOrder, Tls.Spec.RecordStructures,
    Tls.Spec.RecordContext, Tls.Spec.PlainRecordFaults, Tls.Spec.ProtectedRecordFaults,
    Tls.Spec.ReceiveRecord, Tls.Spec.SendingRecords, Tls.Spec.Alerts, Tls.Spec.SenderImplementation,
    Tls.Spec.ClientPolicy, Tls.Spec.ClientHelloOk, Tls.Spec.ReplayRecord, Tls.Spec.ServerPolicy,
    Tls.Spec.ServerHelloOk, Tls.Spec.EncryptedExtensionsOk, Tls.Spec.ZeroRtt, Tls.Spec.ServerReply,
    Tls.Spec.CertificateSendOk, Tls.Spec.FlightsOk, Tls.Spec.KeyChangesByState, Tls.Spec.SendEvents,
    Tls.Spec.RecordKeys, Tls.Spec.SentRecords, Tls.Spec.HandshakeHistory,
    Tls.Spec.HandshakeEnvironment, Tls.Spec.HandshakeReceivers, Tls.Spec.HandshakeNext,
    Tls.Spec.ReceiveFrames, Tls.Spec.ReceivePolicy, Tls.Spec.ReceiveRunOk, Tls.Spec.RfcExamples,
    Tls.Spec.EndpointStop)
  Tls.tlsPlaintextG => plaintext_decode
  Tls.ContentType.Defined => plaintext_decode
  Tls.PlainRecordFault => plaintext_rfc
  Tls.PlainRecordOk => plaintext_encode
  Tls.handshakeG => handshake_decode
  Tls.certificateStatusG => not covered
  Tls.statusTypeOcsp => status_refuses
  X509Spec.Ocsp.OcspResponseDer => not covered
  Tls.tlsCiphertextG => ciphertext_decode
  Tls.ProtectedRecordFault => protected_rfc
  Tls.alertG => alert_decode
  Tls.clientHelloG => clientHello_decode
  Tls.serverHelloG => serverHello_decode
  Tls.encryptedExtensionsG => encryptedExtensions_decode
  Tls.certificateRequestG => certificateRequest_decode
  Tls.certificateEntryG => certificateEntry_decode
  Tls.certificateG => certificate_decode
  Tls.certificateVerifyG => certificateVerify_decode
  Tls.finishedG => finished_decode
  Tls.endOfEarlyDataG => endOfEarlyData_decode
  Tls.newSessionTicketG => newSessionTicket_decode
  Tls.keyUpdateG => keyUpdate_decode
  Tls.extensionG => extension_decode
  Tls.NoDupExts => extensions_decode
  Tls.PaddingBody => padding_decode
  Tls.extsG => extensions_decode
  Tls.supportedVersionsCH => supportedVersions_decode
  Tls.supportedVersionsSH => supportedVersionServer_decode
  Tls.cookieG => cookie_decode
  Tls.signatureSchemeListG => signatureSchemes_decode
  Tls.certificateAuthoritiesG => certificateAuthorities_decode
  Tls.oidFilterG => oidFilter_decode
  Tls.oidFiltersG => oidFilters_decode
  Tls.postHandshakeAuthG => postHandshakeAuth_decode
  Tls.namedGroupListG => namedGroups_decode
  Tls.keyShareEntryG => keyShareEntry_decode
  Tls.keyShareCH => keyShareClient_decode
  Tls.keyShareHRR => keyShareRetry_decode
  Tls.keyShareSH => keyShareServer_decode
  Tls.pskModesG => pskModes_decode
  Tls.earlyDataEmpty => earlyDataEmpty_decode
  Tls.earlyDataNST => earlyDataTicket_decode
  Tls.certificateTypesG => certificateTypes_decode
  Tls.certificateTypeG => certificateType_decode
  Tls.pskIdentityG => pskIdentity_decode
  Tls.identitiesG => offeredPsks_decode
  Tls.bindersG => offeredPsks_decode
  Tls.offeredPsksG => offeredPsks_decode
  Tls.preSharedKeySH => preSharedKeyServer_decode
  Tls.serverNameG => serverName_decode
  Tls.serverNameListG => serverNameList_decode
  Tls.serverNameEE => serverNameEE_decode
  Tls.protocolNameListG => protocolNames_decode
  Tls.statusRequestCH => not covered
  Tls.OcspResponderId => not covered
  Tls.OcspRequestExtensions => not covered
  Tls.statusRequestCR => statusRequestCR_decode
  Tls.sctListG => scts_decode

end TlsAcceptance
