import RfcAcceptance
import TlsProofs.Lemmas.Record
import TlsProofs.Lemmas.Ciphertext13
import TlsProofs.Lemmas.Extensions
import TlsProofs.Top.Hellos
import TlsProofs.Top.Fixed
import TlsProofs.Top.StatusRequest

/-! # TLS: the acceptance test against RFC 8446 (`rfc/tls`)

The top theorems of `crates/protocols/tls/verification`, each stated with nothing
but the Aeneas translation of `crates/protocols/tls/src/tls.rs`, the RFC spec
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
  (pin := 7855963178125674798)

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
  (pin := 14985836737766100072)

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
  (pin := 7214609840687252742)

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
  (pin := 283699267592338084)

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
  (pin := 9861009563437955042)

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
  (pin := 10601075860023463008)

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
  (pin := 5119936525684942717)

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
  (pin := 9735881876688509768)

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
  (pin := 1386075737714232608)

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
  (pin := 9650589291224374560)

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
  (pin := 418333768694873142)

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
  (pin := 14728583204605742388)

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
  (pin := 7239720939408802615)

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
  (pin := 10127208758878862041)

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
  (pin := 14003543146042367333)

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
  (pin := 17792392308531835116)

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
  (pin := 17924992543257116390)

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
  (pin := 18083838786019959801)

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
  (pin := 10442221715719744848)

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
  (pin := 16267532386509819720)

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
  (pin := 6792417828569444432)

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
  (pin := 1955601604959538611)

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
  (pin := 12576754774165893471)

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
  (pin := 6505899925285956499)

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


end TlsAcceptance
