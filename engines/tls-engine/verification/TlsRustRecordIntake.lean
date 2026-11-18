import TlsRustReadBody
import TlsInvariant

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control handshake read record transport write
open fictionet_core.piece (Piece)
open TlsRust.ReadHeader (Endpoint ReadRest)
open TlsRust.EarlySkip (SkipRest countWrite BeforeHello)

namespace TlsRust.RecordIntake

variable {A B S P E : Type} {T N : Usize} {cfg : TlsEngine.Config}

/-- Installed inbound state required by record processing. The traffic
profiles identify the actual primitive service attached to each active key. -/
inductive ReadKeys (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (inst : Aead A) (c : TlsEngine.State) (r : Read A S) : Prop where
  | plaintext :
    r.key = .Plaintext → (r.early ≠ .Accepted ∨ r.early_key = none) →
    (TlsEngine.readTraffic cfg c).epoch = .plaintext → ReadKeys w k cfg inst c r
  | regular (epoch : Epoch) (traffic : Traffic A) (info : TlsEngine.SuiteInfo) :
    r.key = .Protected epoch traffic →
    ReadBody.KeyAgreement w k inst c c.read info traffic →
    ¬ (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false) → ReadKeys w k cfg inst c r
  | early (early regular : Traffic A) (readEarly : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo) :
    r.key = .Protected .Handshake regular → r.early_key = some early → c.earlyRead = some readEarly →
    ReadBody.KeyAgreement w k inst c readEarly info early →
    ReadBody.KeyAgreement w k inst c c.read info regular →
    (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false) → ReadKeys w k cfg inst c r

def deliveryState (cfg : TlsEngine.Config) (c : TlsEngine.State) : OpenedWith → TlsEngine.State
  | .Plaintext => c
  | .Regular | .Early => TlsEngine.bumpRead cfg { c with earlySkipEnded := true }
  | .HandshakeAlert => { c with read := TlsEngine.bump c.read }

/-- An owned ready record provides exactly the bytes and prestate consumed
by the spec's content-delivery relation. -/
def ReadyForDelivery (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (reader : core.convert.AsRef B (Slice U8)) (wire : Piece B)
    (visible : Slice U8) (ready : ReadyRecord B) (part : Slice U8) : Prop :=
  ∃ raw payload,
    TlsEngine.decodeRecord (bytes visible) = .ok raw ∧
    ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
    payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
    Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
    ∀ d effects,
      TlsEngine.Deliver w k cfg (deliveryState cfg c ready.content.opened_with)
        (byte ready.content.kind) (bytes part) d effects →
      TlsEngine.ReceiveRecord w k cfg c raw d effects

private theorem protected_checks (c : TlsEngine.State) (raw : Tls.TLSPlaintext)
    (protected_ : (TlsEngine.readTraffic cfg c).epoch ≠ .plaintext) (nonCcs : raw.ctype ≠ 20)
    (limit : raw.fragment.length ≤ 16640)
    (passed : TlsEngine.Good (TlsEngine.recordChecks cfg c raw) ∨ TlsEngine.Skippable cfg c raw) :
    raw.ctype = 23 ∧ TlsEngine.Good (TlsEngine.recordChecks cfg c raw) := by
  rcases passed with good | skip
  · have allowed := good (((TlsEngine.readTraffic cfg c).epoch ≠ .plaintext →
      raw.ctype = 20 ∨ raw.ctype = 23), 10) (by simp [TlsEngine.recordChecks])
    exact ⟨(allowed protected_).resolve_left nonCcs, good⟩
  · have app := skip.2.2.2.2.2.1
    exact ⟨app, by simp [TlsEngine.Good, TlsEngine.recordChecks, app, protected_, limit]⟩

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

/-- The checked body and the immutable octets used for a ready result. -/
def InspectedRecord (inst : Aead A) (reader : core.convert.AsRef B (Slice U8))
    (rust : Endpoint B A S P E T N) (wire : Piece B) (visible : Slice U8)
    (ready : ReadyRecord B) (part : Slice U8) : Prop :=
  ∃ header session,
    TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open inst reader rust wire =
      ok (.Body header wire, rust) ∧
    rust.read = .Open session ∧ visible.length ≤ 16645 ∧
    ReadBody.Inspected inst session.state.state.state header visible ready.content part

/-- Public record intake preserves a refused owner and rules out every spec
transition for that wire input. Terminal and ignored records take a spec
transition. Ready records identify the verified content and decryption
prestate for the subsequent delivery step. -/
theorem receive_record_for_delivery (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (known : TlsEngine.KeysKnown k spec.connection)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (writeKeys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst s.state.state.key spec.connection
      | .Failed => True)
    (readKeys : ∀ s, rust.read = .Open s → ReadKeys w k cfg inst spec.connection s.state.state.state)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready ready => next = rust ∧ ∃ part,
          ReadyForDelivery w k cfg spec.connection reader wire held.wire ready part ∧
          InspectedRecord inst reader rust wire held.wire ready part := by
  obtain ⟨stage, after, ran, result⟩ := EarlySkip.receive_before_open_step w k services aead inst rep keep
    (by cases read : rust.read <;> simp only [read] at writeKeys ⊢ <;> exact writeKeys)
    reader wire held.wire held.viewed
  cases stage with
  | Taken =>
    exact ⟨.Taken, after,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran], result⟩
  | Blocked returned =>
    exact ⟨.Blocked returned, after,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran], result⟩
  | Body header returned =>
    obtain ⟨nonCcs, owner, unchanged, active, opened, reads, measured, decoded, passed, notBefore⟩ := result
    subst returned
    subst after
    obtain ⟨s, openRust, projection⟩ := ReadHeader.open_projection rep active opened
    let raw := Receive.framedPlaintext header held.wire
    have nonCcsRaw : raw.ctype ≠ 20 := by
      change byte header.kind ≠ 20
      intro eq
      exact nonCcs ((ReadHeader.kind_eq header 20#u8).mp eq)
    have extent : header.length.val + 5 = held.wire.length := by
      have serialized := (TlsEngine.decodeRecord_sound decoded).1.2
      have size := congrArg List.length serialized
      simp [Tls.tlsPlaintextG, Tls.u8, Tls.u16, Tls.be, bytes, Slice.length] at measured size ⊢
      omega
    have size : header.length.val = raw.fragment.length := by simpa [raw, Receive.framedPlaintext] using measured
    have limit := (TlsEngine.decodeRecord_sound decoded).2
    have visibleLimit : held.wire.length ≤ 16645 := by
      rw [← extent, size]
      exact Nat.add_le_add_right limit 5
    have inspected (ready : ReadyRecord B) (part : Slice U8)
        (body : ReadBody.Inspected inst s.state.state.state header held.wire ready.content part) :
        InspectedRecord inst reader rust wire held.wire ready part :=
      ⟨header, s, ran, openRust, visibleLimit, body⟩
    have writeKey : Alerts.WriteKeyRep w k inst s.state.state.key spec.connection := by
      simpa only [openRust] using writeKeys
    cases readKeys s openRust with
    | plaintext key earlyOff epoch =>
      have noSkip : ¬ TlsEngine.Skippable cfg spec.connection raw := by
        intro skip
        rcases known with prior | protected_
        · exact notBefore ⟨skip, prior.2.2.2.2.2⟩
        · exact protected_.2.2 (by rw [← projection.regular, key]; rfl)
      have good := passed.resolve_right noSkip
      obtain ⟨ready, payload, part, staged, same, selection, extract, owns, start, actual, body, delivers⟩ :=
        ReadBody.receive_checked_plaintext (cfg := cfg) (spec := spec) w k inst s openRust key earlyOff reader writer
          wire held header extent good nonCcsRaw epoch
      have taken : ∀ d effects,
          TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
            (byte ready.content.kind) (bytes part) d effects →
          TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
        simpa only [selection, deliveryState] using delivers
      refine ⟨.Ready ready, rust, ?_, rfl, part, ⟨raw, payload, decoded, extract,
        by simpa only [same] using owns, start, actual, taken⟩, inspected ready part body⟩
      simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran, staged]
    | regular epoch traffic info key agrees regular =>
      have protected_ : (TlsEngine.readTraffic cfg spec.connection).epoch ≠ .plaintext := by
        simp only [TlsEngine.readTraffic, regular, ↓reduceIte, ← projection.regular, key]
        exact projection.encrypted _ _ key
      obtain ⟨outer, good⟩ := protected_checks spec.connection raw protected_ nonCcsRaw limit passed
      obtain ⟨ready, next, staged, meaning⟩ := ReadBody.receive_checked_regular w k inst services aead rep keep s
        openRust writeKey epoch traffic info key agrees reader writer wire held raw decoded header extent size outer
        good active opened reads regular notBefore
      refine ⟨ready, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
        ran, staged], ?_⟩
      cases ready with
      | Taken => exact meaning
      | Blocked => exact meaning.elim
      | Ready body =>
        obtain ⟨same, selection, _, payload, part, extract, owns, start, _, actual, openedBody, delivers⟩ := meaning
        have taken : ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection body.content.opened_with)
              (byte body.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
          simpa only [selection, deliveryState] using delivers
        exact ⟨same, part, ⟨raw, payload, decoded, extract, owns, start, actual, taken⟩,
          inspected body part openedBody⟩
    | early early regular readEarly info key earlyKey earlySpec earlyAgreement regularAgreement accepts =>
      have protected_ : (TlsEngine.readTraffic cfg spec.connection).epoch ≠ .plaintext := by
        simp [TlsEngine.readTraffic, accepts.1, accepts.2.1, accepts.2.2, earlySpec,
          projection.early_epoch _ earlySpec]
      obtain ⟨outer, good⟩ := protected_checks spec.connection raw protected_ nonCcsRaw limit passed
      obtain ⟨ready, next, staged, meaning⟩ := ReadBody.receive_checked_early w k inst services aead rep s openRust
        writeKey early regular readEarly info key earlyKey earlySpec earlyAgreement regularAgreement reader writer
        wire held raw decoded header extent good outer active opened reads accepts
      refine ⟨ready, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
        ran, staged], ?_⟩
      cases ready with
      | Taken => exact meaning
      | Blocked => exact meaning.elim
      | Ready body =>
        obtain ⟨same, payload, part, extract, owns, start, _, actual, openedBody, delivers⟩ := meaning
        have taken : ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection body.content.opened_with)
              (byte body.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
          cases selection : body.content.opened_with with
          | Plaintext | Regular => simp only [selection] at delivers
          | Early => simp only [selection] at delivers; simpa only [selection, deliveryState] using delivers.2
          | HandshakeAlert =>
            simp only [selection] at delivers
            simpa only [selection, deliveryState, delivers.2.1] using delivers.2.2
        exact ⟨same, part, ⟨raw, payload, decoded, extract, owns, start, actual, taken⟩,
          inspected body part openedBody⟩

end TlsRust.RecordIntake

#print axioms TlsRust.RecordIntake.receive_record_for_delivery
