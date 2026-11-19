import TlsRustReadBody
import TlsRustEarlySkip
import TlsRustDelivery
import TlsInvariant

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control handshake read record transport write
open fictionet_core.piece (Piece)
open TlsRust.ReadHeader (Endpoint ReadRest)
open TlsRust.EarlySkip (SkipRest countWrite BeforeHello)

namespace TlsRust.ReadBody

open TableProofs (ok_of_spec)

variable {A S : Type}

section OwnedRegular

open fictionet_core.piece (Piece)
open ReadHeader (Endpoint ReadRest)
open EarlySkip (SkipRest countWrite)

variable {B P E : Type} {T N : Usize} {cfg : TlsEngine.Config}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

theorem prepare_snapshot (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec) (notifies : Control.Notifies other)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) :
    ∃ room saved,
      TransportSessionConnectionBWriteAReadPTOutputN.room_for_any_outcome inst rust = ok room ∧
      (if room then ok none else do
        let visible ← Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader wire
        let saved ← alloc.slice.Slice.to_vec core.clone.CloneU8 visible
        ok (some saved)) = ok saved ∧
      match saved with
      | none => spec.output.length + 2 ≤ cfg.outputLimit ∧
          (spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit
      | some saved => saved.val = held.wire.val := by
  have slots := Control.output_room rep 2#usize
  have alerts := TransportProofs.alert_room_spec
    (Output.Insts.Fictionet_engine_tlsTransportSealed E) (Control.output_sealed notifies) rep
  let room := decide (spec.output.length + 2 ≤ cfg.outputLimit) &&
    decide ((spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit)
  have roomRun : TransportSessionConnectionBWriteAReadPTOutputN.room_for_any_outcome inst rust = ok room := by
    simp only [TransportSessionConnectionBWriteAReadPTOutputN.room_for_any_outcome, slots, alerts, bind_ok]
    rfl
  cases available : room with
  | true =>
    refine ⟨true, none, available ▸ roomRun, by simp, ?_⟩
    simpa only [room, Bool.and_eq_true, decide_eq_true_eq] using available
  | false =>
    obtain ⟨saved, copied, snapshot⟩ := ok_of_spec
      (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 held.wire (by intros; rfl))
    exact ⟨false, some saved, available ▸ roomRun,
      by simp [held.viewed, copied], congrArg Slice.val snapshot.symm⟩

/-- The checked-body entry point decides the copy first. The verdict of the
pure inspection then selects the continuation, over the opened buffer. -/
theorem checked_body (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec) (notifies : Control.Notifies other)
    (session : Session (Connection B (Write A (Read A S))) P T) (opened : rust.read = .Open session)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) (header : Header)
    (verdict : BodyCheck) (edited : Slice U8)
    (ran : Read.inspect_body inst session.state.state.state header held.wire = ok (verdict, edited)) :
    ∃ saved,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        (match verdict with
        | .Ready content => ok (RecordDelivery.Ready ⟨content, held.commit edited, saved⟩, rust)
        | .RejectedEarly =>
          TransportSessionConnectionBWriteAReadPTOutputN.skip_after_server_hello
            inst reader writer rust header.length (held.commit edited) saved
        | .Fatal code =>
          TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body
            inst reader writer rust code (held.commit edited) saved) ∧
      match saved with
      | none => spec.output.length + 2 ≤ cfg.outputLimit ∧
          (spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit
      | some saved => saved.val = held.wire.val := by
  obtain ⟨room, saved, roomRun, saveRun, snapshot⟩ := prepare_snapshot inst rep notifies reader writer wire held
  refine ⟨saved, ?_, snapshot⟩
  simp only [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, roomRun, bind_ok,
    saveRun, Transport.read_state, opened, held.borrowed]
  change (do
    let (verdict, changed) ← Read.inspect_body inst session.state.state.state header held.wire
    match verdict with
    | .Ready content => ok (RecordDelivery.Ready ⟨content, held.commit changed, saved⟩, rust)
    | .RejectedEarly =>
      TransportSessionConnectionBWriteAReadPTOutputN.skip_after_server_hello
        inst reader writer rust header.length (held.commit changed) saved
    | .Fatal code =>
      TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body
        inst reader writer rust code (held.commit changed) saved) = _
  rw [ran, bind_tc_ok]

/-- A fatal verdict takes its abort when the alert fits. When it does not,
the record is returned as received with the endpoint unchanged, and the
record has no transition: every outcome of the record is an abort, and no
abort fits (decision 5). -/
private theorem reject_checked (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets rest other cfg rust spec) (notifies : Control.Notifies other)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (writeKey : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (code : U8) (edited : Slice U8) (width : edited.length = held.wire.length)
    (saved : Option (alloc.vec.Vec U8))
    (snapshot : match saved with
      | none => spec.output.length + 2 ≤ cfg.outputLimit ∧
          (spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit
      | some saved => saved.val = held.wire.val)
    (fatal : FatalOnly w k cfg spec.connection raw code) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body
        inst reader writer rust code (held.commit edited) saved = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets rest other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready _ => False := by
  rcases Alerts.abort_agrees w k services aead inst code rep notifies active
      (by simpa only [openRust] using writeKey) with
    ⟨erased, effects, abort, aborted, fits, related⟩ | ⟨abort, _⟩
  · exact ⟨.Taken, erased,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort],
      _, Receive.received active opened reads decoded (fatal.1 _ _ aborted) fits, related⟩
  · cases saved with
    | none =>
      obtain ⟨next, effects, taken, _⟩ := Alerts.abort_with_room w k services aead inst code rep notifies
        active (by simpa only [openRust] using writeKey) snapshot.2
      rw [abort] at taken
      simp only [Result.ok.injEq, Prod.mk.injEq] at taken
      cases taken.1
    | some copy =>
      have restored := Owned.restore_saved (S := S) (P := P) (E := E) (T := T) (N := N) inst held edited
        width copy snapshot
      exact ⟨.Blocked wire, rust,
        by simp [TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort, restored],
        rfl, rfl, Receive.refused active opened decoded fatal.2
          (Alerts.abort_refusal_excludes w k services aead inst code rep notifies active
            (by simpa only [openRust] using writeKey) abort)⟩

theorem stage_ready (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec) (notifies : Control.Notifies other)
    (session : Session (Connection B (Write A (Read A S))) P T) (opened : rust.read = .Open session)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) (header : Header)
    (content : RecordContent) (edited : Slice U8) (width : edited.length = held.wire.length)
    (fits : 5 + content.content_bytes.val ≤ held.wire.length)
    (checked : Read.inspect_body inst session.state.state.state header held.wire = ok (.Ready content, edited)) :
    ∃ (ready : ReadyRecord B) (payload : Piece B) (part : Slice U8),
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (.Ready ready, rust) ∧ ready.content = content ∧
      ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
      payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
      payload.end.val = payload.start.val + content.content_bytes.val ∧
      Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
      bytes part = Open.segment edited 5 (5 + content.content_bytes.val) ∧
      Owned.Staged S P E T N inst reader writer cfg spec wire ready ∧
      ready = ⟨content, held.commit edited, ready.saved⟩ := by
  obtain ⟨saved, run, snapshot⟩ := checked_body inst rep notifies session opened reader writer wire held
    header _ _ checked
  obtain ⟨payload, part, extract, owns, start, stop, actual, data, peeked⟩ :=
    Owned.ready_record_content held edited width content fits
  refine ⟨⟨content, held.commit edited, saved⟩, payload, part, run, rfl, ?_, owns, start, stop, actual, ?_,
    data, ?_, rfl⟩
  · simpa only [ReadyRecord.into_content] using extract
  · simpa only [ReadyRecord.payload] using peeked
  · cases saved with
    | none => exact snapshot
    | some copy => exact Owned.restore_saved inst held edited width copy snapshot

/-- The checked plaintext path preserves the endpoint and original backing.
The narrowed body supplies the exact content of the spec's plaintext record.
The staged record carries what a later refusal needs (`Owned.Staged`). -/
theorem receive_checked_plaintext (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec) (notifies : Control.Notifies other)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (key : session.state.state.state.key = .Plaintext)
    (earlyOff : session.state.state.state.early ≠ .Accepted ∨ session.state.state.state.early_key = none)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) (header : Header)
    (extent : header.length.val + 5 = held.wire.length)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection
      (Receive.framedPlaintext header held.wire)))
    (nonCcs : byte header.kind ≠ 20) (epoch : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext) :
    ∃ ready payload part,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (.Ready ready, rust) ∧ ready.wire = wire ∧ ready.content.opened_with = .Plaintext ∧
      ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
      payload.bytes = wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
      Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
      Inspected inst session.state.state.state header held.wire ready.content part ∧
      Owned.Staged S P E T N inst reader writer cfg spec wire ready ∧
      ∀ d effects, TlsEngine.Deliver w k cfg spec.connection (byte ready.content.kind) (bytes part) d effects →
        TlsEngine.ReceiveRecord w k cfg spec.connection (Receive.framedPlaintext header held.wire) d effects := by
  let content : RecordContent := ⟨header.kind, header.length, .Plaintext, .Plaintext⟩
  let rx := session.state.state.state
  change rx.key = .Plaintext at key
  change rx.early ≠ .Accepted ∨ rx.early_key = none at earlyOff
  have inspection : Read.inspect_body inst rx header held.wire = ok (.Ready content, held.wire) := by
    cases mode : rx.early with
    | Accepted =>
      rcases earlyOff with no | withoutKey
      · exact (no mode).elim
      · simp [Read.inspect_body, mode, withoutKey, Read.inspect_regular, key, content]
    | Regular | SkipBeforeServerHello | TrialAfterServerHello =>
      all_goals simp [Read.inspect_body, mode, Read.inspect_regular, key, content]
  change Read.inspect_body inst session.state.state.state header held.wire = ok (.Ready content, held.wire) at inspection
  have room : 5 + content.content_bytes.val ≤ held.wire.length := by
    change 5 + header.length.val ≤ _
    omega
  obtain ⟨ready, body, part, staged, metadata, extract, owner, start, _, visible, peeked, view, snapshot, shape⟩ :=
    stage_ready inst rep notifies session openRust reader writer wire held header content held.wire rfl room
      inspection
  have same : ready.wire = wire := (congrArg ReadyRecord.wire shape).trans held.unchanged
  have contents : bytes part = (Receive.framedPlaintext header held.wire).fragment := by
    rw [view]
    have size : header.length.val = (bytes held.wire).length - 5 := by
      simp [bytes, Slice.length] at extent ⊢
      omega
    simp [content, Open.segment, Receive.framedPlaintext, size]
  refine ⟨ready, body, part, staged, same, congrArg RecordContent.opened_with metadata, extract,
    by rw [owner, same], start, visible, peeked, ?_, snapshot, ?_⟩
  · rw [metadata]
    exact ⟨held.wire, inspection, rfl, room, view.symm⟩
  · intro d effects delivers
    rw [metadata, contents] at delivers
    exact .plain _ _ _ _ nonCcs checked epoch delivers

/-- Compose regular record authentication with owned delivery staging. A
failed handshake trial or fatal record takes its spec transition when the
queue has room for it. When it has not, the record is returned as received
with the endpoint unchanged, and the record has no transition. A ready
result leaves the endpoint unchanged and retains the original range for
the subsequent `Deliver` operation. -/
theorem receive_checked_regular (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (notifies : Control.Notifies other)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (writeKey : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (epoch : Epoch) (traffic : Traffic A) (info : TlsEngine.SuiteInfo)
    (key : session.state.state.state.key = .Protected epoch traffic)
    (agrees : KeyAgreement w k inst spec.connection spec.connection.read info traffic)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (header : Header) (extent : header.length.val + 5 = held.wire.length)
    (size : header.length.val = raw.fragment.length) (outer : raw.ctype = 23)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection raw))
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (regular : ¬ (cfg.side = .server ∧ spec.connection.earlyAccepted = true ∧ spec.connection.earlyEnded = false))
    (afterHello : ¬ EarlySkip.BeforeHello cfg spec.connection raw) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready ready => next = rust ∧
        ready.content.opened_with = .Regular ∧ ready.content.epoch = epoch ∧
        ∃ payload part, read.ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
          payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
          payload.end.val = payload.start.val + ready.content.content_bytes.val ∧
          Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
          Inspected inst session.state.state.state header held.wire ready.content part ∧
          Owned.Staged S P E T N inst reader writer cfg spec wire ready ∧
          ∀ d effects,
            TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { spec.connection with earlySkipEnded := true })
              (byte ready.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
  have live := rep.2.2.1.2
  rw [openRust] at live
  obtain ⟨_, _, _, _, _, _, _, _, _, projection, _⟩ := live
  let rx := session.state.state.state
  change ReadHeader.ReadProjection cfg rx spec.connection at projection
  have protected_ : spec.connection.read.epoch ≠ .plaintext := by
    rw [← projection.regular, key]
    exact projection.encrypted _ _ key
  have notAccepted : rx.early ≠ .Accepted := fun h => regular (projection.accepted.mp h)
  have trial := ReadHeader.trial_iff_skippable projection raw outer afterHello
  have usesRegular : Read.inspect_body inst rx header held.wire = Read.inspect_regular inst rx header held.wire := by
    cases mode : rx.early <;> simp_all [Read.inspect_body]
  obtain ⟨⟨result, edited⟩, ran, meaning⟩ := ok_of_spec
    (inspect_regular_record w k cfg spec.connection inst rx epoch traffic key info agrees services header held.wire
      extent raw decoded checked outer protected_ regular afterHello trial)
  have width : edited.length = held.wire.length :=
    inspect_regular_length inst rx epoch traffic key _ agrees.opens held.wire header extent result edited ran
  have openedBody : Read.inspect_body inst rx header held.wire = ok (result, edited) := usesRegular.trans ran
  change Read.inspect_body inst session.state.state.state header held.wire = ok (result, edited) at openedBody
  obtain ⟨saved, run, snapshot⟩ := checked_body inst rep notifies session openRust reader writer wire held
    header result edited openedBody
  cases result with
  | Fatal code =>
    obtain ⟨outcome, next, rejected, step⟩ := reject_checked w k inst services aead rep notifies session openRust
      writeKey reader writer wire held raw decoded active opened reads code edited width saved snapshot meaning
    refine ⟨outcome, next, run.trans rejected, ?_⟩
    cases outcome with
    | Taken => exact step
    | Blocked returned => exact step
    | Ready _ => exact step.elim
  | RejectedEarly =>
    obtain ⟨_, skip, failed⟩ := meaning
    obtain ⟨outcome, next, discarded, step⟩ := EarlySkip.skip_after_server_hello_step w k services aead inst
      rep notifies keep (by simpa only [openRust] using writeKey) reader writer wire held edited width saved
      (by
        cases saved with
        | none => exact snapshot.2
        | some _ => exact snapshot)
      raw decoded header.length size active opened reads skip failed
    refine ⟨outcome, next, run.trans discarded, ?_⟩
    cases outcome with
    | Taken => exact step
    | Blocked returned => exact step
    | Ready _ => exact step.elim
  | Ready content =>
    obtain ⟨payload, path, received⟩ := meaning
    obtain ⟨picked, atEpoch, _, kept, fits, octets'⟩ := path.narrows (by omega)
    obtain ⟨ready, body, part, staged, metadata, extract, owns, start, stop, visible, peeked, bytesRead,
      staging, _⟩ := stage_ready inst rep notifies session openRust reader writer wire held header content
        edited kept fits openedBody
    refine ⟨.Ready ready, rust, staged, rfl, (congrArg RecordContent.opened_with metadata).trans picked,
      (congrArg RecordContent.epoch metadata).trans atEpoch, body, part, extract, owns, start,
      by simpa only [metadata] using stop, visible, peeked, ?_, staging, ?_⟩
    · exact ⟨edited, by simpa only [metadata] using openedBody, kept, by simpa only [metadata, kept] using fits,
        by simpa only [metadata] using bytesRead.symm⟩
    · rw [metadata]
      intro d effects step
      rw [bytesRead, octets'] at step
      exact received _ _ step

/-- The accepted-early staging result also binds the decrypted bytes to
their original owner. The chosen direction determines the only sequence
update required before content delivery. A fatal record whose alert does
not fit the queue is returned as received, and has no transition. -/
theorem receive_checked_early (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (notifies : Control.Notifies other)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (writeKey : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (early : Traffic A) (readEarly : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo)
    (earlyKey : session.state.state.state.early_key = some early)
    (earlySpec : spec.connection.earlyRead = some readEarly)
    (earlyAgreement : KeyAgreement w k inst spec.connection readEarly info early)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (header : Header) (extent : header.length.val + 5 = held.wire.length)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection raw)) (outer : raw.ctype = 23)
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (accepts : cfg.side = .server ∧ spec.connection.earlyAccepted = true ∧ spec.connection.earlyEnded = false) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready ready => next = rust ∧
        ∃ payload part,
          ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
          payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
          payload.end.val = payload.start.val + ready.content.content_bytes.val ∧
          Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
          Inspected inst session.state.state.state header held.wire ready.content part ∧
          Owned.Staged S P E T N inst reader writer cfg spec wire ready ∧
          match ready.content.opened_with with
          | .Early => ready.content.epoch = .Early ∧ ∀ d effects,
              TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { spec.connection with earlySkipEnded := true })
                (byte ready.content.kind) (bytes part) d effects →
              TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects
          | _ => False := by
  have live := rep.2.2.1.2
  rw [openRust] at live
  obtain ⟨_, _, _, _, _, _, _, _, _, projection, _⟩ := live
  let rx := session.state.state.state
  change ReadHeader.ReadProjection cfg rx spec.connection at projection
  obtain ⟨⟨result, edited⟩, ran, meaning⟩ := ok_of_spec
    (inspect_accepted_early_record w k cfg spec.connection inst rx early readEarly info
      (projection.accepted.mpr accepts) earlyKey earlySpec (projection.early_epoch _ earlySpec)
      earlyAgreement accepts services header held.wire extent raw decoded checked outer)
  change Read.inspect_body inst session.state.state.state header held.wire = ok (result, edited) at ran
  have mode : rx.early = .Accepted := projection.accepted.mpr accepts
  change session.state.state.state.early = .Accepted at mode
  have viaEarly : Read.inspect_early S inst early header.length held.wire = ok (result, edited) := by
    simpa only [Read.inspect_body, mode, earlyKey] using ran
  obtain ⟨saved, run, snapshot⟩ := checked_body inst rep notifies session openRust reader writer wire held
    header result edited ran
  cases result with
  | RejectedEarly => exact meaning.elim
  | Fatal code =>
    have width := inspect_early_length inst early _ earlyAgreement.opens held.wire header.length extent
      (.Fatal code) edited viaEarly
    obtain ⟨outcome, next, rejected, step⟩ := reject_checked w k inst services aead rep notifies session openRust
      writeKey reader writer wire held raw decoded active opened reads code edited width saved snapshot meaning
    refine ⟨outcome, next, run.trans rejected, ?_⟩
    cases outcome with
    | Taken => exact step
    | Blocked returned => exact step
    | Ready _ => exact step.elim
  | Ready content =>
    obtain ⟨payload, path⟩ := meaning
    obtain ⟨selected, epoch, _, kept, fits, octets⟩ := path.1.narrows (by omega)
    obtain ⟨ready, body, part, staged, metadata, extract, owns, start, stop, visible, peeked, bytesRead,
      staging, _⟩ := stage_ready inst rep notifies session openRust reader writer wire held header content
        edited kept fits ran
    refine ⟨.Ready ready, rust, staged, rfl, body, part, extract, owns, start, ?_, visible, peeked, ?_,
      staging, ?_⟩
    · simpa only [metadata] using stop
    · exact ⟨edited, by simpa only [metadata] using ran, kept, by simpa only [metadata, kept] using fits,
        by simpa only [metadata] using bytesRead.symm⟩
    · rw [metadata, selected]
      refine ⟨epoch, ?_⟩
      intro d effects step
      rw [bytesRead, octets] at step
      exact path.2 _ _ step

end OwnedRegular

end TlsRust.ReadBody

#print axioms TlsRust.ReadBody.receive_checked_plaintext
#print axioms TlsRust.ReadBody.receive_checked_regular
#print axioms TlsRust.ReadBody.receive_checked_early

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
  | early (early : Traffic A) (readEarly : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo) :
    r.early_key = some early → c.earlyRead = some readEarly →
    ReadBody.KeyAgreement w k inst c readEarly info early →
    (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false) → ReadKeys w k cfg inst c r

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
    ReadyRecord.payload reader ready = ok part ∧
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
prestate for the subsequent delivery step, and carry what a later refusal
needs to return the record as received (`Owned.Staged`). The reachable-state
invariant `KeysKnown` gives that reads before ServerHello are plaintext. -/
theorem receive_record_for_delivery (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (notifies : Control.Notifies other)
    (known : TlsEngine.KeysKnown k spec.connection)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (writeKeys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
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
      | .Ready ready => next = rust ∧
          Owned.Staged S P E T N inst reader writer cfg spec wire ready ∧
          ∃ part,
          ReadyForDelivery w k cfg spec.connection reader wire held.wire ready part ∧
          InspectedRecord inst reader rust wire held.wire ready part := by
  obtain ⟨stage, after, ran, result⟩ := EarlySkip.receive_before_open_known_step w k services aead inst rep
    notifies known keep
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
    have writeKey : Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection := by
      simpa only [openRust] using writeKeys
    cases readKeys s openRust with
    | plaintext key earlyOff epoch =>
      have noSkip : ¬ TlsEngine.Skippable cfg spec.connection raw := by
        intro skip
        rcases known with prior | protected_
        · exact notBefore ⟨skip, prior.2.2.2.2.2⟩
        · exact protected_.2.2 (by rw [← projection.regular, key]; rfl)
      have good := passed.resolve_right noSkip
      obtain ⟨ready, payload, part, staged, same, selection, extract, owns, start, actual, peeked, body,
        staging, delivers⟩ := ReadBody.receive_checked_plaintext (cfg := cfg) (spec := spec) w k inst rep
          notifies s openRust key earlyOff reader writer wire held header extent good nonCcsRaw epoch
      have taken : ∀ d effects,
          TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
            (byte ready.content.kind) (bytes part) d effects →
          TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
        simpa only [selection, deliveryState] using delivers
      refine ⟨.Ready ready, rust, ?_, rfl, staging, part, ⟨raw, payload, decoded, extract,
        by simpa only [same] using owns, start, actual, peeked, taken⟩, inspected ready part body⟩
      simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran, staged]
    | regular epoch traffic info key agrees regular =>
      have protected_ : (TlsEngine.readTraffic cfg spec.connection).epoch ≠ .plaintext := by
        simp only [TlsEngine.readTraffic, regular, ↓reduceIte, ← projection.regular, key]
        exact projection.encrypted _ _ key
      obtain ⟨outer, good⟩ := protected_checks spec.connection raw protected_ nonCcsRaw limit passed
      obtain ⟨ready, next, staged, meaning⟩ := ReadBody.receive_checked_regular w k inst services aead rep
        notifies keep s openRust writeKey epoch traffic info key agrees reader writer wire held raw decoded
        header extent size outer good active opened reads regular notBefore
      refine ⟨ready, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
        ran, staged], ?_⟩
      cases ready with
      | Taken => exact meaning
      | Blocked returned => exact meaning
      | Ready body =>
        obtain ⟨same, selection, _, payload, part, extract, owns, start, _, actual, peeked, openedBody,
          staging, delivers⟩ := meaning
        have taken : ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection body.content.opened_with)
              (byte body.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
          simpa only [selection, deliveryState] using delivers
        exact ⟨same, staging, part, ⟨raw, payload, decoded, extract, owns, start, actual, peeked, taken⟩,
          inspected body part openedBody⟩
    | early early readEarly info earlyKey earlySpec earlyAgreement accepts =>
      have protected_ : (TlsEngine.readTraffic cfg spec.connection).epoch ≠ .plaintext := by
        simp [TlsEngine.readTraffic, accepts.1, accepts.2.1, accepts.2.2, earlySpec,
          projection.early_epoch _ earlySpec]
      obtain ⟨outer, good⟩ := protected_checks spec.connection raw protected_ nonCcsRaw limit passed
      obtain ⟨ready, next, staged, meaning⟩ := ReadBody.receive_checked_early w k inst services aead rep
        notifies s openRust writeKey early readEarly info earlyKey earlySpec earlyAgreement reader writer
        wire held raw decoded header extent good outer active opened reads accepts
      refine ⟨ready, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery,
        ran, staged], ?_⟩
      cases ready with
      | Taken => exact meaning
      | Blocked returned => exact meaning
      | Ready body =>
        obtain ⟨same, payload, part, extract, owns, start, _, actual, peeked, openedBody, staging, delivers⟩ :=
          meaning
        have taken : ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection body.content.opened_with)
              (byte body.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
          cases selection : body.content.opened_with with
          | Plaintext | Regular => simp only [selection] at delivers
          | Early => simp only [selection] at delivers; simpa only [selection, deliveryState] using delivers.2
        exact ⟨same, staging, part, ⟨raw, payload, decoded, extract, owns, start, actual, peeked, taken⟩,
          inspected body part openedBody⟩

end TlsRust.RecordIntake

#print axioms TlsRust.RecordIntake.receive_record_for_delivery
