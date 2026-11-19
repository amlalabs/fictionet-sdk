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
      (¬ spec.output.length + 2 ≤ cfg.outputLimit →
        TransportSessionConnectionBWriteAReadPTOutputN.restore S P E T N inst reader writer
          ready.wire ready.saved = ok wire) ∧
      ready = ⟨content, held.commit edited, ready.saved⟩ := by
  obtain ⟨room, saved, roomRun, saveRun, snapshot⟩ := prepare_snapshot inst rep notifies reader writer wire held
  obtain ⟨payload, part, extract, owns, start, stop, actual, data, peeked⟩ :=
    Owned.ready_record_content held edited width content fits
  refine ⟨⟨content, held.commit edited, saved⟩, payload, part, ?_, rfl, ?_, owns, start, stop, actual, ?_, data, ?_, rfl⟩
  · simp only [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, roomRun, bind_ok,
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
    simp [checked]
  · simpa only [ReadyRecord.into_content] using extract
  · simpa only [ReadyRecord.payload] using peeked
  · intro noRoom
    cases saved with
    | none => exact (noRoom snapshot.1).elim
    | some saved => exact Owned.restore_saved inst held edited width saved snapshot

/-- The accepted-early staging result also binds the decrypted bytes to
their original owner. The chosen direction determines the only sequence
update required before content delivery. -/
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
          (¬ spec.output.length + 2 ≤ cfg.outputLimit →
            TransportSessionConnectionBWriteAReadPTOutputN.restore S P E T N inst reader writer
              ready.wire ready.saved = ok wire) ∧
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
  cases result with
  | RejectedEarly => exact meaning.elim
  | Fatal code =>
    obtain ⟨room, saved, roomRun, saveRun, snapshot⟩ :=
      prepare_snapshot inst rep notifies reader writer wire held
    have width := inspect_early_length inst early _ earlyAgreement.opens held.wire header.length extent
      (.Fatal code) edited viaEarly
    rcases Alerts.abort_agrees w k services aead inst code rep notifies active
        (by simpa only [openRust] using writeKey) with
      ⟨erased, effects, abort, aborted, fits, related⟩ | ⟨abort, _⟩
    · refine ⟨.Taken, erased, ?_, _, Receive.received active opened reads decoded (meaning _ _ aborted) fits, related⟩
      simp only [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, roomRun, bind_ok,
        saveRun, Transport.read_state, openRust, held.borrowed]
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
      simp [TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort]
    · cases saved with
      | none =>
        obtain ⟨next, effects, taken, _⟩ := Alerts.abort_with_room w k services aead inst code rep notifies active
          (by simpa only [openRust] using writeKey) snapshot.2
        rw [abort] at taken
        simp only [Result.ok.injEq, Prod.mk.injEq] at taken
        cases taken.1
      | some saved =>
        have restored := Owned.restore_saved (S := S) (P := P) (E := E) (T := T) (N := N) inst held edited width saved snapshot
        refine ⟨.Blocked wire, rust, ?_, rfl, rfl, ?_⟩
        · simp only [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, roomRun, bind_ok,
            saveRun, Transport.read_state, openRust, held.borrowed]
          simp (config := { zeta := true }) only [ran, bind_ok]
          simp [TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort, restored]
        · have excluded := Alerts.abort_refusal_excludes w k services aead inst code rep notifies active
            (by simpa only [openRust] using writeKey) abort
          have selected : TlsEngine.readTraffic cfg spec.connection = readEarly := by
            simp [TlsEngine.readTraffic, accepts.1, accepts.2.1, accepts.2.2, earlySpec]
          have epoch : readEarly.epoch = .early := projection.early_epoch _ earlySpec
          have notSkip : ¬ TlsEngine.Skippable cfg spec.connection raw := by
            intro skip
            have rejected := skip.2.2.1
            rw [accepts.2.1] at rejected
            cases rejected
          have cannotOpen : ∀ (found : TlsEngine.SuiteInfo) clear content kind,
              k.suite spec.connection.suite = some found → readEarly.sequence < 2 ^ 64 →
              k.aeadOpen spec.connection.suite (TlsEngine.keyBytes w k spec.connection readEarly found)
                (TlsEngine.nonce w k spec.connection readEarly found)
                (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = some clear →
              clear.length ≤ 16385 → TlsEngine.splitInner clear = some (kind, content) → False := by
            intro found clear content kind suite available authenticated small split
            cases Option.some.inj (suite.symm.trans earlyAgreement.suite)
            have pure := inspect_early S inst early _ earlyAgreement.opens held.wire header.length extent
            rw [viaEarly, WP.spec_ok] at pure
            cases exhausted : early.exhausted
            · have same := earlyAgreement.authenticates exhausted services held.wire raw decoded
              simp only [Primary, exhausted, Bool.false_eq_true, ↓reduceIte, same, authenticated,
                Nat.not_lt_of_ge small, split, Ready] at pure
              obtain ⟨_, impossible, _⟩ := pure
              cases impossible
            · have count : readEarly.sequence = 2 ^ 64 := by
                simpa [Sequence.count, exhausted] using earlyAgreement.count.symm
              omega
          rcases spec with ⟨c, pending⟩
          change c.failed = false at active
          change c.readClosed = false at opened
          intro target transition
          cases transition with
          | input _ _ _ _ _ step capacity =>
            cases step with
            | ignored _ stopped => simp [active, opened] at stopped
            | malformedRecord _ _ _ _ _ _ _ error _ => simp [decoded] at error
            | receive _ _ record _ _ _ _ decode received =>
              have same : record = raw := by simpa [decoded] using decode.symm
              subst record
              cases received with
              | ccs _ kind _ => simp [outer] at kind
              | plain _ _ _ _ _ plain => simp [selected, epoch] at plain
              | encrypted _ _ _ found clear content kind _ _ suite _ available authenticated small split =>
                rw [selected] at available authenticated
                exact cannotOpen found clear content kind suite available authenticated small split
              | badHeader _ _ _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
              | badMac _ _ _ _ _ _ _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
              | badInner _ _ _ _ _ _ _ _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
              | skip _ skip => exact notSkip skip
              | skipExceeded _ _ _ _ skip => exact notSkip skip
              | exhausted _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
  | Ready content =>
    obtain ⟨payload, path⟩ := meaning
    obtain ⟨selected, epoch, _, kept, fits, octets⟩ := path.1.narrows (by omega)
    obtain ⟨ready, body, part, staged, metadata, extract, owns, start, stop, visible, peeked, bytesRead, restored, _⟩ :=
      stage_ready inst rep notifies session openRust reader writer wire held header content edited kept fits ran
    refine ⟨.Ready ready, rust, staged, rfl, body, part, extract, owns, start, ?_, visible, peeked, ?_, restored, ?_⟩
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

end TlsRust.RecordIntake

