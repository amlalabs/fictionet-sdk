import TlsRustReadHeader
import TlsRustOwned
import TlsInvariant

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control record read transport write
open TlsRust.ReadHeader
open TableProofs (ok_of_spec)

namespace TlsRust.EarlySkip

variable {A B S P E : Type} {T N : Usize}

def BeforeHello (cfg : TlsEngine.Config) (c : TlsEngine.State) (r : Tls.TLSPlaintext) : Prop :=
  TlsEngine.Skippable cfg c r ∧ c.serverHello = none

/-- The ciphertext budget accepts exactly the additions that fit the engine
limit. Exceeding it, including machine overflow, preserves the read state. -/
theorem spend_budget (rx : Read A S) (width : Usize) (n total limit : Nat)
    (size : width.val = n) (max : width.val ≤ 16640) (count : rx.early_skipped_bytes.val = total)
    (budget : rx.early_skip_limit_bytes.val = limit) :
    ∃ result next, Read.spend_skip_budget rx width = ok (result, next) ∧
      match result with
      | .ForDelivery => False
      | .Skipped => total + n ≤ limit ∧ ∃ amount : U64, amount.val = total + n ∧
          next = { rx with early_skipped_bytes := amount }
      | .LimitExceeded => next = rx ∧ limit < total + n := by
  obtain ⟨bytes64, cast, castValue⟩ := ok_of_spec
    (UScalar.cast_inBounds_spec .U64 width (by scalar_tac))
  have widthCast : UScalar.cast .U64 width = bytes64 := by
    simpa only [lift, Result.ok.injEq] using cast
  have calculated := U64.checked_add_bv_spec rx.early_skipped_bytes bytes64
  cases sum : U64.checked_add rx.early_skipped_bytes bytes64 with
  | none =>
    have maximum : rx.early_skip_limit_bytes.val ≤ U64.max := by scalar_tac
    simp only [sum, count, castValue, size] at calculated
    refine ⟨.LimitExceeded, rx, ?_, rfl, by omega⟩
    simp [Read.spend_skip_budget, widthCast, lift, sum]
  | some amount =>
    simp only [sum, count, castValue, size] at calculated
    by_cases exceeds : rx.early_skip_limit_bytes.val < amount.val
    · refine ⟨.LimitExceeded, rx, ?_, rfl, ?_⟩
      · simp [Read.spend_skip_budget, widthCast, lift, sum, exceeds]
      · rwa [budget, calculated.2.1] at exceeds
    · refine ⟨.Skipped, { rx with early_skipped_bytes := amount }, ?_, ?_, amount, calculated.2.1, rfl⟩
      · simp [Read.spend_skip_budget, widthCast, lift, sum, exceeds]
      · rw [budget, calculated.2.1] at exceeds
        exact Nat.le_of_not_gt exceeds

private theorem live_skip (cfg : TlsEngine.Config) (c : TlsEngine.State) (rx : Read A S)
    (rep : ReadProjection cfg rx c) (header : Header) (raw : Tls.TLSPlaintext)
    (typed : raw.ctype = byte header.kind) (size : raw.fragment.length = header.length.val)
    (max : header.length.val ≤ 16640) (count : rx.early_skipped_bytes.val = c.earlySkipped)
    (limit : rx.early_skip_limit_bytes.val = cfg.earlySkipLimit) :
    ∃ result next, Read.skip_before_server_hello rx header = ok (result, next) ∧
      match result with
      | .ForDelivery => next = rx ∧ ¬ BeforeHello cfg c raw
      | .Skipped => BeforeHello cfg c raw ∧ c.earlySkipped + raw.fragment.length ≤ cfg.earlySkipLimit ∧
          ∃ amount : U64, amount.val = c.earlySkipped + raw.fragment.length ∧
            next = { rx with early_skipped_bytes := amount }
      | .LimitExceeded => next = rx ∧ BeforeHello cfg c raw ∧
          cfg.earlySkipLimit < c.earlySkipped + raw.fragment.length := by
  have kind : header.kind = 23#u8 ↔ raw.ctype = 23 := by
    rw [typed]
    exact (kind_eq header 23#u8).symm
  have canSkip : rx.early = .SkipBeforeServerHello ∧ header.kind = 23#u8 ↔ BeforeHello cfg c raw := by
    rw [rep.before, kind]
    unfold BeforeHello TlsEngine.Skippable
    change ((_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _) ∧ _ ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _
    tauto
  by_cases early : rx.early = .SkipBeforeServerHello ∧ header.kind = 23#u8
  · have allowed := canSkip.mp early
    obtain ⟨result, next, ran, agreed⟩ :=
      spend_budget rx header.length raw.fragment.length c.earlySkipped cfg.earlySkipLimit size.symm max count limit
    have runs : Read.skip_before_server_hello rx header = ok (result, next) := by
      simp [Read.skip_before_server_hello, early.1, early.2, ran]
    cases result with
    | ForDelivery => exact agreed.elim
    | Skipped => exact ⟨.Skipped, next, runs, allowed, agreed⟩
    | LimitExceeded => exact ⟨.LimitExceeded, next, runs, agreed.1, allowed, agreed.2⟩
  · refine ⟨.ForDelivery, rx, ?_, rfl, fun h => early (canSkip.mpr h)⟩
    cases mode : rx.early with
    | Regular | Accepted | TrialAfterServerHello => simp [Read.skip_before_server_hello, mode]
    | SkipBeforeServerHello =>
      have notApp : header.kind ≠ 23#u8 := fun h => early ⟨mode, h⟩
      simp [Read.skip_before_server_hello, mode, notApp]

def countWrite (s : Write A (Read A S)) (value : U64) : Write A (Read A S) :=
  { s with state := { s.state with early_skipped_bytes := value } }

def SkipRest (cfg : TlsEngine.Config)
    (rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop)
    (rust : Write A (Read A S)) (tickets : tickets.Tickets P T) (c : TlsEngine.State) : Prop :=
  rust.state.early_skipped_bytes.val = c.earlySkipped ∧
    rust.state.early_skip_limit_bytes.val = cfg.earlySkipLimit ∧ rest rust tickets c

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {cfg : TlsEngine.Config}
  {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

private abbrev Related := Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec

private theorem accounted
    (rep : Related (octets := octets) (rest := rest) (other := other) (cfg := cfg) (rust := rust) (spec := spec))
    (openState : rust.read = .Open s) (value : U64)
    (keep : ∀ prev cache c, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val }) :
    Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg
      { rust with read := .Open { s with state := { s.state with state := countWrite s.state.state value } } }
      { spec with connection := { spec.connection with earlySkipped := value.val } } := by
  obtain ⟨cap, space, ⟨clock, held⟩, items, queue, contents, cursor⟩ := rep
  simp only [openState] at held
  obtain ⟨active, opened, role, hello, client, server, write, owed, exporters, reading, count, limit, remaining⟩ := held
  refine ⟨cap, space, ⟨clock, active, opened, role, hello, client, server, write, owed, exporters,
    ?_, rfl, limit, keep _ _ _ remaining⟩, items, queue, contents, cursor⟩
  exact ⟨reading.regular, reading.encrypted, reading.early_key, reading.early_epoch,
    reading.accepted, reading.before, reading.after⟩

/-- Consume pre-ServerHello rejected early records exactly within the byte
budget, without touching the output queue or attempting authentication. An
exceeded budget takes the spec's fatal step. Other bodies stay owned and
unchanged for the remaining receive stages. -/
theorem receive_before_open_known_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (rep : Related (octets := octets) (rest := rest) (other := other)
      (cfg := cfg) (rust := rust) (spec := spec))
    (notifies : Control.Notifies other) (known : TlsEngine.KeysKnown k spec.connection)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (keys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (buffer : core.convert.AsRef B (Slice U8)) (wire : fictionet_core.piece.Piece B)
    (visible : Slice U8)
    (view : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer wire = ok visible) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open inst buffer rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Body header returned => header.kind ≠ 20#u8 ∧ returned = wire ∧ next = rust ∧
          spec.connection.failed = false ∧ spec.connection.readClosed = false ∧
          TlsEngine.ReadsRecords cfg spec.connection ∧ header.length.val = (bytes visible).length - 5 ∧
          TlsEngine.decodeRecord (bytes visible) = .ok (Receive.framedPlaintext header visible) ∧
          (TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection (Receive.framedPlaintext header visible)) ∨
           TlsEngine.Skippable cfg spec.connection (Receive.framedPlaintext header visible)) ∧
          ¬ BeforeHello cfg spec.connection (Receive.framedPlaintext header visible) := by
  obtain ⟨result, next, ran, checkedHeader⟩ := receive_record_header_step w k services aead inst rep notifies
    (by cases h : rust.read <;> simp only [h] at keys ⊢ <;> exact keys) buffer wire visible view
  cases result with
  | Taken => exact ⟨.Taken, next,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran], checkedHeader⟩
  | Blocked returned => exact ⟨.Blocked returned, next,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran], checkedHeader⟩
  | Body header returned =>
    obtain ⟨nonCcs, owner, same, active, opened, reading, measured, decoded, checked⟩ := checkedHeader
    subst returned
    subst next
    obtain ⟨s, openState, projection⟩ := open_projection rep active opened
    have held := rep.2.2.1.2
    simp only [openState] at held
    obtain ⟨_, _, _, _, _, _, _, _, _, _, count, limit, _⟩ := held
    let raw := Receive.framedPlaintext header visible
    have size : raw.fragment.length = header.length.val := by simpa [raw, Receive.framedPlaintext] using measured.symm
    have max : header.length.val ≤ 16640 := size ▸ (TlsEngine.decodeRecord_sound decoded).2
    obtain ⟨result, next, inspected, meaning⟩ := live_skip cfg spec.connection s.state.state.state
      projection header raw rfl size max count limit
    have unchanged : { rust with read := .Open s } = rust := by cases rust; simp_all
    cases result with
    | ForDelivery =>
      obtain ⟨rfl, later⟩ := meaning
      exact ⟨.Body header wire, rust,
        by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
          openState, inspected, unchanged],
        nonCcs, rfl, rfl, active, opened, reading, measured, decoded, checked, later⟩
    | Skipped =>
      obtain ⟨⟨skip, before⟩, fits, value, total, rfl⟩ := meaning
      let after := { spec.connection with earlySkipped := value.val }
      have discarded : TlsEngine.ReceiveRecord w k cfg spec.connection raw after [] := by
        rw [show after = { spec.connection with earlySkipped := spec.connection.earlySkipped + raw.fragment.length } from
          by simp [after, total]]
        exact .skip _ _ skip (size.symm ▸ max) (.inl before) fits
      have move := Receive.received active opened reading decoded discarded
        (by simpa [TlsEngine.queueAfter, after, active] using Control.pending_bound rep)
      refine ⟨.Taken, _, ?_, ⟨after, spec.output⟩, ?_, accounted rep openState value (fun _ _ _ => keep _ _ _ value)⟩
      · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
          openState, inspected, countWrite]
      · simpa [TlsEngine.queueAfter, after, active] using move
    | LimitExceeded =>
      obtain ⟨rfl, ⟨skip, before⟩, exceeds⟩ := meaning
      rcases Alerts.abort_agrees w k services aead inst 10#u8 rep notifies active
          (by simpa only [openState] using keys) with
        ⟨erased, effects, abort, aborted, fits, related⟩ | ⟨abort, _⟩
      · have rejected : TlsEngine.ReceiveRecord w k cfg spec.connection raw (TlsEngine.erase spec.connection) effects :=
          .skipExceeded _ _ _ _ skip (size.symm ▸ max) (.inl before) exceeds (by simpa [byte] using aborted)
        refine ⟨.Taken, erased, ?_, _, Receive.received active opened reading decoded rejected fits, related⟩
        simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
          openState, inspected, unchanged, abort]
      · refine ⟨.Blocked wire, rust, ?_, rfl, rfl, ?_⟩
        · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_before_open, ran,
            TransportSessionConnectionBWriteAReadPTOutputN.receive_before_server_hello, Transport.live_mut,
            openState, inspected, unchanged, abort]
        · have excluded := Alerts.abort_refusal_excludes w k services aead inst 10#u8 rep notifies active
            (by simpa only [openState] using keys) abort
          have plaintext : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext := by
            rcases known with prior | later
            · simp [TlsEngine.readTraffic, prior.2.2.1, prior.2.1]
            · have retry : spec.connection.phase = .retryHello :=
                skip.2.2.2.2.2.2.resolve_right (by simp [before])
              exact (later.2.1 (Or.inr (Or.inr retry))).elim
          have bad : ¬ TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection raw) := by
            simp [TlsEngine.Good, TlsEngine.recordChecks, plaintext, skip.2.2.2.2.2.1]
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
              | ccs _ _ good => exact bad good
              | plain _ _ _ _ good => exact bad good
              | encrypted _ _ _ _ _ _ _ good => exact bad good
              | badHeader _ _ _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
              | badMac _ _ _ _ good => exact bad good
              | badInner _ _ _ _ _ _ good => exact bad good
              | skip _ _ _ _ fits => exact Nat.not_le_of_lt exceeds fits
              | skipExceeded _ _ _ _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
              | exhausted _ _ _ _ aborted => exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity

/-- After a failed handshake-key trial, charge the ciphertext to the skip
budget. A refused fatal alert restores the exact received record. -/
theorem skip_after_server_hello_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (rep : Related (octets := octets) (rest := rest) (other := other)
      (cfg := cfg) (rust := rust) (spec := spec))
    (notifies : Control.Notifies other)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (keys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (original : fictionet_core.piece.Piece B) (held : Owned.RangeBorrow reader writer original)
    (edited : Slice U8) (editedWidth : edited.length = held.wire.length)
    (saved : Option (alloc.vec.Vec U8))
    (snapshot : match saved with
      | some value => value.val = held.wire.val
      | none => (spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (width : Usize) (size : width.val = raw.fragment.length)
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (skip : TlsEngine.Skippable cfg spec.connection raw)
    (trial : spec.connection.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite spec.connection.suite = some info →
      k.aeadOpen spec.connection.suite (TlsEngine.keyBytes w k spec.connection spec.connection.read info)
        (TlsEngine.nonce w k spec.connection spec.connection.read info)
        (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = none) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.skip_after_server_hello inst reader writer rust width
        (held.commit edited) saved = ok (result, next) ∧
      match result with
      | .Taken => ∃ target,
          TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked returned => returned = original ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready _ => False := by
  obtain ⟨s, openState, _⟩ := open_projection rep active opened
  have live := rep.2.2.1.2
  simp only [openState] at live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, count, limit, _⟩ := live
  have max := (TlsEngine.decodeRecord_sound decoded).2
  obtain ⟨result, rx, ran, meaning⟩ := spend_budget s.state.state.state width raw.fragment.length
    spec.connection.earlySkipped cfg.earlySkipLimit size (size ▸ max) count limit
  have unchanged : { rust with read := .Open s } = rust := by cases rust; simp_all
  cases result with
  | ForDelivery => exact meaning.elim
  | Skipped =>
    obtain ⟨fits, nextCount, total, rfl⟩ := meaning
    let after := { spec.connection with earlySkipped := nextCount.val }
    have discard : TlsEngine.ReceiveRecord w k cfg spec.connection raw after [] := by
      simpa only [after, total] using TlsEngine.ReceiveRecord.skip (w := w) (k := k) _ _
        skip max (.inr trial) fits
    have moved := Receive.received active opened reads decoded discard
      (by simpa [TlsEngine.queueAfter, after, active] using Control.pending_bound rep)
    refine ⟨.Taken, _, ?_, ⟨after, spec.output⟩, ?_,
      accounted rep openState nextCount (fun _ _ _ => keep _ _ _ nextCount)⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.skip_after_server_hello,
        Transport.live_mut, openState, ran, countWrite]
    · simpa [TlsEngine.queueAfter, after, active] using moved
  | LimitExceeded =>
    obtain ⟨rfl, exceeds⟩ := meaning
    rcases Alerts.abort_agrees w k services aead inst 10#u8 rep notifies active (by cases h : rust.read <;> simp only [h] at keys ⊢ <;> exact keys) with
      ⟨erased, effects, abort, aborted, fits, related⟩ | ⟨abort, _⟩
    · have rejected : TlsEngine.ReceiveRecord w k cfg spec.connection raw (TlsEngine.erase spec.connection) effects :=
        .skipExceeded _ _ _ _ skip max (.inr trial) exceeds (by simpa [byte] using aborted)
      refine ⟨.Taken, erased, ?_, _, Receive.received active opened reads decoded rejected fits, related⟩
      simp [TransportSessionConnectionBWriteAReadPTOutputN.skip_after_server_hello,
        TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, Transport.live_mut, openState,
        ran, unchanged, abort]
    · cases saved with
      | none =>
        obtain ⟨erased, effects, taken, _, _, _⟩ :=
          Alerts.abort_with_room w k services aead inst 10#u8 rep notifies active (by cases h : rust.read <;> simp only [h] at keys ⊢ <;> exact keys) snapshot
        rw [abort] at taken
        simp only [Result.ok.injEq, Prod.mk.injEq] at taken
        cases taken.1
      | some saved =>
        have restored := Owned.restore_saved (S := S) (P := P) (E := E) (T := T) (N := N)
          inst held edited editedWidth saved snapshot
        refine ⟨.Blocked original, rust, ?_, rfl, rfl, ?_⟩
        · simp [TransportSessionConnectionBWriteAReadPTOutputN.skip_after_server_hello,
            TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, Transport.live_mut,
            openState, ran, unchanged, abort, restored]
        · have excluded := Alerts.abort_refusal_excludes w k services aead inst 10#u8
            rep notifies active (by cases h : rust.read <;> simp only [h] at keys ⊢ <;> exact keys) abort
          rcases spec with ⟨c, pending⟩
          change c.failed = false at active
          change c.readClosed = false at opened
          have traffic : TlsEngine.readTraffic cfg c = c.read := by
            have rejected : c.earlyAccepted = false := skip.2.2.1
            simp [TlsEngine.readTraffic, rejected]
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
              | ccs _ kind _ => simp [skip.2.2.2.2.2.1] at kind
              | plain _ _ _ _ good epoch _ =>
                simp [TlsEngine.Good, TlsEngine.recordChecks, skip.2.2.2.2.2.1, epoch] at good
              | encrypted _ _ _ _ _ _ _ _ _ suite _ _ opened =>
                have failed := trial.2 _ suite
                rw [traffic] at opened
                simp [failed] at opened
              | badHeader _ _ _ _ _ wrong _ =>
                exact wrong.elim (fun no => no skip) (fun large => Nat.not_lt_of_ge max large)
              | badMac _ _ _ _ _ _ _ _ no => exact no skip
              | badInner _ _ _ _ _ _ _ _ suite opened _ _ =>
                have failed := trial.2 _ suite
                rw [traffic] at opened
                simp [failed] at opened
              | skip _ _ _ _ fits => exact Nat.not_le_of_lt exceeds fits
              | skipExceeded _ _ _ _ _ _ _ aborted =>
                exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
              | exhausted _ _ _ _ aborted =>
                exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity

end TlsRust.EarlySkip

#print axioms TlsRust.EarlySkip.receive_before_open_known_step
#print axioms TlsRust.EarlySkip.skip_after_server_hello_step
