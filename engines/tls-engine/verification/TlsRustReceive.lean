import TlsRustAlerts
import TlsEngineFacts

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control transport record write

namespace TlsRust.Receive

variable {B A S P E : Type} {T N : Usize}
  {rust : Alerts.Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}
  {cfg : TlsEngine.Config}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A S → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect}

private theorem peer_window {p : Progress B} {state : TlsEngine.State}
    (side : Control.Side.spec p.side = cfg.side)
    (first : p.first_hello.isSome = state.firstHello.isSome)
    (client : p.client_finished = state.clientFinished)
    (server : p.server_finished = state.serverFinished) :
    Progress.peer_ccs_window p ⦃ b => b = true ↔ TlsEngine.ccsWindow cfg state ⦄ := by
  cases h : p.side <;> simp only [h, Control.Side.spec] at side <;>
    simp [Progress.peer_ccs_window, TlsEngine.ccsWindow, TlsEngine.peerFinished, h,
      ← side, first, client, server]
  all_goals cases state.firstHello.isSome <;> simp

private theorem byte_eq_one (value : U8) : byte value = 1 ↔ value = 1#u8 := by
  constructor
  · intro eq
    have h := congrArg UInt8.toNat eq
    simp only [byte_toNat] at h
    exact UScalar.eq_of_val_eq h
  · rintro rfl
    rfl

private theorem ccs_payload {wire : Slice U8} (len : wire.val.length = 6) :
    Slice.index_usize wire 5#usize ⦃ b => b = 1#u8 ↔ (bytes wire).drop 5 = [1] ⦄ := by
  obtain ⟨a, b, c, d, e, f, items⟩ : ∃ a b c d e f, wire.val = [a, b, c, d, e, f] := by
    cases h : wire.val with
    | nil => simp_all
    | cons k tail =>
      rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
      all_goals simp_all
  unfold Slice.index_usize
  simp [items, bytes, byte_eq_one]

/-- The translated CCS check accepts precisely the permitted window and payload. -/
theorem checks_ccs (inst : Aead A) (wire : Slice U8)
    (rep : Control.Related octets rest other cfg rust spec) (opened : spec.connection.readClosed = false)
    (active : spec.connection.failed = false) :
    TransportSessionConnectionBWritePTOutputN.valid_peer_ccs inst rust wire ⦃ valid =>
      valid = true ↔ TlsEngine.ccsWindow cfg spec.connection ∧ (bytes wire).drop 5 = [1] ⦄ := by
  unfold TransportSessionConnectionBWritePTOutputN.valid_peer_ccs
  have plus : 5#usize + 1#usize = ok 6#usize := by
    obtain ⟨total, run, value⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := 5#usize) (y := 1#usize) (by scalar_tac))
    have eq : total = 6#usize := by scalar_tac
    simpa [eq] using run
  simp only [record.HEADER, plus, bind_ok]
  by_cases len : wire.val.length = 6
  · have eq : Slice.len wire = 6#usize := by scalar_tac
    rw [ite_eq_right (show ¬ (Slice.len wire != 6#usize) = true by simp [eq])]
    step with ccs_payload len as ⟨value, payload⟩
    by_cases one : value = 1#u8
    · have dataOk := payload.mp one
      have read := rep.2.2.1.2
      cases held : rust.read with
      | Closed s => simp [held, opened] at read
      | Failed =>
        rw [held] at read
        have contradiction := congrArg TlsEngine.State.failed read
        simp [TlsEngine.erase, active] at contradiction
      | Open s =>
        rw [held] at read
        obtain ⟨side, first, client, server, _⟩ := read.2.2
        have hello : s.state.progress.first_hello.isSome = spec.connection.firstHello.isSome := by
          simpa using congrArg Option.isSome first
        simpa [one, held, Transport.read_state, dataOk] using peer_window side hello client server
    · simp [one, mt payload.mpr one]
  · have wrong : (bytes wire).drop 5 ≠ [1] := by
      intro eq
      have size := congrArg List.length eq
      simp [bytes] at size
      apply len
      omega
    simp [len, wrong]

/-- Interpret a framed record's outer type, version and fragment. -/
def framedPlaintext (header : Header) (wire : Slice U8) : Tls.TLSPlaintext :=
  ⟨byte header.kind, UInt16.ofNat header.version.val, (bytes wire).drop 5⟩

private theorem framed_ccs {header : Header} {wire : Slice U8} (ccs : header.kind = 20#u8) :
    (framedPlaintext header wire).ctype = 20 := by simp [framedPlaintext, ccs, byte]

private theorem ccs_checks {r : Tls.TLSPlaintext} {state : TlsEngine.State}
    (kind : r.ctype = 20) (valid : TlsEngine.ccsWindow cfg state ∧ r.fragment = [1]) :
    TlsEngine.Good (TlsEngine.recordChecks cfg state r) := by
  apply (TlsEngine.fault_eq_none _).mp
  simp [TlsEngine.recordChecks, kind, TlsEngine.fault, valid.1, valid.2]

private theorem bad_ccs_checks {r : Tls.TLSPlaintext} {state : TlsEngine.State}
    (kind : r.ctype = 20) (invalid : ¬ (TlsEngine.ccsWindow cfg state ∧ r.fragment = [1])) :
    TlsEngine.fault (TlsEngine.recordChecks cfg state r) = some 10 := by
  simp [TlsEngine.recordChecks, kind, TlsEngine.fault, invalid]

theorem received {w : TlsEngine.Codec} {k : TlsEngine.Crypto}
    {wire : Tls.Bytes} {r : Tls.TLSPlaintext} {d : TlsEngine.State} {effects : List TlsEngine.Effect}
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection) (decode : TlsEngine.decodeRecord wire = .ok r)
    (receive : TlsEngine.ReceiveRecord w k cfg spec.connection r d effects)
    (room : (TlsEngine.queueAfter spec.connection d spec.output effects).length ≤ cfg.outputLimit) :
    TlsEngine.Transition w k cfg spec (.input (.record wire)) .silent
      ⟨d, TlsEngine.queueAfter spec.connection d spec.output effects⟩ := by
  rcases spec with ⟨c, pending⟩
  change c.failed = false at active
  exact TlsEngine.Transition.input c d pending effects (.record wire)
    (.receive c d wire r effects active opened reads decode receive) room

/-- A record whose every outcome is an abort has no transition while no
abort fits the queue: the refused record waits (decision 5; RFC 8446
sections 5.3 and 6.2). -/
theorem refused {w : TlsEngine.Codec} {k : TlsEngine.Crypto}
    {wire : Tls.Bytes} {r : Tls.TLSPlaintext}
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (decode : TlsEngine.decodeRecord wire = .ok r)
    (aborts : ∀ d effects, TlsEngine.ReceiveRecord w k cfg spec.connection r d effects →
      ∃ a, TlsEngine.Abort w k cfg spec.connection a d effects)
    (excluded : ∀ a d effects, TlsEngine.Abort w k cfg spec.connection a d effects →
      cfg.outputLimit < (TlsEngine.queueAfter spec.connection d spec.output effects).length) :
    ∀ target, ¬ TlsEngine.Transition w k cfg spec (.input (.record wire)) .silent target := by
  rcases spec with ⟨c, pending⟩
  change c.failed = false at active
  change c.readClosed = false at opened
  intro target transition
  cases transition with
  | input _ _ _ _ _ step capacity =>
    cases step with
    | ignored _ stopped => simp [active, opened] at stopped
    | malformedRecord _ _ _ _ _ _ _ error _ => simp [decode] at error
    | receive _ _ record _ _ _ _ decoded received =>
      have same : record = r := by simpa [decode] using decoded.symm
      subst record
      obtain ⟨a, aborted⟩ := aborts _ _ received
      exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity

/-- The record prefix implements ignored records, framing failures and compatibility CCS.
A refusal preserves both state and input; a non-CCS body is returned intact for the
next receive stage. -/
theorem receive_record_prefix_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other)
    (keys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (buffer : core.convert.AsRef B (Slice U8)) (wire : fictionet_core.piece.Piece B)
    (visible : Slice U8)
    (view : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer wire = ok visible) :
    ∃ result next,
      TransportSessionConnectionBWritePTOutputN.receive_record_prefix inst buffer rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Body header returned => header.kind ≠ 20#u8 ∧ returned = wire ∧ next = rust ∧
          spec.connection.failed = false ∧ spec.connection.readClosed = false ∧
          TlsEngine.ReadsRecords cfg spec.connection ∧ header.length.val = (bytes visible).length - 5 ∧
          TlsEngine.decodeRecord (bytes visible) = .ok (framedPlaintext header visible) := by
  obtain ⟨intake, next, ran, checked⟩ := Alerts.receive_envelope_step w k services aead inst rep notifies keys
    buffer wire visible view
  cases intake with
  | Taken => exact ⟨.Taken, next, by simp [TransportSessionConnectionBWritePTOutputN.receive_record_prefix, ran], checked⟩
  | Blocked returned =>
    exact ⟨.Blocked returned, next, by simp [TransportSessionConnectionBWritePTOutputN.receive_record_prefix, ran], checked⟩
  | Body header returned =>
    obtain ⟨owner, same, active, opened, reads, size, decode⟩ := checked
    subst returned
    subst next
    by_cases ccs : header.kind = 20#u8
    · have outer := framed_ccs (wire := visible) ccs
      obtain ⟨valid, validated, agrees⟩ := TableProofs.ok_of_spec (checks_ccs inst visible rep opened active)
      cases valid with
      | true =>
        have checks := ccs_checks outer (agrees.mp rfl)
        have take := received (w := w) (k := k) (spec := spec) active opened reads decode
          (.ccs _ _ outer checks)
          (by simpa [TlsEngine.queueAfter, active] using Control.pending_bound rep)
        refine ⟨.Taken, rust, ?_, spec, ?_, rep⟩
        · simp [TransportSessionConnectionBWritePTOutputN.receive_record_prefix, ran,
            TransportSessionConnectionBWritePTOutputN.receive_compatibility, ccs, view, validated]
        · simpa [TlsEngine.queueAfter, active] using take
      | false =>
        have fault := bad_ccs_checks outer (fun passed => Bool.noConfusion (agrees.mpr passed))
        rcases Alerts.abort_agrees w k services aead inst 10#u8 rep notifies active keys with
          ⟨erased, effects, abort, aborted, fits, related⟩ | ⟨abort, impossible⟩
        · have receive : TlsEngine.ReceiveRecord w k cfg spec.connection (framedPlaintext header visible)
              (TlsEngine.erase spec.connection) effects :=
            .badHeader _ _ _ _ _ fault (Or.inl (fun skip => by
              have impossible : (framedPlaintext header visible).ctype = 23 := skip.2.2.2.2.2.1
              rw [outer] at impossible
              contradiction)) (by simpa [byte] using aborted)
          refine ⟨.Taken, erased, ?_, _, received active opened reads decode receive fits, related⟩
          simp [TransportSessionConnectionBWritePTOutputN.receive_record_prefix, ran,
            TransportSessionConnectionBWritePTOutputN.receive_compatibility, ccs, view, validated, abort]
        · refine ⟨.Blocked wire, rust, ?_, rfl, rfl, ?_⟩
          · simp [TransportSessionConnectionBWritePTOutputN.receive_record_prefix, ran,
              TransportSessionConnectionBWritePTOutputN.receive_compatibility, ccs, view, validated, abort]
          · rcases spec with ⟨c, pending⟩
            change c.failed = false at active
            change c.readClosed = false at opened
            have excluded := Alerts.abort_refusal_excludes w k services aead inst 10#u8
              rep notifies active keys abort
            intro target transition
            cases transition with
            | input _ _ _ _ _ step capacity =>
              cases step with
              | ignored _ ignored => simp [active, opened] at ignored
              | malformedRecord _ _ _ _ _ _ _ error _ => simp [decode] at error
              | receive _ _ record _ _ _ _ decoded received =>
                have same : record = framedPlaintext header visible := by
                  simpa [decode, framedPlaintext] using decoded.symm
                subst record
                cases received with
                | ccs _ _ good =>
                  have := (TlsEngine.fault_eq_none _).mpr good
                  simp [fault] at this
                | plain _ _ _ nonCcs => exact nonCcs outer
                | encrypted _ _ _ _ _ _ _ _ kind => simp [outer] at kind
                | badHeader _ _ code _ otherFault _ aborted =>
                  have same : code = 10 := by simpa [fault] using otherFault.symm
                  subst code
                  exact Nat.not_le_of_lt (impossible _ _ aborted) capacity
                | badMac _ _ _ _ _ kind => simp [outer] at kind
                | badInner _ _ _ _ _ _ _ kind => simp [outer] at kind
                | skip _ skip => simp [TlsEngine.Skippable, outer] at skip
                | skipExceeded _ _ _ skip => simp [TlsEngine.Skippable, outer] at skip
                | exhausted _ _ _ sequence aborted =>
                  exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
    · have notCcs : header.kind.val ≠ 20 := fun same => ccs (UScalar.eq_of_val_eq same)
      exact ⟨.Body header wire, rust, by simp [TransportSessionConnectionBWritePTOutputN.receive_record_prefix, ran,
        TransportSessionConnectionBWritePTOutputN.receive_compatibility, notCcs],
        ccs, rfl, rfl, active, opened, reads, size, decode⟩

end TlsRust.Receive
