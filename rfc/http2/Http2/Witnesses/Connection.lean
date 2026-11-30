import HpackReference
import Http2.Facts.Liveness
import Http2.Witnesses.Fixtures

section

namespace Http2
open Violation
/-- §5.1.1: a server that receives HEADERS on stream 5 holds stream 3 as
skipped (closed), and stream 7 as idle. -/
example :
    (Streams.init.onRecv (.headers 5 false false none none [])).state 3 =
      .closed .skipped false false ∧
    (Streams.init.onRecv (.headers 5 false false none none [])).state 7 = .idle := by decide

/-- §5.1, §5.4.2: after this endpoint resets an open stream, the stream is
closed with the reset recorded. -/
example :
    ((Streams.init.onRecv (.headers 1 false false none none [])).onSend
      (.rstStream 1 .cancel)).state 1 = .closed (.localReset true) true false := by decide

/-- §5.1: a client stream this endpoint half-closed with END_STREAM and the
peer then closed records that END_STREAM was sent; §6.4: a later RST_STREAM
from the peer is recorded as received. -/
example :
    let ss := ((Streams.init.onSend (.headers 1 true true none none [])).onRecv
      (.data 1 true none []))
    ss.state 1 = .closed (.peerClosed true) false false ∧
      (ss.onRecv (.rstStream 1 .cancel)).resetReceived 1 = true := by decide

/-- §6.9.1: an empty END_STREAM is legal even with a negative stream window. -/
example :
    let c := { Conn.init .client exampleLimits with recvStreamDelta := fun _ => -70000 }
    dataFlowViolations c 1 0 true = [] := by decide

/-- §4.3: an indexed field with index zero is a decoding error, and so a
required connection error of type COMPRESSION_ERROR. -/
example :
    let c := { Conn.init .server exampleLimits with peerPrefaceReceived := true }
    let f := Frame.headers 1 false true none none [0x80]
    compressionViolations c (some f) = [conn .fieldBlockDecode .compressionError] := by
  decide

/-- RFC 7541 §5.1: a block the receiver's integer limits reject is a
decoding error. Index 2 fits limits that admit it and not limits that stop
at 1. -/
example :
    let c := { Conn.init .server exampleLimits with peerPrefaceReceived := true }
    let f := Frame.headers 1 false true none none [0x82]
    compressionViolations { c with hpackLimits := ⟨fun _ => 1, fun _ => 8⟩ } (some f) =
        [conn .fieldBlockDecode .compressionError] ∧
      compressionViolations c (some f) = [] := by
  decide

/-- §4.3.1: after this endpoint's reduction of SETTINGS_HEADER_TABLE_SIZE to 0
is acknowledged, a block that does not open with a size update to at most 0
is a required COMPRESSION_ERROR (RFC 7541 alone would only allow it); one
that does is accepted. -/
example :
    let c := { Conn.init .server exampleLimits with
      peerPrefaceReceived := true
      decoder := { (Hpack.Ctx.initial 4096).setLimit 0 with
        table := [⟨[0x61], [0x62]⟩] }
      sizeUpdateDue := some 0 }
    compressionViolations c (some (.headers 1 false true none none [0x82])) =
        [mayConn .fieldBlockDecode .compressionError,
          conn .missingTableSizeUpdate .compressionError] ∧
      compressionViolations c (some (.headers 1 false true none none [0x20, 0x82])) = [] := by
  decide

/-- §4.3.1: a reduction that stays at or above the current size of the
dynamic table (here empty) calls for no update under RFC 9113, so a block
without one is not a required error; RFC 7541 §4.2 still asks the encoder
for the update, so the receiver may report COMPRESSION_ERROR. -/
example :
    let x := (Hpack.Ctx.initial 4096).setLimit 1000
    let c := { Conn.init .server exampleLimits with
      peerPrefaceReceived := true
      decoder := x
      sizeUpdateDue := reductionDue (Hpack.Ctx.initial 4096) none [⟨1, 1000⟩] }
    c.sizeUpdateDue = none ∧
      compressionViolations c (some (.headers 1 false true none none [0x82])) =
        [mayConn .fieldBlockDecode .compressionError] := by
  decide

/-- RFC 7541 §4.2: a size update after a field breaks the encoder's rule;
the receiver may report COMPRESSION_ERROR or process the block. -/
example :
    let c := { Conn.init .server exampleLimits with peerPrefaceReceived := true }
    compressionViolations c (some (.headers 1 false true none none [0x82, 0x20])) =
      [mayConn .fieldBlockDecode .compressionError] := by
  decide

/-- §4.3: an encoder cannot emit the invalid HPACK index zero either. -/
example :
    let c := { Conn.init .client exampleLimits with prefaceSent := true }
    ¬ SendValid c (.headers 1 false true none none [0x80]) := by
  dsimp only
  intro allowed
  obtain ⟨hs, x', h⟩ : ∃ hs x', Hpack.EncoderAllowed (Hpack.Ctx.initial defaultHeaderTableSize)
      hs ([] ++ [0x80]) x' := allowed.2
  have reached := Hpack.Reference.contextAfter_of_encoderAllowed h
  have none : Hpack.Reference.contextAfter (Hpack.Ctx.initial defaultHeaderTableSize)
      ([] ++ [0x80]) = none := by decide
  rw [none] at reached
  cases reached

/-- §6.9.1: advertised credit does not reveal DATA already in flight;
the peer, rather than the WINDOW_UPDATE sender, checks actual overflow. -/
example :
    let c := { Conn.init .server exampleLimits with prefaceSent := true, recvConnWindow := maxWindow }
    sendViolations c (.windowUpdate 0 1) = [] := by decide

/-- §6.9.1: actual connection send-window overflow still requires an error. -/
example :
    let c := { Conn.init .server exampleLimits with sendConnWindow := maxWindow }
    windowUpdateViolations c 0 1 = [conn .windowOverflow .flowControlError] := by decide

/-- §6.9.2: a stream that became negative stays blocked at zero, unlike a
stream that merely spent all its credit. Positive credit resumes sending. -/
example :
    let c := { Conn.init .client exampleLimits with sendStreamDelta := fun _ => -10 }
    let reduced := c.applyAccepted (.settings false [⟨4, 0⟩]) 6
    let zero := reduced.applyAccepted (.windowUpdate 1 10) 4
    let positive := zero.applyAccepted (.windowUpdate 1 1) 4
    fitsWindows zero 1 0 false = false ∧ fitsWindows zero 1 0 true = true ∧
      fitsWindows positive 1 1 false = true := by decide

/-- §6.5.3, §6.9.2: repeated settings are applied in order; an intermediate
negative value followed by zero must not erase the sending restriction. -/
example :
    let c := { Conn.init .client exampleLimits with sendStreamDelta := fun _ => -10 }
    let changed := c.applyAccepted (.settings false [⟨4, 0⟩, ⟨4, 10⟩]) 12
    fitsWindows changed 1 0 false = false := by decide

/-- §6.9.2: a SETTINGS increase that makes a negative window positive does
not release the stream ("until it receives WINDOW_UPDATE frames"); the next
WINDOW_UPDATE on that stream that leaves the window positive does, and a
WINDOW_UPDATE on another stream does not. -/
example :
    let c := { Conn.init .client exampleLimits with sendStreamDelta := fun _ => -10 }
    let negative := c.applyAccepted (.settings false [⟨4, 0⟩]) 6
    let raised := negative.applyAccepted (.settings false [⟨4, 100⟩]) 6
    let other := raised.applyAccepted (.windowUpdate 3 1) 4
    let updated := other.applyAccepted (.windowUpdate 1 1) 4
    fitsWindows raised 1 1 false = false ∧ fitsWindows other 1 1 false = false ∧
      fitsWindows updated 1 1 false = true := by decide

/-- §6.5.3: frame size and concurrency must fit the same atomic settings
snapshot; neither of these snapshots permits the opening frame. -/
example :
    let c := { Conn.init .server exampleLimits with
      localAcked := { Settings.initial with maxFrameSize := 32768, maxConcurrentStreams := some 0 }
      localPending := [[⟨5, 16384⟩, ⟨3, 1⟩]] }
    let h : FrameHeader := ⟨16385, 1, 4, false, 1⟩
    c.localViews.all (fun view =>
      (sizeLimitViolations c h (some view) ++ stateViolations c .headers 1 (some view)).any
        (·.mandatory)) = true := by decide

/-- §6.5.3: an accepted stream that requires increased concurrency rules
out earlier settings snapshots, even before the SETTINGS ACK arrives. -/
example :
    let c := { Conn.init .server exampleLimits with
      peerPrefaceReceived := true
      localAcked := { Settings.initial with maxConcurrentStreams := some 0 }
      localPending := [[⟨3, 1⟩]] }
    let f := Frame.headers 1 false true none none [0x82]
    let env : Env := ⟨false, false, fun _ => false⟩
    (c.observeSettings env f.header f.payload (.accept f)).localObserved = 1 := by
  decide

/-- §4.1, §6.3, §6.8: ignored extension frames and priority signals do not
prove that an application acted on a stream. -/
example :
    ((Conn.init .server exampleLimits).applyAccepted (.unknown 10 0 99 []) 0).lastPeerStreamProcessed = 0 ∧
    ((Conn.init .server exampleLimits).applyAccepted (.priority 99 ⟨false, 0, 0⟩) 5).lastPeerStreamProcessed = 0 := by
  decide

/-- §6.8: accepting a complete field block makes it available to the
application; only actual processing raises Last-Stream-ID. -/
example :
    let c := Conn.init .server exampleLimits
    let f := Frame.headers 1 false true none none [0x82]
    let received := c.afterRecv f.header f.payload (.accept f)
    received.applicationStreams = [1] ∧ received.lastPeerStreamProcessed = 0 ∧
      (received.markProcessed 1).lastPeerStreamProcessed = 1 := by decide

/-- §6.8: an in-flight promise above a client's GOAWAY cutoff can change
compression and reservation state, but cannot become application input. -/
example :
    let c := { Conn.init .client exampleLimits with lastGoawaySent := some 0 }
    let f := Frame.pushPromise 1 true none 2 [0x82]
    (c.afterRecv f.header f.payload (.accept f)).applicationStreams = [] := by decide

/-- §7: a refused stream cannot subsequently be delivered to the application. -/
example :
    let c := { Conn.init .server exampleLimits with applicationStreams := [1] }
    (c.afterSend (.rstStream 1 .refusedStream)).applicationStreams = [] := by decide

/-- §4.3, §6.8 and RFC 7541 §3.1: an indexed field can reach the application
before END_HEADERS, while an unfinished literal alone cannot. -/
example :
    (Conn.init .server exampleLimits).applicationStream (.headers 1 false false none none [0x82]) = some 1 ∧
    (Conn.init .server exampleLimits).applicationStream (.headers 1 false false none none [0x40]) = none := by decide

/-- §7: REFUSED_STREAM cannot retract application processing already done. -/
example :
    let c := { Conn.init .server exampleLimits with
      prefaceSent := true
      streams := Streams.init.onRecv (.headers 1 false true none none [0x82])
      processedStreams := [1] }
    sendViolations c (.rstStream 1 .refusedStream) = [.refusedAfterProcessing] := by decide

/-- §5.1.1, §6.8: discarded new streams still advance identifier allocation;
a lower unused identifier cannot subsequently be opened. -/
example :
    let c := { Conn.init .server exampleLimits with lastGoawaySent := some 3 }
    let f := Frame.headers 5 false true none none [0x82]
    let discarded := c.afterRecv f.header f.payload .discard
    discarded.streamState 3 = .closed .skipped false false ∧
      discarded.streams.activeCount .client = 0 ∧
      stateViolations discarded .headers 3 = [conn .unexpectedStreamId .protocolError] := by decide

namespace Examples

/-- RFC 9113 section 6.9.2: the worked negative-window example. -/
example :
    let c := { Conn.init .client exampleLimits with
      prefaceSent := true
      streams := Streams.init.onSend (.headers 1 false true none none [])
      sendStreamDelta := fun _ => -61440 }
    let next := c.applyAccepted (.settings false [⟨4, 16384⟩]) 6
    (next.peerSettings.initialWindowSize : Int) + next.sendStreamDelta 1 = -45056 := by decide

example : Conn.Step environment serverStart validPreface serverAfterMagic :=
  .magicValid rfl rfl

/-- A malformed magic string cannot take that successful transition. -/
example : ¬ Conn.Step environment serverStart invalidPreface serverAfterMagic := by
  intro h
  cases h

example : startupRun.Conforms := by
  have noReceive (q : Frame → Bool) (n : Nat) : startupRun.received q n = 0 := by
    have emptyEvent (k : Nat) : (startupRun.event k).accepted = none := by
      cases k <;> rfl
    unfold Conn.Run.received
    simp only [emptyEvent]
    induction n with
    | zero => rfl
    | succ n ih => simpa [sumBelow] using ih
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨0, by rw [noReceive]; exact Nat.zero_le _⟩
  · intro payload i
    exact ⟨0, by rw [noReceive]; exact Nat.zero_le _⟩
  · intro i h
    cases i <;> contradiction

/-- A client run cannot start with DATA instead of its SETTINGS preface. -/
example : ¬ ∃ run : Conn.Run,
    run.role = .client ∧ run.event 0 = .send (.data 1 true none [1]) := by
  rintro ⟨run, role, first⟩
  have step := run.step 0
  rw [run.start, role, first] at step
  have allowed {c c' : Conn} {env : Env} {f : Frame}
      (h : Conn.Step env c (.send f) c') : SendValid c f := by
    cases h with
    | send valid => exact valid
  have invalid : sendViolations (Conn.init .client exampleLimits) (.data 1 true none [1]) ≠ [] := by
    decide
  exact invalid (show sendViolations (Conn.init .client exampleLimits) _ = [] from (allowed step).1)

end Examples
end Http2

end

section

set_option autoImplicit false
namespace Http2.Properties.Liveness
open Http2 Http2.Properties.Progress
section Witness
open Http2.Properties.RunWitness
/-- The liveness theorem applied to the witness: every PING the server sends
is answered. -/
example (n : Nat) :
    ∃ j, server.sent (fun f => f == .ping false pingData) n ≤
      server.received (fun f => f == .ping true pingData) j :=
  ping_answered server_to_client client_to_server rfl run_repliesSent (jit_promptly _)
    (jit_promptly _) pingData n

end Witness
end Http2.Properties.Liveness

end
