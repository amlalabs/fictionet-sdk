import Http2EngineSpec
import ByteStream
import HttpSemantics
import Http1ByteStream

/-!
# The HTTP/2 engine agrees with its neighbors

Spec-done check 3: every output a layer emits is an input the neighboring
layer accepts and handles, in the neighbor's own Lean types.

Below the engine:
* `ByteStream.Credit` (core/verification/byte-stream-spec) is the shared
  flow-control account. The engine's window arithmetic is shown to be that
  account's (`flow_control_agrees`), including the sender's window history.
* `HttpSpec.ByteStream` (engines/http1/verification/Http1ByteStream.lean) is
  the transport service contract in this tree: grants, writes, receive
  leases, clean end and failure. `agrees_with_byte_stream` maps every
  `Outgoing` to service actions the contract accepts, and every service
  result to an engine input the engine accepts.

Above the engine: `HttpSemantics` (specs/http-semantics).
`agrees_with_http_semantics` shows the engine's field rules are that
package's rules on the same octets, and maps every notice to its message
alphabet. The request regressions exercise TE casing and URI paths.
CONNECT tunnel notices instead map to the byte-stream service. The current
shared HTTP endpoint consumes complete messages, not incremental notices;
`streamed_data_endpoint_rejects` states this remaining interface gap.

The octet types differ: the engine and HPACK use `UInt8`, the two neighbors
use the wire prelude's `Wire.Byte` (Aeneas `U8`). `sem` is the conversion,
with its inverse `eng`; the frame codec already converts the same way
(`Http2.beBytes`).
-/

namespace Http2Spec.Interface.Agreement

open ByteStream (Credit)

/-! ## Octets -/

/-- An engine octet as a wire-prelude octet. -/
def sem (b : UInt8) : Wire.Byte := ⟨b.toBitVec⟩

/-- A wire-prelude octet as an engine octet. -/
def eng (b : Wire.Byte) : UInt8 := UInt8.ofBitVec b.bv

@[simp] theorem eng_sem (b : UInt8) : eng (sem b) = b := rfl
@[simp] theorem sem_eng (b : Wire.Byte) : sem (eng b) = b := rfl

theorem sem_injective : Function.Injective sem := fun a b h => by
  have := congrArg eng h
  simpa using this

@[simp] theorem sem_val (b : UInt8) : (sem b).val = b.toNat := rfl

/-- Octet strings, converted octet by octet. -/
def semBytes (bs : Bytes) : Wire.Bytes := bs.map sem
def engBytes (bs : Wire.Bytes) : Bytes := bs.map eng

@[simp] theorem engBytes_semBytes (bs : Bytes) : engBytes (semBytes bs) = bs := by
  simp [engBytes, semBytes, Function.comp_def]
@[simp] theorem semBytes_engBytes (bs : Wire.Bytes) : semBytes (engBytes bs) = bs := by
  simp [engBytes, semBytes, Function.comp_def]
@[simp] theorem semBytes_length (bs : Bytes) : (semBytes bs).length = bs.length := by
  simp [semBytes]

/-! ## Flow control is the shared credit account (RFC 9113 section 6.9) -/

/-- An HTTP/2 window as a credit account: the window is what is available. -/
def window (w : Int) : Credit := ⟨w, 0⟩

@[simp] theorem window_available (w : Int) : (window w).available = w := by
  simp [window, Credit.available]

/-- RFC 9113 section 6.9: the largest window, in both specs. -/
theorem max_window : MaxWindow = 2 ^ 31 - 1 := rfl

/-- RFC 9113 section 6.9.1: the engine's sender rule for a DATA frame is the
    credit account's `MaySend` on the stream window and on the connection
    window, for windows not held back, under the reading that the empty
    END_STREAM frame may be sent with no space. -/
theorem dataAllowed_iff_maySend (sw cw : Int) (bytes padding : Nat) (last : Bool) :
    DataAllowed sw cw bytes padding last = true ↔
      (window sw).MaySend .allowed false (bytes + padding) last ∧
      (window cw).MaySend .allowed false (bytes + padding) last := by
  cases last <;>
    simp only [DataAllowed, Credit.MaySend, Credit.Allows, Credit.available, window] <;>
    simp <;> omega

/-- RFC 9113 sections 6.9.1 and 7: the frame the engine's receiver treats
    as FLOW_CONTROL_ERROR is the frame the credit account says exceeds a
    window. -/
theorem dataRefused_iff_exceededBy (sw cw : Int) (bytes padding : Nat) (last : Bool) :
    DataAllowed sw cw bytes padding last = false ↔
      (window sw).ExceededBy (bytes + padding) last ∨
      (window cw).ExceededBy (bytes + padding) last := by
  cases last <;>
    simp only [DataAllowed, Credit.ExceededBy, Credit.available, window] <;>
    simp <;> omega

/-- RFC 9113 section 6.9.1: debiting a received frame is `charge`. -/
theorem receiveDebit_iff_charge (before after : Int) (bytes padding : Nat) :
    ReceiveDebit before after bytes padding ↔
      after = ((window before).charge (bytes + padding)).available := by
  simp only [ReceiveDebit, Credit.available_charge, window_available]

/-- RFC 9113 sections 6.9 and 6.9.1: a WINDOW_UPDATE the engine accepts is a
    nonzero increment the credit account grants; FLOW_CONTROL_ERROR is the
    grant refused at 2^31-1. -/
theorem windowError_iff_grant (before : Int) (more : Nat) :
    (WindowError before more = none ↔
      0 < more ∧ more ≤ MaxWindow ∧ ((window before).grant more MaxWindow).isSome = true) ∧
    (WindowError before more = some .flowControlError ↔
      0 < more ∧ more ≤ MaxWindow ∧ (window before).grant more MaxWindow = none) := by
  unfold WindowError Credit.grant
  simp only [window_available]
  constructor <;> (repeat' split) <;> simp_all <;> omega

/-- RFC 9113 section 6.9.1: the window after an accepted WINDOW_UPDATE is
    the granted account's. -/
theorem windowIncrease_iff_grant (before after : Int) (more : Nat) :
    WindowIncrease before after more ↔
      0 < more ∧ more ≤ MaxWindow ∧
        ∃ w, (window before).grant more MaxWindow = some w ∧ w.available = after := by
  unfold WindowIncrease Credit.grant
  simp only [window_available]
  constructor
  · rintro ⟨pos, small, rfl, fits⟩
    refine ⟨pos, small, ⟨(window before).limit + more, (window before).used⟩, ?_, ?_⟩
    · split
      · omega
      · rfl
    · simp [Credit.available, window]
  · rintro ⟨pos, small, w, granted, rfl⟩
    split at granted
    · cases granted
    · cases granted
      refine ⟨pos, small, ?_, ?_⟩
      all_goals simp [Credit.available, window]
      omega

/-- RFC 9113 section 6.9.2: a SETTINGS_INITIAL_WINDOW_SIZE change is the
    credit account's `shift`, refused past 2^31-1 and allowed to go negative. -/
theorem initialWindowChange_iff_shift (before after : Int) (old new : Nat) :
    InitialWindowChange before after old new ↔
      new ≤ MaxWindow ∧
        ∃ w, (window before).shift old new MaxWindow = some w ∧ w.available = after := by
  unfold InitialWindowChange Credit.shift
  simp only [window_available]
  constructor
  · rintro ⟨small, rfl, fits⟩
    refine ⟨small, ⟨(window before).limit + new - old, (window before).used⟩, ?_, ?_⟩
    · split
      · omega
      · rfl
    · simp [Credit.available, window]
  · rintro ⟨small, w, shifted, rfl⟩
    split at shifted
    · cases shifted
    · cases shifted
      refine ⟨small, ?_, ?_⟩
      all_goals simp [Credit.available, window]
      omega

/-- RFC 9113 section 6.9.2: the engine accepts a new initial window exactly
    when every maintained stream window can be shifted, and then each of
    them is the shifted account. -/
theorem settingsWindow_iff_shift (c : Connection) (new : Nat) :
    (SettingsAllowed c new ↔ new ≤ MaxWindow ∧
      ∀ id, SendMaintained (c.streams id).state = true →
        ((window (c.streams id).sendWindow).shift
          c.peerSettings.initialWindowSize new MaxWindow).isSome = true) ∧
    ∀ id, SendMaintained (c.streams id).state = true →
      ∀ w, (window (c.streams id).sendWindow).shift
          c.peerSettings.initialWindowSize new MaxWindow = some w →
        ((SettingsWindow c new).streams id).sendWindow = w.available := by
  refine ⟨?_, ?_⟩
  · unfold SettingsAllowed Credit.shift
    simp only [window_available]
    constructor
    · rintro ⟨small, fits⟩
      refine ⟨small, fun id kept => ?_⟩
      have := fits id kept
      split
      · omega
      · rfl
    · rintro ⟨small, fits⟩
      refine ⟨small, fun id kept => ?_⟩
      have := fits id kept
      split at this
      · cases this
      · omega
  · intro id kept w shifted
    unfold Credit.shift at shifted
    split at shifted
    · cases shifted
    · cases shifted
      rw [settingsWindow_stream]
      simp [kept, Credit.available, window]

/-- RFC 9113 section 6.9.2: "A sender MUST track the negative flow-control
    window and MUST NOT send new flow-controlled frames until it receives
    WINDOW_UPDATE frames that cause the flow-control window to become
    positive." The credit account keeps that state (`awaitsPositive`) and
    refuses every DATA frame, under either reading of the empty END_STREAM
    frame, on a window that is positive again but still held back. The
    receiver's history-free helper `DataAllowed` looks only at the windows,
    so using it alone as the sender's check would allow the frame. The
    sender uses `SendDataAllowed` to retain the required history. -/
theorem window_only_rule_differs (c : Credit.EmptyEndStream) (w : Int) (n : Nat) (last : Bool)
    (positive : 0 < w) (fits : (n : Int) ≤ w) :
    DataAllowed w w n 0 last = true ∧ ¬ (window w).MaySend c true n last := by
  refine ⟨?_, ?_⟩
  · simp only [DataAllowed, Nat.add_zero]
    simp; omega
  · simp only [Credit.MaySend, window_available]
    simp; omega

/-- The sender includes the history required by section 6.9.2, and agrees
    with the shared account for every history state, not only fresh windows. -/
theorem sendDataAllowed_iff_maySend (s : Stream) (cw : Int)
    (bytes padding : Nat) (last : Bool) :
    SendDataAllowed s cw bytes padding last = true ↔
      (window s.sendWindow).MaySend .allowed s.sendAwaitsPositive (bytes + padding) last ∧
      (window cw).MaySend .allowed false (bytes + padding) last := by
  cases flag : s.sendAwaitsPositive <;> cases last <;>
    simp [SendDataAllowed, DataAllowed, Credit.MaySend, Credit.Allows, window,
      Credit.available, flag] <;> omega

/-- A SETTINGS increase can make a negative window positive without
    releasing the WINDOW_UPDATE gate. -/
theorem settings_increase_keeps_gate :
    let c : Connection := {
      role := .client
      peerSettings := { initialWindowSize := 10 }
      streams := Records.arbitrary fun _ => { state := .opened, sendWindow := -1, sendAwaitsPositive := true } }
    let next := SettingsWindow c 20
    (next.streams 1).sendWindow = 9 ∧ (next.streams 1).sendAwaitsPositive = true ∧
      SendDataAllowed (next.streams 1) next.sendWindow 1 0 false = false := by
  decide +kernel

/-- An accepted WINDOW_UPDATE with a positive result releases that gate. -/
theorem window_update_releases_gate :
    let c : Connection := { role := .client, streams := Records.arbitrary fun _ =>
      { state := .opened, sendWindow := -1, sendAwaitsPositive := true } }
    let next := (HandleFrame {} c .receive 1 (.windowUpdate 2)).2
    (next.streams 1).sendWindow = 1 ∧ (next.streams 1).sendAwaitsPositive = false ∧
      SendDataAllowed (next.streams 1) next.sendWindow 1 0 false = true := by
  decide +kernel

/-- The empty END_STREAM exception remains available while the stream has
    no space, including a negative window awaiting WINDOW_UPDATE. -/
theorem held_empty_end_allowed (s : Stream) (cw : Int) (empty : s.sendWindow ≤ 0) :
    SendDataAllowed s cw 0 0 true = true := by
  simp [SendDataAllowed, DataAllowed, empty]

/-- The engine's flow control and `ByteStream.Credit` state the same rules
    for windows that are not held back: the send rule, the receive error,
    the debit, WINDOW_UPDATE and its 2^31-1 bound, and the SETTINGS shift. -/
theorem flow_control_agrees :
    (∀ sw cw bytes padding last, DataAllowed sw cw bytes padding last = true ↔
      (window sw).MaySend .allowed false (bytes + padding) last ∧
      (window cw).MaySend .allowed false (bytes + padding) last) ∧
    (∀ sw cw bytes padding last, DataAllowed sw cw bytes padding last = false ↔
      (window sw).ExceededBy (bytes + padding) last ∨
      (window cw).ExceededBy (bytes + padding) last) ∧
    (∀ before after bytes padding, ReceiveDebit before after bytes padding ↔
      after = ((window before).charge (bytes + padding)).available) ∧
    (∀ before more, WindowError before more = none ↔
      0 < more ∧ more ≤ MaxWindow ∧ ((window before).grant more MaxWindow).isSome = true) ∧
    (∀ before after more, WindowIncrease before after more ↔
      0 < more ∧ more ≤ MaxWindow ∧
        ∃ w, (window before).grant more MaxWindow = some w ∧ w.available = after) ∧
    (∀ before after old new, InitialWindowChange before after old new ↔
      new ≤ MaxWindow ∧
        ∃ w, (window before).shift old new MaxWindow = some w ∧ w.available = after) ∧
    (∀ s cw bytes padding last, SendDataAllowed s cw bytes padding last = true ↔
      (window s.sendWindow).MaySend .allowed s.sendAwaitsPositive (bytes + padding) last ∧
      (window cw).MaySend .allowed false (bytes + padding) last) :=
  ⟨dataAllowed_iff_maySend, dataRefused_iff_exceededBy, receiveDebit_iff_charge,
    fun before more => (windowError_iff_grant before more).1, windowIncrease_iff_grant,
    initialWindowChange_iff_shift, sendDataAllowed_iff_maySend⟩

#print axioms flow_control_agrees
#print axioms window_only_rule_differs
#print axioms sendDataAllowed_iff_maySend
#print axioms settings_increase_keeps_gate
#print axioms window_update_releases_gate
#print axioms held_empty_end_allowed

/-! ## The transport service below (RFC 9113 sections 3.4, 5.4.1 and 9.1)

`HttpSpec.ByteStream` is one direction of an established byte stream: a
write needs a grant, received octets come under a lease, a direction ends
cleanly or fails. The engine's driver uses the send direction for what
`poll` gives and the receive direction for `read`. -/

/-- The service calls the driver makes on the send direction for what `poll`
    gave, with the results the service gives when it has room. Octets take a
    grant of exactly their length, then one write. Closing the transport
    finishes the direction, so the GOAWAY written before it is delivered
    first (RFC 9113 section 5.4.1). Nothing to send is no call. -/
def sendCalls (d : HttpSpec.ByteStream.Direction) :
    Outgoing → List (HttpSpec.ByteStream.Action × HttpSpec.ByteStream.Result)
  | .idle => []
  | .octets bs =>
    [(.grant bs.length, .granted (HttpSpec.ByteStream.fresh d) bs.length),
     (.write (HttpSpec.ByteStream.fresh d) (semBytes bs), .written)]
  | .close => [(.finish, .finished)]

/-- The octets `poll` hands to the service. -/
def sentOctets : Outgoing → Wire.Bytes
  | .octets bs => semBytes bs
  | _ => []

/-- The engine input that reports a service result, by the call it answers.
    A write that was taken, and a finish, drain the head of the wire queue.
    A write refused after shutdown or failure, the end of the receive
    direction (clean or failed) and a failure all tell the engine the
    transport is gone. A grant, a returned grant and a release change
    nothing in the engine. Received octets go to `read`, not to `step`. -/
def resultInput : HttpSpec.ByteStream.Action → HttpSpec.ByteStream.Result → Option Input
  | .write _ _, .written => some .drainWire
  | .finish, .finished => some .drainWire
  | .write _ _, .returned => some .transportLost
  | .pollEnd, .ended _ => some .transportLost
  | .fail _, .failed => some .transportLost
  | _, _ => none

/-- RFC 9113 section 4.1: a frame is at least its nine header octets. -/
theorem encode_ne_nil (f : Frame) : Http2.encode f ≠ [] := by
  simp [Http2.encode, Http2.encodeHeader]

/-- Every transmission `poll` gives as octets has at least one octet, so the
    grant and the write the service requires to be nonempty are. -/
theorem poll_octets_nonempty {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (reachable : e.Reachable cfg s) (bs : Bytes) (polled : e.poll s = .octets bs) :
    bs ≠ [] := by
  have pending := h.poll cfg s reachable
  rw [polled] at pending
  unfold Pending at pending
  split at pending
  · cases pending.1
  · cases pending.1
  · rename_i t _ _
    obtain ⟨out, same, octets⟩ := pending
    cases same
    intro empty
    have tail : out = [] := (List.append_eq_nil_iff.mp empty).2
    subst tail
    unfold TransmissionOctets at octets
    split at octets
    · exact encode_ne_nil _ octets.1.symm
    · exact octets
    · obtain ⟨_, _, fs, _, frames, _, written⟩ := octets
      simp only [BlockFrames] at frames
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := frames
      simp only [List.flatMap_cons] at written
      exact encode_ne_nil _ (List.append_eq_nil_iff.mp written.symm).1
    · obtain ⟨_, _, fs, _, frames, _, written⟩ := octets
      simp only [BlockFrames] at frames
      obtain ⟨_, _, _, _, _, _, rfl⟩ := frames
      simp only [List.flatMap_cons] at written
      exact encode_ne_nil _ (List.append_eq_nil_iff.mp written.symm).1

/-- The service accepts what `poll` gives. On a send direction that is open
    with no grant outstanding and room for the octets, the calls of
    `sendCalls` are a run of the service, and the octets the service has
    accepted grow by exactly the octets polled, in order. Closing needs no
    room and seals the direction. -/
theorem outgoing_accepted (d : HttpSpec.ByteStream.Direction) (o : Outgoing)
    (nonempty : ∀ bs, o = .octets bs → bs ≠ [])
    (ready : ∀ bs, o = .octets bs →
      d.sealed = false ∧ d.failure = none ∧ d.grant = none ∧
      HttpSpec.ByteStream.charged d + bs.length ≤ d.capacity ∧
      d.nextLease < HttpSpec.ByteStream.leaseLimit) :
    ∃ d', HttpSpec.ByteStream.Run d (sendCalls d o) d' ∧
      d'.accepted = d.accepted ++ sentOctets o ∧
      (o = .close → d'.sealed = true) ∧ (o = .idle → d' = d) := by
  cases o with
  | idle => exact ⟨d, .nil d, by simp [sentOctets], nofun, fun _ => rfl⟩
  | close =>
    exact ⟨{ d with sealed := true }, .cons (.finish d) (.nil _), by simp [sentOctets],
      fun _ => rfl, nofun⟩
  | octets bs =>
    obtain ⟨unsealed, live, free, room, leases⟩ := ready bs rfl
    have some : 0 < bs.length := List.length_pos_iff.mpr (nonempty bs rfl)
    refine ⟨_, .cons (.grant d bs.length unsealed live free some room leases)
      (.cons (.write _ (HttpSpec.ByteStream.fresh d) bs.length (semBytes bs) rfl unsealed live
        (by simpa using some) (by simp)) (.nil _)), rfl, nofun, nofun⟩

/-- The engine accepts every input that reports a service result, in every
    state: none of them is a local submission that can be refused as busy. -/
theorem result_admitted (options : Options) (s : State) (a : HttpSpec.ByteStream.Action)
    (r : HttpSpec.ByteStream.Result) (input : Input) (reported : resultInput a r = some input) :
    admitted options s input = true := by
  have cases : input = .drainWire ∨ input = .transportLost := by
    unfold resultInput at reported
    split at reported <;> simp_all
  rcases cases with rfl | rfl <;> rfl

/-- RFC 9113 section 5.4.1 and 9.1: the end of the transport, clean or
    failed, closes the engine's connection: it sends and receives nothing
    more (`closed_transport_sends_nothing`, `closed_transport_receives_nothing`). -/
theorem transport_end_handled (options : Options) (s : State) :
    (advance options s .transportLost).engine.transportClosed = true ∨
      (advance options s .transportLost).engine.failure.isSome = true := by
  by_cases closed : s.engine.transportClosed = true <;>
    cases failure : s.engine.failure <;>
    simp [advance, admitted, Input.localSubmission, proposed, Input.peerDriven, attempted,
      baseAdvance, Advance, TransportLost, closed, failure]

/-- A read consumes at least one octet and never more than the service
    delivered, so the receive lease can be released and the next call makes
    progress (RFC 9113 sections 3.4 and 4.1). -/
theorem read_consumes {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (reachable : e.Reachable cfg s) (bs : Bytes) (input : Input) (n : Nat)
    (taken : e.read s bs = some (input, n)) : 0 < n ∧ n ≤ bs.length := by
  cases rejected : MagicRejected (e.view s) bs with
  | true =>
    rw [h.magic cfg s bs reachable rejected] at taken
    cases taken
    have some : bs ≠ [] := by
      rintro rfl
      simp [MagicRejected] at rejected
    have length : 0 < bs.length := List.length_pos_iff.mpr some
    have magic : Http2.clientMagic.length = 24 := by decide
    omega
  | false =>
    obtain ⟨_, _, _, ⟨within, sized⟩, _⟩ := h.read cfg s bs input n reachable rejected taken
    refine ⟨?_, within⟩
    rcases sized with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega

/-- Interface agreement with the byte stream below, for every engine that
    meets the obligations, at every reachable state.

    Down: what `poll` gives is service calls the contract accepts, on any
    send direction with room, and the service's accepted octets grow by
    exactly the polled octets. Up: every service result that concerns the
    engine is an input the engine accepts; the end of the transport closes
    the connection; received octets go through `read`, which consumes
    between one octet and all that were delivered. -/
theorem agrees_with_byte_stream {σ : Type} {e : Engine σ} (h : Obligations e) (cfg : Config)
    (s : σ) (reachable : e.Reachable cfg s) :
    (∀ d : HttpSpec.ByteStream.Direction,
      (∀ bs, e.poll s = .octets bs →
        d.sealed = false ∧ d.failure = none ∧ d.grant = none ∧
        HttpSpec.ByteStream.charged d + bs.length ≤ d.capacity ∧
        d.nextLease < HttpSpec.ByteStream.leaseLimit) →
      ∃ d', HttpSpec.ByteStream.Run d (sendCalls d (e.poll s)) d' ∧
        d'.accepted = d.accepted ++ sentOctets (e.poll s) ∧
        (e.poll s = .close → d'.sealed = true) ∧ (e.poll s = .idle → d' = d)) ∧
    (∀ a r input, resultInput a r = some input → (e.step s input).1 = true) ∧
    (∀ why, resultInput .pollEnd (.ended why) = some .transportLost) ∧
    ((e.view (e.step s .transportLost).2).engine.transportClosed = true ∨
      (e.view (e.step s .transportLost).2).engine.failure.isSome = true) ∧
    (∀ bs input n, e.read s bs = some (input, n) → 0 < n ∧ n ≤ bs.length) := by
  refine ⟨fun d ready => outgoing_accepted d (e.poll s)
      (fun bs polled => poll_octets_nonempty h cfg s reachable bs polled) ready,
    ?_, fun _ => rfl, ?_, fun bs input n => read_consumes h cfg s reachable bs input n⟩
  · intro a r input reported
    obtain ⟨options, accepted, _⟩ := h.step cfg s input reachable
    rw [← accepted]
    exact result_admitted options (e.view s) a r input reported
  · obtain ⟨options, _, advanced⟩ := h.step cfg s .transportLost reachable
    rw [← advanced]
    exact transport_end_handled options (e.view s)

#print axioms agrees_with_byte_stream

/-! ## HTTP semantics above (RFC 9113 section 8, RFC 9110)

`HttpSemantics` states the field and message rules HTTP/1, HTTP/2 and
HTTP/3 share, over `Wire.Bytes`. The engine states its own copies over
`UInt8` (`fieldValid`, `ordered`, `classify`). These are compared on the
same octets. -/

/-- An engine field as an `HttpSemantics` field: the same octets. -/
def field (f : Field) : HttpSemantics.Field := ⟨semBytes f.name, semBytes f.value⟩

/-- A decoded field section as `HttpSemantics` sees it. -/
def fields (fs : List Field) : List HttpSemantics.Field := fs.map field

/-- Pseudo-fields become control data. Ordinary field lines keep their
    application order and their original octets. -/
def ordinaryFields (fs : List Field) : List HttpSemantics.Field :=
  fields (fs.filter fun f => !pseudo f)

def requestHead (fs : List Field) : Option HttpSemantics.RequestHead :=
  (one fs ":method").map fun method =>
    ⟨semBytes method, (one fs ":scheme").map semBytes,
      (Layers.targetAuthority fs).map semBytes, (one fs ":path").map semBytes,
      ordinaryFields fs⟩

def responseHead (fs : List Field) : Option HttpSemantics.ResponseHead := do
  let raw ← one fs ":status"
  let status ← HttpSemantics.parseStatus (semBytes raw)
  return ⟨status, ordinaryFields fs⟩

def receiveSide : Role → HttpSemantics.Side
  | .server => .request
  | .client => .response

/-- The connection manager consumes connection events. Loss fans out to the
    streams whose message completion is uncertain. CONNECT data uses its
    separate byte stream. -/
def exchangeDeliveries (role : Role) (n : Notice) : List HttpSemantics.ExchangeDelivery :=
  let fs := n.fields.getD []
  let side := receiveSide role
  match n.event with
  | .request id => ((requestHead fs).map fun h => ⟨id, none, .request h⟩).toList
  | .promised id parent => ((requestHead fs).map fun h => ⟨id, some parent, .request h⟩).toList
  | .informational id status => [⟨id, none, .informational ⟨status, ordinaryFields fs⟩⟩]
  | .response id => ((responseHead fs).map fun h => ⟨id, none, .response h⟩).toList
  | .data id _ => [⟨id, none, .data side (semBytes n.content)⟩]
  | .trailers id => [⟨id, none, .trailers side (fields fs)⟩]
  | .endStream id => [⟨id, none, .endMessage side⟩]
  | .reset id code => [⟨id, none, .failed ⟨.stream, code.toNat, false⟩⟩]
  | .transportLost ids => ids.map fun id => ⟨id, none, .transportLost⟩
  | _ => []

theorem exchange_request_delivered (role : Role) (n : Notice) (id : Nat) (method : Bytes)
    (event : n.event = .request id) (methodField : one (n.fields.getD []) ":method" = some method) :
    ∃ h, exchangeDeliveries role n = [⟨id, none, .request h⟩] ∧
      h.method = semBytes method ∧
      h.authority = (Layers.targetAuthority (n.fields.getD [])).map semBytes ∧
      h.fields = ordinaryFields (n.fields.getD []) ∧
      (HttpSemantics.Exchange.accept {} ⟨id, none, .request h⟩).isSome = true := by
  simp [exchangeDeliveries, event, requestHead, methodField, HttpSemantics.Exchange.accept]

theorem exchange_response_delivered (role : Role) (n : Notice) (id status : Nat) (raw : Bytes)
    (event : n.event = .response id) (statusField : one (n.fields.getD []) ":status" = some raw)
    (statusParsed : HttpSemantics.parseStatus (semBytes raw) = some status)
    (valid : HttpSemantics.statusValid status = true)
    (final : HttpSemantics.informational status = false) :
    ∃ h, exchangeDeliveries role n = [⟨id, none, .response h⟩] ∧ h.status = status ∧
      h.fields = ordinaryFields (n.fields.getD []) ∧
      (HttpSemantics.Exchange.accept {} ⟨id, none, .response h⟩).isSome = true := by
  simp [exchangeDeliveries, event, responseHead, statusField, statusParsed,
    HttpSemantics.Exchange.accept, valid, final]

theorem exchange_data_delivered (role : Role) (s : State) (input : Input) (id n : Nat) :
    exchangeDeliveries role (notice s input (.data id n)) =
      [⟨id, none, .data (receiveSide role) (semBytes ((s.content id).take n))⟩] := rfl

/-- A request accepted by the actual engine yields the same method and
    target at the application boundary, with pseudo-fields removed. -/
theorem exchange_run_request :
    let s : State := { engine := { role := .server, prefaceReceived := true } }
    let fs : List Field := [⟨ascii ":method", ascii "GET"⟩, ⟨ascii ":scheme", ascii "https"⟩,
      ⟨ascii ":authority", ascii "example.com"⟩, ⟨ascii ":path", ascii "/x?q"⟩,
      ⟨ascii "accept", ascii "text/plain"⟩]
    let next := advance {} s (.receive (.headers 1 true true none none []) (some fs))
    next.events.flatMap (exchangeDeliveries .server) = [⟨1, none, .request
      ⟨HttpSemantics.ascii "GET", some (HttpSemantics.ascii "https"),
        some (HttpSemantics.ascii "example.com"), some (HttpSemantics.ascii "/x?q"),
        [⟨HttpSemantics.ascii "accept", HttpSemantics.ascii "text/plain"⟩]⟩⟩] := by
  decide +kernel

/-- Every octet is the engine form of its number. -/
theorem byte_cases (p : UInt8 → Prop) (all : ∀ n : Fin 256, p (UInt8.ofNat n.val)) (b : UInt8) :
    p b := by
  have := all ⟨b.toNat, b.toNat_lt⟩
  simpa using this

/-- RFC 9110 section 5.6.2: the engine's token octets are `tchar`. -/
theorem tokenByte_eq_tchar (b : UInt8) : tokenByte b = HttpSemantics.tchar (sem b) :=
  byte_cases (fun b => tokenByte b = HttpSemantics.tchar (sem b)) (by decide +kernel) b

/-- RFC 9113 section 8.2.1: the engine's uppercase test is `upper`. -/
theorem upper_eq (b : UInt8) :
    (decide (65 ≤ b.toNat) && decide (b.toNat ≤ 90)) = HttpSemantics.upper (sem b) := rfl

/-- RFC 9110 section 5.5: the engine's field-value octets are field-vchar,
    obs-text, SP and HTAB. -/
theorem valueByte_eq (b : UInt8) :
    (b == 9 || decide (32 ≤ b.toNat) && b != 127) =
      (HttpSemantics.fieldVchar (sem b) || HttpSemantics.wsp (sem b)) :=
  byte_cases (fun b => (b == 9 || decide (32 ≤ b.toNat) && b != 127) =
    (HttpSemantics.fieldVchar (sem b) || HttpSemantics.wsp (sem b))) (by decide +kernel) b

/-- RFC 9110 section 5.6.3: the engine's whitespace test is `wsp`. -/
theorem wsp_eq (b : UInt8) : (b == 32 || b == 9) = HttpSemantics.wsp (sem b) :=
  byte_cases (fun b => (b == 32 || b == 9) = HttpSemantics.wsp (sem b)) (by decide +kernel) b

/-- RFC 9113 section 8.3: the colon that starts a pseudo-header name. -/
theorem pseudo_eq (f : Field) : pseudo f = HttpSemantics.pseudo (field f).name := by
  unfold pseudo HttpSemantics.pseudo field semBytes
  cases f.name with
  | nil => rfl
  | cons b rest =>
    simp only [List.head?_cons, List.map_cons]
    exact byte_cases (fun b => (some b == some (58 : UInt8)) =
      (some (sem b) == some (Wire.byte 58))) (by decide +kernel) b

/-- RFC 9113 sections 8.2 and 8.2.1, RFC 9110 sections 5.1 and 5.5: the
    engine's field check is `HttpSemantics.sentField` for HTTP/2, the full
    token and field-value grammar with lowercase names, on received fields
    too. This is the validation section 8.2.1 recommends beyond its
    mandatory minimum (`SectionChoices.fullH2Validation`). -/
theorem fieldValid_eq_sentField (f : Field) :
    fieldValid f = HttpSemantics.sentField .http2 (field f) := by
  have colon : ∀ b : UInt8, HttpSemantics.pseudo [sem b] = true → HttpSemantics.upper (sem b) = false :=
    fun b => byte_cases (fun b => HttpSemantics.pseudo [sem b] = true →
      HttpSemantics.upper (sem b) = false) (by decide +kernel) b
  have ps := pseudo_eq f
  unfold fieldValid HttpSemantics.sentField HttpSemantics.multiplexName HttpSemantics.fieldName
    HttpSemantics.fieldValue HttpSemantics.fieldChars
  simp only [← ps]
  have value : f.value.all (fun b => b == 9 || decide (32 ≤ b.toNat) && b != 127) =
      (field f).value.all (fun b => HttpSemantics.fieldVchar b || HttpSemantics.wsp b) := by
    simp [field, semBytes, List.all_map, Function.comp_def, valueByte_eq]
  have first : (f.value.head?.any fun b => b == 32 || b == 9) =
      (field f).value.head?.any HttpSemantics.wsp := by
    simp [field, semBytes, List.head?_map, Option.any_map, wsp_eq]
  have last : (f.value.getLast?.any fun b => b == 32 || b == 9) =
      (field f).value.getLast?.any HttpSemantics.wsp := by
    simp [field, semBytes, List.getLast?_map, Option.any_map, wsp_eq]
  rw [value, first, last]
  have nameRule : ∀ tail : Bytes,
      (!tail.isEmpty && tail.all (fun b => tokenByte b && !(decide (65 ≤ b.toNat) && decide (b.toNat ≤ 90)))) =
        ((!(semBytes tail).isEmpty && (semBytes tail).all HttpSemantics.tchar) &&
          !(semBytes tail).any HttpSemantics.upper) := by
    intro tail
    induction tail with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons, semBytes,
        List.map_cons, List.any_cons, tokenByte_eq_tchar, upper_eq] at ih ⊢
      cases rest with
      | nil => simp
      | cons c more =>
        simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.map_cons] at ih
        rw [ih]
        cases HttpSemantics.tchar (sem b) <;> cases HttpSemantics.upper (sem b) <;> simp
  cases isPseudo : pseudo f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [nameRule f.name]
    simp only [field, Bool.and_assoc]
  | true =>
    simp only [↓reduceIte]
    rw [nameRule (f.name.drop 1)]
    have head : (semBytes f.name).any HttpSemantics.upper =
        (semBytes (f.name.drop 1)).any HttpSemantics.upper := by
      unfold pseudo at isPseudo
      cases names : f.name with
      | nil => rfl
      | cons b rest =>
        rw [names] at isPseudo
        have plain := colon b (by
          simp only [List.head?_cons] at isPseudo
          revert isPseudo
          exact byte_cases (fun b => (some b == some (58 : UInt8)) = true →
            HttpSemantics.pseudo [sem b] = true) (by decide +kernel) b)
        simp [semBytes, plain]
    simp only [field, semBytes, List.map_drop] at head ⊢
    rw [head]
    simp only [Bool.and_assoc]

#print axioms fieldValid_eq_sentField

/-! ### Request regressions

`classify` uses `HttpSemantics.sectionValid` for RFC 9113 sections 8.2.2
and 8.3.1. Each regression is a decoded request on a new server stream. -/

/-- A field from two ASCII strings. -/
def asciiField (fieldName value : String) : Field := ⟨ascii fieldName, ascii value⟩

/-- RFC 9113 section 8.2.2 and RFC 9110 section 10.1.4: TE may be present
    in a request with no value other than "trailers", and TE members are
    case-insensitive. `HttpSemantics` accepts `te: Trailers`; the engine
    accepts the same case-insensitive TE list. -/
theorem te_case_accepted :
    let fs := [asciiField ":method" "GET", asciiField ":scheme" "https", asciiField ":path" "/",
      asciiField ":authority" "example.com", asciiField "te" "Trailers"]
    classify { role := .server } false 1 false fs = .request false false none ∧
    HttpSemantics.sectionValid .http2 .request (fun _ => false) (fun _ => false) (fields fs) = true := by
  decide +kernel

/-- RFC 9113 section 8.3.1: ":path" "MUST NOT be empty for "http" or
    "https" URIs". For another scheme an empty path is allowed, and
    `HttpSemantics` and the engine both accept it. -/
theorem empty_path_accepted :
    let fs := [asciiField ":method" "GET", asciiField ":scheme" "foo", asciiField ":path" "",
      asciiField ":authority" "example.com"]
    classify { role := .server } false 1 false fs = .request false false none ∧
    HttpSemantics.sectionValid .http2 .request (fun _ => false) (fun _ => false) (fields fs) = true := by
  decide +kernel

/-- RFC 9113 sections 8.3 and 8.3.1: ":path" carries the path and query of
    the target URI, and a request with an invalid pseudo-header field is
    malformed. `HttpSemantics` rejects a path with a space; the engine only
    applies the same URI grammar and rejects it. -/
theorem path_octets_rejected :
    let fs := [asciiField ":method" "GET", asciiField ":scheme" "https", asciiField ":path" "/a b",
      asciiField ":authority" "example.com"]
    classify { role := .server } false 1 false fs = .malformed ∧
    HttpSemantics.sectionValid .http2 .request (fun _ => false) (fun _ => false) (fields fs) = false := by
  decide +kernel

/-! ### Notices are the HTTP layer's message alphabet -/

/-- RFC 9113 section 8.1: the part of an HTTP message a notice carries, in
    `HttpSemantics.MessagePart`: a decoded header section, DATA content
    without padding, or the trailer section. -/
def messagePart (n : Notice) : Option HttpSemantics.MessagePart :=
  match n.event with
  | .request _ | .response _ | .informational _ _ | .promised _ _ =>
    some (.headers (fields (n.fields.getD [])))
  | .data _ _ => some (.data (semBytes n.content))
  | .trailers _ => some (.trailers (fields (n.fields.getD [])))
  | _ => none

/-- RFC 9113 sections 5.4.3 and 8.1: the framing evidence a notice gives, in
    `HttpSemantics.Completion`: END_STREAM completes the message, loss of
    the transport is a transport error and never a clean end. -/
def completion (n : Notice) : Option HttpSemantics.Completion :=
  match n.event with
  | .endStream _ => some ⟨0, false, true, false, false⟩
  | .transportLost _ => some ⟨0, false, false, false, true⟩
  | _ => none

/-- RFC 9113 sections 5.4.1, 5.4.2 and 7: the error a notice reports, in
    `HttpSemantics.MessageError`, with the wire error code. A connection
    error closes the connection. -/
def messageError (n : Notice) : Option HttpSemantics.MessageError :=
  match n.event with
  | .reset _ e => some ⟨.stream, e.toNat, false⟩
  | .error e => some ⟨.connection, e.toNat, true⟩
  | .goaway _ e => if e == .noError then none else some ⟨.connection, e.toNat, false⟩
  | .malformed _ _ .resourceLimit => some ⟨.connection, Http2.ErrorCode.toNat .enhanceYourCalm, true⟩
  | _ => none

/-- CONNECT tunnel traffic belongs to the established byte-stream service,
    not to the HTTP message body. Its octets and terminal failure remain
    distinct; the tunnel driver supplies the receive lease. -/
def tunnelResult (lease : HttpSpec.ByteStream.Lease) (n : Notice) :
    Option HttpSpec.ByteStream.Result :=
  match n.event with
  | .tunnelData _ _ => some (.data lease (semBytes n.content))
  | .tunnelFin _ => some (.ended .normal)
  | .tunnelReset _ => some (.ended (.failed .reset))
  | _ => none

/-- The connection manager takes lifecycle, settings and audit notices
    (RFC 9113 sections 5.1, 6.5, 6.7, 6.8). -/
def connectionNotice (n : Notice) : Bool :=
  match n.event with
  | .opened _ | .closed _ | .goaway _ _ | .pingAck _ | .settings _ _
  | .encoderSettings _ | .decoderSettings _ | .malformed .. => true
  | _ => false

def rejection (n : Notice) : Option (Nat × Nat × FieldRejection) :=
  match n.event with
  | .malformed id octets reason => some (id, octets, reason)
  | _ => none

/-- Every notice the engine can queue has a place above: a message part, a
    completion, an error, an audit entry, or the connection manager. -/
theorem notice_covered (n : Notice) :
    (messagePart n).isSome = true ∨ (completion n).isSome = true ∨
      (messageError n).isSome = true ∨ (tunnelResult ⟨0, 0⟩ n).isSome = true ∨
      connectionNotice n = true := by
  unfold messagePart completion messageError tunnelResult connectionNotice
  cases n.event <;> simp

/-- The octets of a message part are the notice's own: converting back gives
    the content the engine queued, with no padding (RFC 9113 section 6.1). -/
theorem data_part_content (n : Notice) (bs : Wire.Bytes)
    (part : messagePart n = some (.data bs)) : engBytes bs = n.content := by
  unfold messagePart at part
  split at part <;>
    first
    | (simp only [Option.some.injEq, HttpSemantics.MessagePart.data.injEq] at part
       subst part
       simp)
    | simp at part

/-- Every ordinary field-head notice retains the decoded application
    fields, including the promised request and informational response. -/
theorem head_notice_payload (s : State) (f : Frame) (fs : List Field) (e : Event)
    (head : (match e with
      | .request _ | .response _ | .informational .. | .promised .. => true
      | _ => false) = true) :
    messagePart (notice s (.receive f (some fs)) e) =
      some (.headers (fields (applicationFields fs))) := by
  cases e <;> simp_all [notice, messagePart]

/-- The dedicated trailer notice carries the terminal field section. -/
theorem trailer_notice_payload (id : Nat) (fs : List Field) :
    messagePart ⟨.trailers id, some (applicationFields fs), []⟩ =
      some (.trailers (fields (applicationFields fs))) := rfl

/-- The DATA notice is exactly the delivered prefix of the stream buffer. -/
theorem data_notice_payload (s : State) (input : Input) (id n : Nat) :
    messagePart (notice s input (.data id n)) =
      some (.data (semBytes ((s.content id).take n))) := rfl

/-- Tunnel data, clean FIN and reset are delivered to the tunnel byte
    stream with distinct service results and unchanged octets. -/
theorem tunnel_notices_payload (lease : HttpSpec.ByteStream.Lease) (s : State)
    (input : Input) (id n : Nat) :
    tunnelResult lease (notice s input (.tunnelData id n)) =
      some (.data lease (semBytes ((s.content id).take n))) ∧
    tunnelResult lease (notice s input (.tunnelFin id)) = some (.ended .normal) ∧
    tunnelResult lease (notice s input (.tunnelReset id)) = some (.ended (.failed .reset)) := by
  exact ⟨rfl, rfl, rfl⟩

/-- END_STREAM is complete multiplexed framing; transport loss by itself
    is not. Reset codes retain their protocol value and stream scope. -/
theorem terminal_notices (id : Nat) (code : ErrorCode) (uncertain : List Nat) :
    (completion ⟨.endStream id, none, []⟩).any HttpSemantics.streamComplete = true ∧
    (completion ⟨.transportLost uncertain, none, []⟩).any HttpSemantics.streamComplete = false ∧
    messageError ⟨.reset id code, none, []⟩ = some ⟨.stream, code.toNat, false⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-! ### What the HTTP layer sends -/

/-- An `HttpSemantics` field as an engine field: the same octets. -/
def unfield (f : HttpSemantics.Field) : Field := ⟨engBytes f.name, engBytes f.value⟩

@[simp] theorem field_unfield (f : HttpSemantics.Field) : field (unfield f) = f := by
  simp [field, unfield]

def requestFields (h : HttpSemantics.RequestHead) : List Field :=
  let pseudoField := fun (key : String) (v : Option Wire.Bytes) =>
    v.toList.map (fun b => Hpack.Field.mk (ascii key) (engBytes b))
  pseudoField ":method" (some h.method) ++ pseudoField ":scheme" h.scheme ++
    pseudoField ":authority" h.authority ++ pseudoField ":path" h.path ++ h.fields.map unfield

def responseFields (h : HttpSemantics.ResponseHead) : List Field :=
  asciiField ":status" (toString h.status) :: h.fields.map unfield

/-- The adapter submits the shared content octets to the existing HTTP/2
    admission checks. The driver splits DATA to fit the flow-control windows. -/
def exchangeInput (id : Nat) : HttpSemantics.ExchangeCommand → Option Input
  | .request h last => some (.sendHeaders id last (requestFields h))
  | .informational h =>
    if HttpSemantics.informational h.status && h.status != 101 then
      some (.sendHeaders id false (responseFields h))
    else none
  | .response h last =>
    if HttpSemantics.statusValid h.status && !HttpSemantics.informational h.status then
      some (.sendHeaders id last (responseFields h))
    else none
  | .data bytes last => some (.sendData id last none (engBytes bytes))
  | .trailers fs => some (.sendHeaders id true (fs.map unfield))

theorem exchange_input_data (id : Nat) (bs : Wire.Bytes) (last : Bool) :
    ∃ bytes, exchangeInput id (.data bs last) = some (.sendData id last none bytes) ∧
      semBytes bytes = bs := ⟨engBytes bs, rfl, semBytes_engBytes bs⟩

theorem exchange_input_status_kind (id : Nat) (h : HttpSemantics.ResponseHead) (last : Bool) :
    (exchangeInput id (.informational h)).isSome =
      (HttpSemantics.informational h.status && h.status != 101) ∧
    (exchangeInput id (.response h last)).isSome =
      (HttpSemantics.statusValid h.status && !HttpSemantics.informational h.status) := by
  constructor <;> simp only [exchangeInput] <;> split
  all_goals
    rename_i checked
    first
    | exact checked.symm
    | exact (Bool.eq_false_iff.mpr checked).symm

/-- An informational response and a successful CONNECT response leave the
    HTTP/2 stream open for the final response or tunnel, respectively. -/
def leavesStreamOpen : HttpSemantics.MessageKind → Bool
  | .request _ => false
  | .response method status => HttpSemantics.informational status ||
      (method == HttpSemantics.ascii "CONNECT" && HttpSemantics.successful status)

/-- RFC 9113 section 8.1: the engine calls that send one message the HTTP
    layer generated (`HttpSemantics.SentMessage`) on a stream: its header
    section, its content, then its trailer section, END_STREAM on the last.
    The driver splits content further to fit the flow-control windows. -/
def sendInputs (stream : Nat) (kind : HttpSemantics.MessageKind)
    (m : HttpSemantics.SentMessage) : List Input :=
  [.sendHeaders stream (!leavesStreamOpen kind && m.content.isEmpty && m.trailers.isEmpty)
    (m.headers.map unfield)] ++
  (if m.content.isEmpty then [] else
    [.sendData stream m.trailers.isEmpty none (engBytes m.content)]) ++
  (if m.trailers.isEmpty then [] else [.sendHeaders stream true (m.trailers.map unfield)])

/-- An informational response cannot close the stream before its final
    response. A successful CONNECT response keeps its tunnel usable. -/
theorem send_response_keeps_stream (stream status : Nat) (method : Wire.Bytes)
    (m : HttpSemantics.SentMessage)
    (openStream : HttpSemantics.informational status = true ∨
      (method = HttpSemantics.ascii "CONNECT" ∧ HttpSemantics.successful status = true)) :
    (sendInputs stream (.response method status) m).head? =
      some (.sendHeaders stream false (m.headers.map unfield)) := by
  rcases openStream with info | ⟨rfl, success⟩ <;>
    simp [sendInputs, leavesStreamOpen, *]

/-- Every field of a message `HttpSemantics` lets the HTTP layer send over
    HTTP/2 passes the engine's field check, in headers and in trailers. -/
theorem sent_fields_pass (ctx : HttpSemantics.SendContext) (kind : HttpSemantics.MessageKind)
    (representation : Option Nat) (out : HttpSemantics.SentMessage)
    (valid : HttpSemantics.SentMessageValid .http2 ctx kind representation out) :
    ∀ f ∈ out.headers ++ out.trailers, fieldValid (unfield f) = true := by
  intro f member
  have sent := List.all_eq_true.mp valid.2.2.2.1 f member
  rw [fieldValid_eq_sentField, field_unfield]
  exact sent

/-- The octets the HTTP layer hands down are the octets sent: the content
    of the DATA call converts back to the message's content. -/
theorem sent_content_kept (stream : Nat) (kind : HttpSemantics.MessageKind)
    (m : HttpSemantics.SentMessage) (last : Bool)
    (padding : Option Bytes) (data : Bytes)
    (call : Input.sendData stream last padding data ∈ sendInputs stream kind m) :
    semBytes data = m.content ∧ padding = none := by
  unfold sendInputs at call
  simp only [List.mem_append, List.mem_singleton, reduceCtorEq, false_or] at call
  rcases call with call | call
  · split at call
    · cases call
    · simp only [List.mem_singleton, Input.sendData.injEq] at call
      obtain ⟨_, _, rfl, rfl⟩ := call
      simp
  · split at call <;> simp at call

/-- Interpret the tail of this adapter's send calls in the neighbor's
    message alphabet. HEADERS after the initial call are trailers. -/
def sendTailParts : List Input → List HttpSemantics.MessagePart
  | [] => []
  | .sendData _ _ _ bs :: rest => .data (semBytes bs) :: sendTailParts rest
  | .sendHeaders _ _ fs :: rest => .trailers (fields fs) :: sendTailParts rest
  | _ :: rest => sendTailParts rest

def sendParts : List Input → List HttpSemantics.MessagePart
  | .sendHeaders _ _ fs :: rest => .headers (fields fs) :: sendTailParts rest
  | _ => []

/-- Every payload generated above reaches the corresponding engine call,
    in order. No fields, content or trailers disappear in conversion. -/
theorem send_inputs_parts (stream : Nat) (kind : HttpSemantics.MessageKind)
    (m : HttpSemantics.SentMessage) :
    sendParts (sendInputs stream kind m) =
      .headers m.headers ::
        ((if m.content.isEmpty then [] else [.data m.content]) ++
         (if m.trailers.isEmpty then [] else [.trailers m.trailers])) := by
  cases content : m.content.isEmpty <;> cases trailers : m.trailers.isEmpty <;>
    simp [sendParts, sendTailParts, sendInputs, content, trailers, fields, List.map_map,
      Function.comp_def]

/-- The outgoing tail has exactly the grammar the neighbor accepts: DATA
    followed by at most one terminal trailer section. -/
theorem send_inputs_tail (m : HttpSemantics.SentMessage) :
    HttpSemantics.MessageTail
      ((if m.content.isEmpty then [] else [.data m.content]) ++
       (if m.trailers.isEmpty then [] else [.trailers m.trailers])) m.content m.trailers := by
  cases content : m.content with
  | nil =>
    cases trailers : m.trailers with
    | nil => exact .nil
    | cons f fs => exact .trailers _
  | cons b bs =>
    cases trailers : m.trailers with
    | nil => simpa using (HttpSemantics.MessageTail.data (chunk := b :: bs) .nil)
    | cons f fs =>
      simpa using (HttpSemantics.MessageTail.data (chunk := b :: bs) (.trailers (f :: fs)))

/-- A DATA delivery is an incremental message part, not a complete message.
    The shared semantics' receive endpoint requires the initial header
    section as part of its input. -/
theorem streamed_data_not_complete (kind : HttpSemantics.MessageKind)
    (extra other : Wire.Bytes → Bool) (chunk body : Wire.Bytes)
    (trailers : List HttpSemantics.Field) :
    ¬ HttpSemantics.MultiplexMessage .http2 kind extra other [.data chunk] body trailers := by
  rintro ⟨headers, tail, same, _⟩
  cases same

/-- Passing a DATA notice alone to the existing complete-message endpoint
    necessarily rejects it. A shared streaming receive contract is needed
    before direct event-by-event acceptance can be stated. -/
theorem streamed_data_endpoint_rejects (kind : HttpSemantics.MessageKind)
    (target : Option Wire.Bytes) (extra other : Wire.Bytes → Bool)
    (chunk body : Wire.Bytes) (trailers : List HttpSemantics.Field)
    (out : HttpSemantics.MessageResult)
    (handled : HttpSemantics.ReceiveMessage .http2 kind target extra other
      [.data chunk] body trailers out) : out.accepted = false ∧ out.forwarded = false := by
  have invalid : ¬ HttpSemantics.ReceivedMessageValid .http2 kind target extra other
      [.data chunk] body trailers :=
    fun valid => streamed_data_not_complete kind extra other chunk body trailers valid.1
  obtain ⟨error, _, disposition⟩ := handled.2 invalid
  exact ⟨disposition.2.2.2.2.1, disposition.2.2.2.2.2⟩

/-- The shared section types carried by the kernel's classifications. -/
def classifiedSite : Fields → Option HttpSemantics.Section
  | .request .. => some .request
  | .response .. => some .response
  | .trailers .. => some .trailers
  | _ => none

set_option linter.unusedSimpArgs false in
/-- Every accepted classification is a field section the HTTP semantics
    above accepts, in its actual request, response or trailer context. -/
theorem classify_accepted (c : Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (fs : List Field) (r : Fields) (h : classify c sending id promise fs = r)
    (valid : r ≠ .malformed) :
    ∃ site, classifiedSite r = some site ∧
      HttpSemantics.sectionValid .http2 site (fun _ => false) (fun _ => false) (fields fs) = true := by
  unfold classify at h
  simp only [Id.run] at h
  split at h
  · exact False.elim (valid h.symm)
  rename_i full
  split at h
  · exact False.elim (valid h.symm)
  rename_i checked
  have checked : HttpSemantics.sectionValid .http2 (sectionSite c sending id promise)
      (fun _ => false) (fun _ => false) (fields fs) = true := by
    change (¬(!HttpSemantics.sectionValid .http2 (sectionSite c sending id promise)
      (fun _ => false) (fun _ => false) (fields fs)) = true) at checked
    simpa using checked
  have site : classifiedSite r = some (sectionSite c sending id promise) := by
    cases site : sectionSite c sending id promise <;>
      simp only [site, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h
    all_goals
      repeat' (split at h)
      all_goals first
      | exact False.elim (valid h.symm)
      | (subst r; rfl)
  exact ⟨_, site, checked⟩

/-- Interface agreement with the HTTP semantics above covers all three
    field-section contexts, every notice constructor, and the full field
    grammar for messages generated by the HTTP layer. -/
theorem agrees_with_http_semantics :
    (∀ f : Field, fieldValid f = HttpSemantics.sentField .http2 (field f)) ∧
    (∀ (c : Connection) (sending : Bool) (id : Nat) (promise : Bool)
        (fs : List Field) (r : Fields),
      classify c sending id promise fs = r → r ≠ .malformed →
        ∃ site, classifiedSite r = some site ∧
          HttpSemantics.sectionValid .http2 site (fun _ => false) (fun _ => false) (fields fs) = true) ∧
    (∀ n : Notice, (messagePart n).isSome = true ∨ (completion n).isSome = true ∨
      (messageError n).isSome = true ∨ (tunnelResult ⟨0, 0⟩ n).isSome = true ∨
      connectionNotice n = true) ∧
    (∀ (ctx : HttpSemantics.SendContext) (kind : HttpSemantics.MessageKind)
        (representation : Option Nat) (out : HttpSemantics.SentMessage),
      HttpSemantics.SentMessageValid .http2 ctx kind representation out →
        ∀ f ∈ out.headers ++ out.trailers, fieldValid (unfield f) = true) :=
  ⟨fieldValid_eq_sentField, classify_accepted, notice_covered, sent_fields_pass⟩

#print axioms classify_accepted
#print axioms agrees_with_http_semantics
#print axioms te_case_accepted
#print axioms empty_path_accepted
#print axioms path_octets_rejected
#print axioms head_notice_payload
#print axioms trailer_notice_payload
#print axioms data_notice_payload
#print axioms tunnel_notices_payload
#print axioms terminal_notices
#print axioms send_response_keeps_stream
#print axioms send_inputs_parts
#print axioms send_inputs_tail
#print axioms streamed_data_not_complete
#print axioms streamed_data_endpoint_rejects

end Http2Spec.Interface.Agreement
