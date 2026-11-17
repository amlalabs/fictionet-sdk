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
  account's (`flow_control_agrees`), with one difference proved as
  `held_back_window_differs`.
* `HttpSpec.ByteStream` (engines/http1/verification/Http1ByteStream.lean) is
  the transport service contract in this tree: grants, writes, receive
  leases, clean end and failure. `agrees_with_byte_stream` maps every
  `Outgoing` to service actions the contract accepts, and every service
  result to an engine input the engine accepts.

Above the engine: `HttpSemantics` (specs/http-semantics).
`agrees_with_http_semantics` shows the engine's field rules are that
package's rules on the same octets, and maps every notice to its message
alphabet. The request rules that differ are proved as differences.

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
      simp [SettingsWindow, kept, Credit.available, window]

/-- RFC 9113 section 6.9.2: "A sender MUST track the negative flow-control
    window and MUST NOT send new flow-controlled frames until it receives
    WINDOW_UPDATE frames that cause the flow-control window to become
    positive." The credit account keeps that state (`awaitsPositive`) and
    refuses every DATA frame, under either reading of the empty END_STREAM
    frame, on a window that is positive again but still held back. The
    engine keeps no such state: `DataAllowed` looks only at the windows, so
    it allows the frame. -/
theorem held_back_window_differs (c : Credit.EmptyEndStream) (w : Int) (n : Nat) (last : Bool)
    (positive : 0 < w) (fits : (n : Int) ≤ w) :
    DataAllowed w w n 0 last = true ∧ ¬ (window w).MaySend c true n last := by
  refine ⟨?_, ?_⟩
  · simp only [DataAllowed, Nat.add_zero]
    simp; omega
  · simp only [Credit.MaySend, window_available]
    simp; omega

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
        ∃ w, (window before).shift old new MaxWindow = some w ∧ w.available = after) :=
  ⟨dataAllowed_iff_maySend, dataRefused_iff_exceededBy, receiveDebit_iff_charge,
    fun before more => (windowError_iff_grant before more).1, windowIncrease_iff_grant,
    initialWindowChange_iff_shift⟩

#print axioms flow_control_agrees
#print axioms held_back_window_differs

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
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := frames
      simp only [List.flatMap_cons] at written
      exact encode_ne_nil _ (List.append_eq_nil_iff.mp written.symm).1
    · obtain ⟨_, _, fs, _, frames, _, written⟩ := octets
      simp only [BlockFrames] at frames
      obtain ⟨_, _, _, _, _, rfl⟩ := frames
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

end Http2Spec.Interface.Agreement
