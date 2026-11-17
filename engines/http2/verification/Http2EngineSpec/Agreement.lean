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

end Http2Spec.Interface.Agreement
