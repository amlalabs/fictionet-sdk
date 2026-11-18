import Http2EngineSpec

/-!
# HTTP/2 flow control before it used the shared credit account

`DataAllowed`, `SendDataAllowed`, `ReceiveDebit`, `WindowError`,
`WindowIncrease`, `InitialWindowChange`, `SettingsAllowed` and
`settingsAllowedCheck` now state their window arithmetic with the shared
`ByteStream.Credit` account (core/verification/byte-stream-spec), on an
HTTP/2 window read as `Credit.ofWindow`: `MaySend` for the DATA rule,
`charge` for the debit, `grant` for WINDOW_UPDATE and `shift` for a change of
SETTINGS_INITIAL_WINDOW_SIZE, each refused past 2^31-1. The definitions they
had before are kept here, unchanged, under `Http2Spec.Before`, with a proof
that each equals its replacement on every input. Nothing else imports this
file.

What stays HTTP/2's own: DATA is charged with its padding (RFC 9113 section
6.1), the empty DATA frame with END_STREAM is read under
`Credit.EmptyEndStream.allowed` (section 6.9.1), a zero or oversized
increment is PROTOCOL_ERROR before the window is looked at (section 6.9),
the sender's WINDOW_UPDATE gate is the stream's `sendAwaitsPositive`
(section 6.9.2), and `SettingsWindow` keeps applying the delta to every
maintained stream window.

The equivalences live beside the user, not beside `ByteStream.Credit`,
because they mention the HTTP/2 engine's own definitions, which the
byte-stream package cannot import.
-/

namespace Http2Spec.Before

open Http2Spec

/-- `DataAllowed` as it was. -/
def DataAllowed (stream connection : Int) (bytes padding : Nat) (last : Bool) : Bool :=
  let size := bytes + padding
  (size == 0 && last) ||
    (0 ≤ stream && 0 ≤ connection && (size : Int) ≤ stream && (size : Int) ≤ connection)

/-- `SendDataAllowed` as it was. -/
def SendDataAllowed (s : Stream) (connection : Int) (bytes padding : Nat) (last : Bool) : Bool :=
  DataAllowed s.sendWindow connection bytes padding last &&
    (!s.sendAwaitsPositive ||
      (bytes + padding == 0 && last && decide (s.sendWindow ≤ 0)))

/-- `ReceiveDebit` as it was. -/
def ReceiveDebit (before after : Int) (bytes padding : Nat) : Prop :=
  after = before - (bytes + padding : Nat)

/-- `WindowError` as it was. -/
def WindowError (before : Int) (more : Nat) : Option ErrorCode :=
  if more = 0 || more > MaxWindow then some .protocolError
  else if before + (more : Int) > (MaxWindow : Int) then some .flowControlError
  else none

/-- `WindowIncrease` as it was. -/
def WindowIncrease (before after : Int) (more : Nat) : Prop :=
  0 < more ∧ more ≤ MaxWindow ∧ after = before + more ∧ after ≤ (MaxWindow : Int)

/-- `InitialWindowChange` as it was. -/
def InitialWindowChange (before after : Int) (old new : Nat) : Prop :=
  new ≤ MaxWindow ∧ after = before + (new : Int) - old ∧ after ≤ (MaxWindow : Int)

/-- `SettingsAllowed` as it was. -/
def SettingsAllowed (c : Connection) (new : Nat) : Prop :=
  new ≤ MaxWindow ∧ ∀ id, SendMaintained (c.streams id).state = true →
    (c.streams id).sendWindow + (new : Int) - c.peerSettings.initialWindowSize ≤ (MaxWindow : Int)

/-- `settingsAllowedCheck` as it was. -/
noncomputable def settingsAllowedCheck (c : Connection) (new : Nat) : Bool :=
  decide (new ≤ MaxWindow) && c.streams.every (fun _ stream => !SendMaintained stream.state ||
    decide (stream.sendWindow + (new : Int) - c.peerSettings.initialWindowSize ≤ (MaxWindow : Int)))

end Http2Spec.Before

namespace Http2Spec.CreditEquivalence

open Http2Spec

theorem dataAllowed_eq : Before.DataAllowed = DataAllowed := by
  funext sw cw bytes padding last
  apply Bool.eq_iff_iff.mpr
  rw [dataAllowed_arith]
  cases last <;> simp [Before.DataAllowed]

theorem sendDataAllowed_eq : Before.SendDataAllowed = SendDataAllowed := by
  funext s cw bytes padding last
  apply Bool.eq_iff_iff.mpr
  have same := congrFun (congrFun (congrFun (congrFun (congrFun dataAllowed_eq s.sendWindow) cw)
    bytes) padding) last
  simp only [Before.SendDataAllowed, same, Bool.and_eq_true, dataAllowed_arith, SendDataAllowed,
    decide_eq_true_eq]
  cases flag : s.sendAwaitsPositive <;> cases last <;>
    simp [ByteStream.Credit.MaySend, ByteStream.Credit.Allows, ByteStream.Credit.ofWindow,
      ByteStream.Credit.available] <;> omega

theorem receiveDebit_iff (before after : Int) (bytes padding : Nat) :
    Before.ReceiveDebit before after bytes padding ↔ ReceiveDebit before after bytes padding := by
  simp only [Before.ReceiveDebit, ReceiveDebit, ByteStream.Credit.available_charge,
    ByteStream.Credit.available_ofWindow]

theorem windowError_eq : Before.WindowError = WindowError := by
  funext before more
  simp only [Before.WindowError, WindowError, windowGrant_isNone, decide_eq_true_eq]

theorem windowIncrease_iff (before after : Int) (more : Nat) :
    Before.WindowIncrease before after more ↔ WindowIncrease before after more :=
  (windowIncrease_arith before after more).symm

theorem initialWindowChange_iff (before after : Int) (old new : Nat) :
    Before.InitialWindowChange before after old new ↔ InitialWindowChange before after old new :=
  (initialWindowChange_arith before after old new).symm

theorem settingsAllowed_iff (c : Connection) (new : Nat) :
    Before.SettingsAllowed c new ↔ SettingsAllowed c new := by
  simp only [Before.SettingsAllowed, SettingsAllowed, windowShift_isSome, decide_eq_true_eq]

theorem settingsAllowedCheck_eq : Before.settingsAllowedCheck = settingsAllowedCheck := by
  funext c new
  simp only [Before.settingsAllowedCheck, settingsAllowedCheck, windowShift_isSome]

#print axioms dataAllowed_eq
#print axioms sendDataAllowed_eq
#print axioms receiveDebit_iff
#print axioms windowError_eq
#print axioms windowIncrease_iff
#print axioms initialWindowChange_iff
#print axioms settingsAllowed_iff
#print axioms settingsAllowedCheck_eq

end Http2Spec.CreditEquivalence
