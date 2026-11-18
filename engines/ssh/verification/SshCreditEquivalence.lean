import SshEngineSpec

/-!
# SSH channel windows before they used the shared grant

A WINDOW_ADJUST, received (`receiveChannel`) or sent
(`EngineStep.grantWindow`), now checks the 2^32-1 bound with the shared
`ByteStream.Credit.grant` (core/verification/byte-stream-spec) on the channel
window read as `Credit.ofWindow`, with `windowLimit` as its maximum. RFC 4254
section 5.2: the window "MUST NOT be increased above 2^32 - 1 bytes".

`receiveChannel` as it was is kept here, unchanged, under `SshSpec.Before`,
with a proof that it equals its replacement on every input
(`receiveChannel_eq`). `EngineStep.grantWindow` changed only in its premise
`bounded`; `grantBounded_iff` proves the new premise holds exactly when the
old one did, so the step relation relates the same states as before.
Nothing else imports this file.

What stays SSH's own: the windows are unsigned `Nat` values, never negative
(RFC 4254 section 5.2), so sending and receiving data subtract from them
directly. Ordinary and extended data share one window (sections 5.2 and
5.3), received data past the window is ignored by the engine's choice
(`receiveData`; `EngineStep.excessError` is the error alternative), and an
overflowing WINDOW_ADJUST disconnects. Where the subtraction is taken, it
is the shared `Credit.charge` (`sendWindow_charge`, `receiveWindow_charge`).
-/

namespace SshSpec.Before

open SshSpec

/-- `receiveChannel` as it was. -/
def receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) : State :=
  if ch.receivedClose || !ch.confirmed then disconnect s 2
  else match m with
  | .channelData _ bytes => receiveData s ch none bytes
  | .channelExtendedData _ code bytes => receiveData s ch (some code) bytes
  | .channelWindowAdjust _ n =>
      if ch.sendWindow + n.toNat > windowLimit then disconnect s 2
      else putChannel s { ch with sendWindow := ch.sendWindow + n.toNat }
  | .channelEof _ =>
      if ch.receivedEof then disconnect s 2
      else putChannel s { ch with receivedEof := true }
  | .channelClose _ => receiveClose s ch
  | .channelRequest _ reply request =>
      if ch.closing then s
      else if isNotice request then
        if reply then disconnect s 2
        else if requestAllowed c ch request then
          let s := { s with notices := s.notices ++ [.request ch.localId request] }
          if (match request with | .signal .. => !c.signalsSupported | _ => false) then s
          else applyRequest c s ch request
        else s
      else queueChannelRequest c s ch reply request
  | .channelSuccess _ => receiveRequestReply c s ch true
  | .channelFailure _ => receiveRequestReply c s ch false
  | _ => disconnect s 2

end SshSpec.Before

namespace SshSpec.CreditEquivalence

open SshSpec ByteStream

/-- The shared grant refuses exactly the increases past 2^32-1. -/
theorem grant_isNone (w more : Nat) :
    ((Credit.ofWindow w).grant more windowLimit).isNone = decide (w + more > windowLimit) := by
  unfold Credit.grant
  split <;> simp_all <;> omega

/-- The premise of `EngineStep.grantWindow` before and after. -/
theorem grantBounded_iff (w more : Nat) :
    ((Credit.ofWindow w).grant more windowLimit).isSome = true ↔ w + more ≤ windowLimit := by
  rw [← Option.not_isNone, grant_isNone]
  simp

theorem receiveChannel_eq : Before.receiveChannel = receiveChannel := by
  funext c s ch m
  cases m <;>
    simp only [Before.receiveChannel, receiveChannel, grant_isNone, decide_eq_true_eq]
  -- The signal match inside a channel request is a different auxiliary
  -- matcher on each side, the same by definition.
  all_goals rfl

/-- RFC 4254 section 5.2: sending `n` bytes within the window leaves the
window the shared account charged with them. -/
theorem sendWindow_charge (w n : Nat) (fits : n ≤ w) :
    ((w - n : Nat) : Int) = ((Credit.ofWindow w).charge n).available := by
  rw [Credit.available_charge, Credit.available_ofWindow]
  omega

/-- RFC 4254 section 5.2: the bytes the engine keeps from received data are
at most the window, and what is left is the account charged with them. -/
theorem receiveWindow_charge {α : Type} (w : Nat) (data : List α) :
    ((w - (data.take w).length : Nat) : Int) =
      ((Credit.ofWindow w).charge (data.take w).length).available :=
  sendWindow_charge w _ (by simp)

#print axioms grantBounded_iff
#print axioms receiveChannel_eq
#print axioms sendWindow_charge
#print axioms receiveWindow_charge

end SshSpec.CreditEquivalence
