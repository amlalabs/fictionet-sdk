import SshWork.Connection

/-! # Check 5: sending, local commands and time (RFC 4253 sections 7.1-7.3,
9; RFC 4252 section 5.1; RFC 4254 sections 4-7)

Charging as in `SshWork.Connection`. Sending a queued message stamps it
(`emit`) and applies its effects (`sentEffects`): a held DH value is
answered (`receiveDhW`), a channel request or close finds its channel by
peer number, an open marks its pending entry, a confirmation finds its
channel. Answering a peer's forwarding request (RFC 4254 section 7.1)
classifies the address scope (`bindScopeW`, a constant), asks the
listener service with every granted listener's scope, and searches the
granted listeners (`localBytes`). Local opens allocate a number
(`allocateW`). -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Channels

/-- RFC 4253 section 7.3, RFC 4252 section 5.1, RFC 4254 sections 4-5: the
effects of one sent message. -/
def sentEffectsW (c : Config) (s : State) (m : Message) : State × Nat :=
  (sentEffects c s m, 20 + match m with
    | .kexinit _ =>
      let s' := { s with exchange := s.exchange.map (fun x => { x with ownSent := true, pendingDh := none }) }
      match s.exchange.bind (·.pendingDh) with
      | none => 0
      | some e => (receiveDhW c s' e).2
    | .channelRequest .. | .channelClose .. => 2 * s.channels.length + 1 + s.channels.length + 1
    | .channelOpen .. => s.openings.length + 1
    | .channelOpenConfirmation .. => 2 * s.channels.length + 1 + s.channels.length + 1
    | _ => 0)

theorem sentEffectsW_work (c : Config) (sha : ∀ alg f, (c.crypto.hash alg f).length = hashLength alg) (s : State)
    (m : Message) : (sentEffectsW c s m).2 ≤ 3 * held s + 4731 := by
  have : s.channels.length ≤ held s := by unfold held; omega
  have : s.openings.length ≤ held s := by unfold held; omega
  unfold sentEffectsW
  simp only
  split
  · split
    · omega
    · have := receiveDhW_work c sha
        { s with exchange := s.exchange.map (fun x => { x with ownSent := true, pendingDh := none }) }
        ‹_›
      omega
  all_goals omega

/-- RFC 4253 sections 7.1, 7.3: stamp the oldest transport message and
apply its effects. -/
def flushTransportW (c : Config) (s : State) : State × Nat :=
  (flushTransport c s, match s.transportReady with
    | [] => 1
    | m :: tail => 3 + (sentEffectsW c (emit { s with transportReady := tail } m) m).2)

/-- RFC 4253 sections 7.1, 7.3: stamp the oldest service message and apply
its effects. -/
def flushServiceW (c : Config) (s : State) : State × Nat :=
  (flushService c s, match s.ready with
    | [] => 1
    | m :: tail => 3 + (sentEffectsW c (emit { s with ready := tail } m) m).2)

theorem flushTransportW_work (c : Config) (sha : ∀ alg f, (c.crypto.hash alg f).length = hashLength alg) (s : State) :
    (flushTransportW c s).2 ≤ 3 * held s + 4734 := by
  unfold flushTransportW
  split
  · omega
  · rename_i m tail _
    have := sentEffectsW_work c sha (emit { s with transportReady := tail } m) m
    have same : held (emit { s with transportReady := tail } m) = held s := rfl
    simp only
    omega

theorem flushServiceW_work (c : Config) (sha : ∀ alg f, (c.crypto.hash alg f).length = hashLength alg) (s : State) :
    (flushServiceW c s).2 ≤ 3 * held s + 4734 := by
  unfold flushServiceW
  split
  · omega
  · rename_i m tail _
    have := sentEffectsW_work c sha (emit { s with ready := tail } m) m
    have same : held (emit { s with ready := tail } m) = held s := rfl
    simp only
    omega

/-- The bytes of the granted local listeners: each comparison with one of
them reads at most its address, its port and one more. -/
def localBytes (s : State) : Nat := (s.localForwards.map (fun f => f.address.length + 3)).sum

/-- RFC 4254 sections 4, 7.1: answering the oldest global request. The
address scope is a constant (`bindScopeW_work`); the listener service is
asked with every granted listener's scope; the granted listeners are
searched and, for a cancellation, filtered. -/
def answerGlobalW (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) : State × Nat :=
  (answerGlobal c s accepted allocated,
    37 * s.localForwards.length + 1 + 2 * (localBytes s + s.localForwards.length + 1) + 60)

/-- RFC 4254 sections 5.1, 5.4: the opening the answer names (a search by
local number) and its removal. -/
def answerOpenW (c : Config) (s : State) (o : Opening) (accepted : Bool) (reason : UInt32) :
    State × Nat :=
  (answerOpen c s o accepted reason, (2 * s.openings.length + 1) + (s.openings.length + 1) + 10)

/-- The terminal modes of the oldest undecided request on a channel. -/
def pendingModes (c : Config) (s : State) (id : UInt32) : Nat :=
  match s.requestsIn id with
  | q :: _ => modesCount c q.request
  | [] => 0

/-- RFC 4254 sections 4, 5.4, 6.2-6.5: the channel lookup, the policy calls
and the accepted request's application. -/
def answerRequestW (c : Config) (s : State) (ch : Channel) (accepted : Bool) : State × Nat :=
  (answerRequest c s ch accepted,
    (channelW s ch.localId).2 + 2 * (s.channels.length + 1) + 2 * pendingModes c s ch.localId + 20)

/-- RFC 4254 sections 5.1, 6.3.2, 7.2: a local open: the channel-table
check, allocation, the listener or X11 permission, the X11 grant and one
replacement, then the appends. -/
def openLocalW (c : Config) (s : State) (id : UInt32) (kind : ChanType) : State × Nat :=
  (openLocal c s id kind,
    (allocateW s).2 + (outgoingOpenAllowedW c s kind).2 + (x11GrantW s false).2 +
      (s.channels.length + 1) + 20)

theorem openLocalW_work (c : Config) (s : State) (id : UInt32) (kind : ChanType) :
    (openLocalW c s id kind).2 ≤
      (2 * held s + 5) * (held s + 2) + 5 * held s + 39 * s.localForwards.length + 24 := by
  have := allocateW_work s
  have := outgoingOpenAllowedW_work c s kind
  have := x11GrantW_work s false
  have : s.channels.length ≤ held s := by unfold held; omega
  simp only [openLocalW]
  omega

/-- RFC 4254 sections 5.4, 6.3.1: the channel lookup and the appends. -/
def localRequestW (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    State × Nat :=
  (localRequest c s ch reply r, (channelW s ch.localId).2 + 20)

/-- A channel command: its channel lookup, one replacement and appends. -/
def channelCommandW (s : State) (id : UInt32) (t : State) : State × Nat :=
  (t, (channelW s id).2 + s.channels.length + 12)

theorem channelCommandW_work (s : State) (id : UInt32) (t : State) :
    (channelCommandW s id t).2 ≤ 3 * held s + 13 := by
  have := channelW_work s id
  have : s.channels.length ≤ held s := by unfold held; omega
  simp only [channelCommandW]
  omega

/-- RFC 4254 sections 5.3-5.4: closing a channel after its lookup. -/
def closeCommandW (s : State) (ch : Channel) : State × Nat :=
  (closeChannel s ch, (channelW s ch.localId).2 + (closeChannelW s ch).2)

/-- RFC 4253 section 9, RFC 4252 section 4: the clock, the active-service
comparison with "ssh-userauth" and a possible exchange start. -/
def tickW (c : Config) (s : State) (elapsed : Nat) : State × Nat := (tick c s elapsed, 40)

def transmittedW (c : Config) (s : State) (epoch bytes : Nat) : State × Nat :=
  (transmitted c s epoch bytes, 20)

#print axioms sentEffectsW_work
#print axioms openLocalW_work

end SshSpec.Counted
