import SshWork.Auth

/-! # Check 5: the connection protocol and inbox processing (RFC 4254
sections 4-7; RFC 4253 sections 10-11; RFC 4252 sections 5-6)

Charging, as in `SshWork.Auth`: a transition that branches without
iterating returns the engine's own result and is charged every walk any of
its branches performs plus a constant for record updates and appends. Walks
whose cells cost one each (a `map`, a `filter` or `any` with a scalar test)
are charged one per cell plus one, read off the definition; walks that
compare byte strings or iterate use the counted forms with their value
theorems (`channelW`, `peerFreeW`, `x11GrantW`, `allocateW`,
`incomingOpenAllowedW`, `authenticateW`).

The terms of the bounds: `held s`, channels plus pending opens
(`Channels.reachable_channel_bound`); the service queue length
(`ReadyCapacity.reachable_ready_bound`); the undecided requests of one
channel (`requestLimit`, `Capacity.Requests.reachable_bound`); the
terminal modes the codec decodes from a pty request (`modesCount`); and the
requested remote forwards (`remoteBytes`), which only our own global
requests create. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Channels

/-- The terminal modes the codec decodes from a pty request; the engine
filters them by the configured known modes (RFC 4254 section 6.2). -/
def modesCount (c : Config) : ChanReq → Nat
  | .ptyReq _ _ _ _ _ modes => (c.codec.terminalModes modes).length
  | _ => 0

/-- RFC 4254 sections 6.2-6.10: two channel replacements and the mode
filter. -/
def applyRequestW (c : Config) (s : State) (ch : Channel) (r : ChanReq) : State × Nat :=
  (applyRequest c s ch r, 2 * (s.channels.length + 1) + 2 * modesCount c r + 7)

theorem applyRequestW_work (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    (applyRequestW c s ch r).2 ≤ 2 * held s + 2 * modesCount c r + 9 := by
  simp only [applyRequestW, held]; omega

/-- RFC 4254 sections 5.2, 6.6: one channel replacement. -/
def receiveDataW (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) : State × Nat :=
  (receiveData s ch kind data, s.channels.length + 12)

/-- RFC 4254 sections 5.3-5.4: one failure per undecided request (a map and
its flatten), one channel replacement and the appends. -/
def closeChannelW (s : State) (ch : Channel) : State × Nat :=
  (closeChannel s ch, 3 * (s.requestsIn ch.localId).length + s.channels.length + 8)

/-- RFC 4254 sections 5.3, 6.10: one filter of the service queue, then a
channel replacement and the close. -/
def receiveCloseW (s : State) (ch : Channel) : State × Nat :=
  (receiveClose s ch,
    s.ready.length + 1 + s.channels.length + 1 + 3 * (s.requestsIn ch.localId).length +
      s.channels.length + 8 + 4)

/-- The modes of our own oldest request on a channel, which a reply applies. -/
def replyModes (c : Config) (s : State) (id : UInt32) : Nat :=
  match s.requestsOut id with
  | q :: _ => modesCount c q.request
  | [] => 0

/-- RFC 4254 sections 5-8: every handler a channel message can reach. -/
def receiveChannelW (c : Config) (s : State) (ch : Channel) (m : Message) : State × Nat :=
  let request : Nat := match m with
    | .channelRequest _ _ r => modesCount c r
    | _ => 0
  (receiveChannel c s ch m,
    (s.channels.length + 12) + (s.channels.length + 1) +
    (s.ready.length + 3 * (s.requestsIn ch.localId).length + 2 * s.channels.length + 14) +
    (2 * (s.channels.length + 1) + 2 * request + 7) +
    (2 * (s.channels.length + 1) + 2 * replyModes c s ch.localId + 7) + (s.channels.length + 1) + 30)

/-- The pty modes a channel message carries. -/
def messageModes (c : Config) : Message → Nat
  | .channelRequest _ _ r => modesCount c r
  | _ => 0

theorem receiveChannelW_work (c : Config) (s : State) (ch : Channel) (m : Message)
    (requests : (s.requestsIn ch.localId).length ≤ c.requestLimit) :
    (receiveChannelW c s ch m).2 ≤ 9 * held s + s.ready.length + 3 * c.requestLimit +
      2 * messageModes c m + 2 * replyModes c s ch.localId + 80 := by
  have : s.channels.length ≤ held s := by unfold held; omega
  have : (match m with | .channelRequest _ _ r => modesCount c r | _ => 0) = messageModes c m := by
    cases m <;> rfl
  simp only [receiveChannelW]
  omega

/-- The bytes of our requested remote forwards: each comparison with one of
them reads at most its address, its port and one more. -/
def remoteBytes (s : State) : Nat := (s.remoteForwards.map (fun f => f.address.length + 3)).sum

/-- RFC 4254 sections 4, 7.1: at most two filters of the requested remote
forwards, each comparing a stored address, and the codec's port parse. -/
def receiveGlobalReplyW (c : Config) (s : State) (success : Bool) (data : Bytes) : State × Nat :=
  (receiveGlobalReply c s success data, 2 * (remoteBytes s + s.remoteForwards.length + 1) + 14)

def queueGlobalW (c : Config) (s : State) (reply : Bool) (request : GlobalReq) : State × Nat :=
  (queueGlobal c s reply request, 8)

def queueChannelRequestW (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (request : ChanReq) : State × Nat :=
  (queueChannelRequest c s ch reply request, 8)

/-- RFC 4254 sections 5.1, 6.3.2, 7.2: the peer-number check, the open
policy, the table check, allocation, the X11 grant and one replacement. -/
def receiveOpenW (c : Config) (s : State) (peer window maxPacket : UInt32) (kind : ChanType) :
    State × Nat :=
  (receiveOpen c s peer window maxPacket kind,
    (peerFreeW s peer).2 + (incomingOpenAllowedW s kind).2 + (allocateW s).2 +
      (x11GrantW s true).2 + (s.channels.length + 1) + 14)

theorem receiveOpenW_work (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) : (receiveOpenW c s peer window maxPacket kind).2 ≤
      (2 * held s + 5) * (held s + 2) + 7 * held s + 2 * s.remoteForwards.length + 20 := by
  have := peerFreeW_work s peer
  have := incomingOpenAllowedW_work s kind
  have := allocateW_work s
  have := x11GrantW_work s true
  have : s.channels.length ≤ held s := by unfold held; omega
  simp only [receiveOpenW]
  omega

/-- RFC 4254 sections 5.1-5.2: the pending-open search, the peer-number
check, the removal filter and the appends. -/
def receiveConfirmationW (c : Config) (s : State) (localId peer window maxPacket : UInt32)
    (data : Bytes) : State × Nat :=
  (receiveConfirmation c s localId peer window maxPacket data,
    (2 * s.openings.length + 1) + (peerFreeW s peer).2 + (s.openings.length + 1) + 10)

/-- RFC 4254 sections 5.1, 5.3: the pending-open test and the removal filter. -/
def receiveOpenFailureW (s : State) (localId reason : UInt32) : State × Nat :=
  (receiveOpenFailure s localId reason, (2 * s.openings.length + 1) + (s.openings.length + 1) + 10)

/-- RFC 4254 sections 4-7: the handler each connection message reaches; a
channel message first finds its channel. -/
def connectionMessageW (c : Config) (s : State) (m : Message) : State × Nat :=
  (connectionMessage c s m, 4 + match m with
    | .globalRequest reply request => (queueGlobalW c s reply request).2
    | .requestSuccess data => (receiveGlobalReplyW c s true data).2
    | .requestFailure => (receiveGlobalReplyW c s false []).2
    | .channelOpen peer window maxPacket kind => (receiveOpenW c s peer window maxPacket kind).2
    | .channelOpenConfirmation id peer window maxPacket data =>
        (receiveConfirmationW c s id peer window maxPacket data).2
    | .channelOpenFailure id reason _ _ => (receiveOpenFailureW s id reason).2
    | _ => match m.recipient with
      | none => 8
      | some id => (channelW s id).2 + match channel s id with
        | none => 8
        | some ch => (receiveChannelW c s ch m).2)

/-- What a connection message costs on a state: the channel table, the
service queue, the configured request capacity, the pty modes the message
carries and those of our own oldest request on its channel, and our
requested remote forwards. -/
def connectionBound (c : Config) (s : State) (m : Message) : Nat :=
  (2 * held s + 5) * (held s + 2) + 12 * held s + s.ready.length + 3 * c.requestLimit +
    2 * messageModes c m + 2 * ((m.recipient.map (replyModes c s)).getD 0) +
    2 * remoteBytes s + 4 * s.remoteForwards.length + 120

theorem connectionMessageW_work (c : Config) (s : State) (m : Message)
    (requests : ∀ id, (s.requestsIn id).length ≤ c.requestLimit) :
    (connectionMessageW c s m).2 ≤ connectionBound c s m := by
  have opens : s.openings.length ≤ held s := by unfold held; omega
  have square : held s ≤ (2 * held s + 5) * (held s + 2) := by grind
  have pf := fun peer => peerFreeW_work s peer
  unfold connectionMessageW connectionBound
  simp only
  split
  · simp only [queueGlobalW]; omega
  · simp only [receiveGlobalReplyW]; omega
  · simp only [receiveGlobalReplyW]; omega
  · rename_i peer window maxPacket kind
    have := receiveOpenW_work c s peer window maxPacket kind
    simp only [messageModes]; omega
  · rename_i id peer window maxPacket data
    simp only [receiveConfirmationW]; have := pf peer; omega
  · simp only [receiveOpenFailureW]; omega
  · rename_i hglobal hsuccess hfailure hopen hconfirm hfail
    split
    · omega
    · rename_i id hid
      have := channelW_work s id
      split
      · omega
      · rename_i ch _
        have r := receiveChannelW_work c s ch m (requests ch.localId)
        have known : ch.localId = id := by
          have := List.find?_some ‹channel s id = some ch›
          simpa using this
        rw [known] at r
        simp only [hid, Option.map_some, Option.getD_some]
        omega

/-! ## Processing the inbox (RFC 4253 sections 10-11, RFC 4252 sections 5-6) -/

/-- The oldest inbox packet's handler: authentication, a service request,
a connection message or a local reply. The comparisons of the active
service with the fixed names "ssh-userauth" (12 bytes) and
"ssh-connection" (14 bytes) are at most eight comparisons of at most 15
bytes each. -/
def processW (c : Config) (s : State) : State × Nat :=
  (process c s, match s.inbox with
    | [] => 1
    | p :: tail =>
      let s1 := { s with inbox := tail }
      140 + match p.packet.message with
        | .userauthRequest user service method => (authenticateW c s1 user service method).2
        | m => (connectionMessageW c s1 m).2)

/-- What processing the inbox head costs: an authentication request is
`authenticateBound`, any other message `connectionBound`. -/
def processBound (c : Config) (s : State) : Nat :=
  match s.inbox with
  | [] => 1
  | p :: _ => 140 + match p.packet.message with
    | .userauthRequest user service method => authenticateBound c s user service method
    | m => connectionBound c s m

theorem processW_work (c : Config) (s : State)
    (requests : ∀ id, (s.requestsIn id).length ≤ c.requestLimit) :
    (processW c s).2 ≤ processBound c s := by
  unfold processW processBound
  split
  · exact Nat.le_refl _
  · rename_i p tail _
    simp only
    generalize p.packet.message = m
    split
    · rename_i user service method
      have := authenticateW_work c { s with inbox := tail } user service method
      exact Nat.add_le_add_left this _
    · have h := connectionMessageW_work c { s with inbox := tail } m requests
      have same : connectionBound c { s with inbox := tail } m = connectionBound c s m := rfl
      rw [same] at h
      omega

#print axioms connectionMessageW_work
#print axioms processW_work

end SshSpec.Counted
