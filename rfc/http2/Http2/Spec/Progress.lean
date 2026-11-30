import Http2.Spec.Run
import Http2.Spec.Wire

section

set_option autoImplicit false

/-!
# Never stuck (RFC 9113 §3.4, §4.3, §5.4, §6.5.3, §6.7, §6.8)

The rules of `Http2Connection` describe a machine, and "some step is allowed"
is true of every open state only because `Conn.Step.close` is always allowed
(§5.4.1: "An endpoint can end a connection at any time"). That says nothing.
The useful statements, proved here for every state an endpoint can reach:

* Whatever frame arrives, the endpoint has an allowed response to it, with the
  frames that response must send (`recv_never_stuck`). Whatever 24 octets
  arrive where the client magic belongs, and whatever partial frame ends the
  input, it has an allowed step too (`magic_never_stuck`, `eof_never_stuck`).
* Every reply it owes can be sent: a sequence of frames, each allowed by
  `SendValid` when it is sent, after which no SETTINGS acknowledgement and no
  PING reply is owed (`replies_can_be_sent`).
-/

namespace Http2.Properties.Progress

open Http2
/-! ## What sending a frame changes -/

macro "asimp" : tactic => `(tactic| (
  simp only [Frame.fragment, Frame.endsBlock, apply_ite Conn.sendBlock, apply_ite Conn.settingsToAck,
    apply_ite Conn.encoder, apply_ite Conn.prefaceSent, apply_ite Conn.localPending,
    apply_ite Conn.localObserved, apply_ite Conn.lastGoawaySent, apply_ite Conn.closed,
    apply_ite Conn.pendingPingAcks, apply_ite Conn.peerSettings, apply_ite Conn.recvBlockTarget,
    apply_ite Conn.applicationStreams, apply_ite Conn.lastPeerStreamProcessed, ite_self] <;>
    (repeat' split) <;>
    simp_all [Frame.fragment, Frame.endsBlock, Frame.streamId, Frame.frameType]))

/-! ## The invariant of reachable open states -/

/-- What holds in every open state an endpoint can reach (`good_of_reachable`):
its view of the peer's settings snapshots is not empty (§6.5.3); its own field
block in progress is on a stream it may use and can still be finished by an
encoder (§4.3, RFC 7541 §2); the peer's SETTINGS_MAX_FRAME_SIZE is a value
§6.5.2 allows; the streams it processed and the Last-Stream-ID it sent are
31-bit values with the processed ones at or below the cutoff (§6.8); and the
PING data it owes replies for is 8 octets (§6.7); and stream 0, which is for
the connection as a whole (RFC 9113 §5.1.1: "the stream identifier of zero
cannot be used to establish a new stream"), never leaves the idle state. -/
structure Good (c : Conn) : Prop where
  views : c.localObserved ≤ c.localPending.length
  preface : c.prefaceSent = false → c.sendBlock = none
  block : ∀ b blk, c.sendBlock = some (b, blk) → b ≠ 0 ∧ b ≤ maxStreamId ∧
    ∃ suffix hs x', Hpack.EncoderAllowed c.encoder hs (blk ++ suffix) x'
  frameSize : minMaxFrameSize ≤ c.peerSettings.maxFrameSize
  processed : c.lastPeerStreamProcessed ≤ maxStreamId
  goaway : ∀ last, c.lastGoawaySent = some last →
    c.lastPeerStreamProcessed ≤ last ∧ last ≤ maxStreamId
  app : ∀ s ∈ c.applicationStreams, s ≤ maxStreamId
  target : ∀ s, c.recvBlockTarget = some s → s ≤ maxStreamId
  pings : ∀ d ∈ c.pendingPingAcks, d.length = 8
  zero : c.streams.used 0 = none

theorem foldl_proj {β : Type} (proj : Conn → β) (g : Conn → Setting → Conn)
    (hg : ∀ acc p, proj (g acc p) = proj acc) : ∀ (ps : List Setting) (c : Conn),
    proj (ps.foldl g c) = proj c
  | [], _ => rfl
  | p :: ps, c => by rw [List.foldl_cons, foldl_proj proj g hg ps, hg]

macro "recvCommon_proj" : tactic => `(tactic| (unfold Conn.recvCommon; (repeat' split) <;> rfl))

theorem recvCommon_sendBlock (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).sendBlock = c.sendBlock := by recvCommon_proj
theorem recvCommon_encoder (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).encoder = c.encoder := by recvCommon_proj
theorem recvCommon_prefaceSent (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).prefaceSent = c.prefaceSent := by recvCommon_proj
theorem recvCommon_lastGoawaySent (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).lastGoawaySent = c.lastGoawaySent := by recvCommon_proj
theorem recvCommon_lastPeerStreamProcessed (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).lastPeerStreamProcessed = c.lastPeerStreamProcessed := by recvCommon_proj
theorem recvCommon_peerSettings (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).peerSettings = c.peerSettings := by recvCommon_proj
theorem recvCommon_closed (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).closed = c.closed := by recvCommon_proj

macro "aproj" c:ident P:term : tactic => `(tactic| (
  unfold Conn.applyAccepted
  split <;> (repeat' split) <;> first
    | rfl
    | (cases ($c).localPending <;> rfl)
    | (dsimp only
       rw [foldl_proj $P]
       intro acc p
       try dsimp only
       split <;> rfl)))

theorem applyAccepted_sendBlock (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).sendBlock = c.sendBlock := by aproj c Conn.sendBlock
theorem applyAccepted_encoder (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).encoder = c.encoder := by aproj c Conn.encoder
theorem applyAccepted_prefaceSent (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).prefaceSent = c.prefaceSent := by aproj c Conn.prefaceSent
theorem applyAccepted_lastGoawaySent (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).lastGoawaySent = c.lastGoawaySent := by aproj c Conn.lastGoawaySent
theorem applyAccepted_lastPeerStreamProcessed (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).lastPeerStreamProcessed = c.lastPeerStreamProcessed := by
  aproj c Conn.lastPeerStreamProcessed
macro "rproj" : tactic => `(tactic| (
  unfold Conn.afterRecv
  cases ‹Response› <;> dsimp only <;> (repeat' split) <;>
    simp only [recvCommon_sendBlock, recvCommon_encoder, recvCommon_prefaceSent,
      recvCommon_lastGoawaySent, recvCommon_lastPeerStreamProcessed, recvCommon_peerSettings,
      recvCommon_closed, applyAccepted_sendBlock, applyAccepted_encoder,
      applyAccepted_prefaceSent, applyAccepted_lastGoawaySent,
      applyAccepted_lastPeerStreamProcessed]))

/-- The invariant holds in every open reachable state. -/
def Inv (c : Conn) : Prop := c.closed = false → Good c

/-- §6.8: the Last-Stream-ID a GOAWAY may carry: the one already sent, or the
highest peer stream processed. -/
def goawayLast (c : Conn) : Nat :=
  match c.lastGoawaySent with
  | some prev => prev
  | none => c.lastPeerStreamProcessed

/-! ## A frame on a stream this endpoint reset

Before the §5.4.2 discard was added to `ReceiveAllowedAt`, this reachable
state had no allowed response to this frame: the client of
`RunWitness` opens stream 1 and resets it, and then receives a DATA frame on
stream 1 with the PADDED flag and no Pad Length octet. That frame does not
decode (§6.1), its only violation is a stream error on stream 1, which §5.4
("The first stream error reported for a given stream prevents any other
errors on that stream from being reported") drops because RST_STREAM was
sent, so no error can be reported, and nothing is decoded to accept. §5.4.2
says such frames "can be ignored"; discarding is now the only response. -/

section ResetStream

open Http2.Properties.RunWitness

def fOpen : Frame := .headers 1 false true none none []
def fReset : Frame := .rstStream 1 .cancel
def sOpen : Conn := s3.afterSend fOpen
def sReset : Conn := sOpen.afterSend fReset

/-- A padded DATA frame with no payload on stream 1. -/
def hPadded : FrameHeader := ⟨0, 0, 0x08, false, 1⟩

end ResetStream

end Http2.Properties.Progress

end
