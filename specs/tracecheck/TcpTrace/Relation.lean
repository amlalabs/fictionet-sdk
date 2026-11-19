import TcpTrace.Decide

/-!
Checks for short, in-order TCP connections with an ordinary three-way
handshake and a graceful close. The projection records sends only. There is
no receive decision, entropy witness, or timing inference from the tap.
-/

namespace TcpTrace
open TcpProtoSpec

structure Packet where
  bytes : Bytes
  checksumPartial : Bool := false

structure Capture where
  net : Network
  clientPort : UInt16
  serverPort : UInt16
  packets : List Packet

/-- The packet socket exposes a partial checksum on Linux loopback. Complete
only that field when the kernel marks it as unfinished. -/
def completeChecksum (net : Network) (b : Bytes) : Bytes :=
  let n := computedChecksum net b
  (b.set 16 (UInt8.ofNat (n / 256))).set 17 (UInt8.ofNat n)

def Packet.segmentBytes (p : Packet) (net : Network) : Bytes :=
  if p.checksumPartial then completeChecksum net p.bytes else p.bytes

/-- The TCP segments of IPv4 packets tapped with checksum offload off: each
packet's octets after its IHL*4 header octets. The flag (whether the host
sent the packet) is for the IP checker; the TCP side is told by port. -/
def ofIpv4 (packets : List (Bool × List UInt8)) : List Packet :=
  packets.map fun (_, ip) => { bytes := ip.drop (4 * ((ip.headD 0).toNat % 16)) }

structure History where
  client : List Event := []
  server : List Event := []

/-- This choice affects only receive-dependent state, which the send-only
projection does not populate. -/
def sendProjection : Agreed := ⟨0, 0, 0, false, false⟩

def sendEvent (b : Bytes) (s : Segment) : Event :=
  .sent {
    t := 0
    bytes := b
    seg := s
    ect := false
    loc := ⟨0, 0, 0, none, fun _ => false⟩
  }

def History.side (h : History) (fromClient : Bool) : List Event :=
  if fromClient then h.client else h.server

def History.record (h : History) (fromClient : Bool) (b : Bytes) (s : Segment) : History :=
  if fromClient then { h with client := h.client ++ [sendEvent b s] }
  else { h with server := h.server ++ [sendEvent b s] }

def PortsOk (c : Capture) (fromClient : Bool) (s : Segment) : Prop :=
  c.clientPort ≠ c.serverPort ∧
    (s.header.srcPort, s.header.dstPort) =
      (if fromClient then (c.clientPort, c.serverPort) else (c.serverPort, c.clientPort))

def HandshakeOk (h : History) (fromClient : Bool) (s : Segment) : Prop :=
  let f := s.header.flags
  f.rst = false ∧
    match h.client, h.server with
    | [], [] => fromClient = true ∧ s.isInitialSyn = true ∧ s.data = []
    | _ :: _, [] => fromClient = false ∧ s.isSynAck = true ∧ s.data = []
    | [_], [_] => fromClient = true ∧ f.syn = false ∧ f.ack = true ∧ f.fin = false
    | _, _ => f.syn = false ∧ f.ack = true

def SequenceOk (h : History) (fromClient : Bool) (s : Segment) : Prop :=
  let sent := h.side fromClient
  let state := sndState sendProjection sent
  let base : Int := state.nxt.toNat
  SendSequenceOk sendProjection sent s ∧
    (state.iss.isSome = true → TcpSpec.liftSeq base s.header.seq = base)

def AckOk (h : History) (fromClient : Bool) (s : Segment) : Prop :=
  let peer := sndState sendProjection (h.side (!fromClient))
  s.header.flags.ack = true →
    peer.iss.isSome = true ∧ le32 s.header.ack peer.nxt = true ∧
      (h.client.length = 1 → h.server.length ≤ 1 → s.header.ack = peer.nxt)

def OptionsOk (h : History) (fromClient : Bool) (s : Segment) : Prop :=
  let ownSyn := (ourSyns (h.side fromClient)).head?
  let peerSyn := (ourSyns (h.side (!fromClient))).head?
  (s.mssValues ≠ [] → s.isSyn = true) ∧
  (∀ w ∈ s.wsValues, s.isSyn = true ∧ w ≤ maxShift ∧
    (s.isSynAck = true → peerSyn.any (fun p => !p.wsValues.isEmpty) = true)) ∧
  (s.hasSackPermitted = true → s.isSyn = true) ∧
  (s.isSynAck = true → s.tsValues ≠ [] →
    peerSyn.any (fun p => !p.tsValues.isEmpty) = true) ∧
  (ownSyn.any (fun p => !p.tsValues.isEmpty) = true →
    peerSyn.any (fun p => !p.tsValues.isEmpty) = true → s.tsValues ≠ [])

instance (c : Capture) (b : Bool) (s : Segment) : Decidable (PortsOk c b s) :=
  inferInstanceAs (Decidable (_ ∧ _ = _))

instance (h : History) (b : Bool) (s : Segment) : Decidable (HandshakeOk h b s) := by
  unfold HandshakeOk
  split <;> infer_instance

instance (h : History) (b : Bool) (s : Segment) : Decidable (SequenceOk h b s) :=
  inferInstanceAs (Decidable (SendSequenceOk _ _ _ ∧ (_ → _)))

instance (h : History) (b : Bool) (s : Segment) : Decidable (AckOk h b s) := by
  unfold AckOk
  infer_instance

instance (h : History) (b : Bool) (s : Segment) : Decidable (OptionsOk h b s) := by
  unfold OptionsOk
  infer_instance

def Finished (h : History) : Prop :=
  ∀ b : Bool, (ourFinSeq (h.side b)).any
    (fun f => (txs (h.side (!b))).any (acksFin f)) = true

instance (h : History) : Decidable (Finished h) := by
  unfold Finished
  infer_instance

def SegmentOk (c : Capture) (h : History) (b : Bytes) (s : Segment) : Prop :=
  let fromClient := s.header.srcPort == c.clientPort
  Encodes c.net s b ∧ PortsOk c fromClient s ∧ HandshakeOk h fromClient s ∧
    SequenceOk h fromClient s ∧ AckOk h fromClient s ∧ OptionsOk h fromClient s

instance (c : Capture) (h : History) (b : Bytes) (s : Segment) :
    Decidable (SegmentOk c h b s) := by
  unfold SegmentOk
  infer_instance

def RunOk (c : Capture) : History → List Packet → Prop
  | h, [] => Finished h
  | h, p :: rest =>
    let b := p.segmentBytes c.net
    match decode c.net b with
    | .error _ => False
    | .ok s =>
      SegmentOk c h b s ∧ RunOk c (h.record (s.header.srcPort == c.clientPort) b s) rest

def checkRun (c : Capture) : History → List Packet → Bool
  | h, [] => decide (Finished h)
  | h, p :: rest =>
    let b := p.segmentBytes c.net
    match decodeFinite c.net b with
    | .error _ => false
    | .ok s =>
      decide (SegmentOk c h b s) && checkRun c (h.record (s.header.srcPort == c.clientPort) b s) rest

theorem checkRun_iff (c : Capture) (h : History) (ps : List Packet) :
    checkRun c h ps = true ↔ RunOk c h ps := by
  induction ps generalizing h with
  | nil => simp [checkRun, RunOk]
  | cons p rest ih =>
    simp only [checkRun, RunOk, decodeFinite_eq]
    cases decode c.net (p.segmentBytes c.net) <;> simp [ih]

def Conforms (c : Capture) : Prop := RunOk c {} c.packets

instance (c : Capture) : Decidable (Conforms c) :=
  decidable_of_iff (checkRun c {} c.packets = true) (checkRun_iff c {} c.packets)

/-- Each accepted segment satisfies the wire spec and its send-sequence
clause for the reconstructed sender history. -/
theorem SegmentOk.sound {c : Capture} {h : History} {b : Bytes} {s : Segment}
    (ok : SegmentOk c h b s) :
    Encodes c.net s b ∧
      SendSequenceOk sendProjection (h.side (s.header.srcPort == c.clientPort)) s :=
  ⟨ok.1, ok.2.2.2.1.1⟩

/-- Every capture packet of an accepted run decodes and encodes through the
protocol spec, after the documented checksum projection. -/
theorem RunOk.wire {c : Capture} :
    ∀ {ps : List Packet} {h : History}, RunOk c h ps →
      ∀ p ∈ ps, ∃ s, Encodes c.net s (p.segmentBytes c.net)
  | [], _, _, _, hp => nomatch hp
  | q :: qs, h, ok, p, hp => by
    rw [RunOk] at ok
    split at ok
    · contradiction
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, ok.1.sound.1⟩
      · exact RunOk.wire ok.2 p hp

end TcpTrace
