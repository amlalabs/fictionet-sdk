import HttpHistory
import TcpEngineSpec.Interfaces

namespace EndToEnd.Http
open FictionetSpec.Ip (v4Ihl v4Protocol v4MF v4FragmentOffset)

def addr : Side → UInt32
  | .agent => 0xc0000207
  | .server => 0xc0000235

def addrBytes (ep : Side) := TcpProtoSpec.beBytes 4 (addr ep).toNat

def ipCfg (ep : Side) : IpSpec.Config :=
  { IpSpec.RfcExamples.config with local4 := (· == addrBytes ep), upper4 := (· == 6) }

def delivery (ep : Side) (p : Bytes) : StackBoundary.IpDelivery :=
  IpSpec.delivery4 (IpSpec.header4 p) (IpSpec.payload4 p) (IpSpec.datagram4 p)
    (IpSpec.mayReport4 (ipCfg ep) (IpSpec.datagram4 p) .unicast) (some (addrBytes ep))

structure ListenerPacket (ep : Side) (p : Bytes) : Prop where
  valid : IpSpec.WellFormed4 p
  addressed : IpSpec.Addressed4 (ipCfg ep) p .unicast
  ihl : v4Ihl p = 5
  whole : v4MF p = false ∧ v4FragmentOffset p = 0
  protocol : v4Protocol (IpSpec.header4 p) = 6
  localAddress : IpSpec.destination4 (IpSpec.header4 p) = addrBytes ep

theorem listener_handoff (s : IpSpec.Machine) (h : ListenerPacket ep p)
    (controls : s.controls = []) (errors : s.errors = []) :
    IpSpec.Transition (ipCfg ep) s (.packet4 p .unicast) (s.deliver (delivery ep p)) := by
  have len : (IpSpec.header4 p).length = 20 := by
    simp [IpSpec.header4, h.ihl, Nat.min_eq_left h.valid.1]
  have opts : (IpSpec.header4 p).drop 20 = [] := List.drop_eq_nil_of_le (by omega)
  have clean : IpSpec.Clean4 p := by
    unfold IpSpec.Clean4 IpSpec.optionsFault4 IpSpec.routeOpen4
    rw [opts, h.ihl]
    decide +kernel
  apply IpSpec.Transition.packet4 s (s.deliver (delivery ep p)) _ _ _
  · apply IpSpec.Receive4.whole _ s _ _ _ h.valid h.addressed clean h.whole (Or.inl rfl)
    have stamped : IpSpec.stampHeader4 s.now (some (addrBytes ep)) (IpSpec.header4 p) =
        IpSpec.header4 p := by
      simp [IpSpec.stampHeader4, len, IpSpec.stampArea, List.take_of_length_le (show
        (IpSpec.header4 p).length ≤ 20 by omega)]
    have dispatched := IpSpec.Dispatch4.upper (cfg := ipCfg ep) (h := IpSpec.header4 p)
      (payload := IpSpec.payload4 p) (fragmented := false) (invoking := IpSpec.datagram4 p)
      (reportable := IpSpec.mayReport4 (ipCfg ep) (IpSpec.datagram4 p) .unicast) s (some (addrBytes ep))
      (by rw [h.protocol]; decide) (by rw [h.protocol]; rfl) (by rw [h.localAddress]; cases ep <;> rfl)
    simpa only [stamped, delivery] using dispatched
  · exact IpSpec.IcmpDrain.done _ controls errors

def addressValue (bs : Bytes) : UInt32 := (TcpProtoSpec.be32At bs 0).toUInt32

def network (d : StackBoundary.IpDelivery) : TcpProtoSpec.Network :=
  .ipv4 (addressValue d.source).toBitVec (addressValue d.destination).toBitVec

def incoming (d : StackBoundary.IpDelivery) (seg : TcpProtoSpec.Segment) : TcpSpec.Incoming :=
  ⟨.v4 (addressValue d.source), .v4 (addressValue d.destination),
    { segment := TcpSpec.Segment.ofProto seg, ce := FictionetSpec.Ip.byteAt d.header 1 % 4 == 3 }⟩

/-- This profile silently drops decoder errors. A passing checksum and option parse
are required before the TCP host can inspect the socket tuple. -/
def receiveTcp (iss : TcpSpec.IssSource) (s : TcpSpec.Host) (d : StackBoundary.IpDelivery) :=
  match TcpProtoSpec.decode (network d) d.payload with
  | .error _ => s
  | .ok seg => s.receive (incoming d seg) iss {}

theorem default_choice (h : TcpSpec.Host) : TcpSpec.HostChoice h {} := by
  constructor <;> intro _ _ _ impossible <;> cases impossible

theorem listener_receive (s : TcpSpec.Host) (iss : TcpSpec.IssSource) (ep : Side) (p : Bytes) :
    let d := delivery ep p
    (∃ err, TcpProtoSpec.decode (network d) d.payload = .error err ∧ receiveTcp iss s d = s) ∨
    ∃ seg, TcpProtoSpec.decode (network d) d.payload = .ok seg ∧
      TcpProtoSpec.Received (network d) d.payload (.accept seg) ∧
      TcpCalled iss s (.receive (incoming d seg) {}) (receiveTcp iss s d) := by
  dsimp only
  cases e : TcpProtoSpec.decode (network (delivery ep p)) (delivery ep p).payload with
  | error err => exact .inl ⟨err, rfl, by simp [receiveTcp, e]⟩
  | ok seg => exact .inr ⟨seg, rfl, TcpProtoSpec.decode_received e,
      default_choice s, by simp [receiveTcp, e]⟩

/-- Pull only the named connection's data and only when the receiving service can
own the whole range. A refused item stays at the head of the host FIFO. -/
def hasRoom (cfg : ByteStream.Service.Config) (s : ByteStream.Service.State) : Bool :=
  let q := ByteStream.Transfer.footprints s.recv.queue
  !s.notices.closed && s.recv.ending.isNone && !s.recv.failed &&
    decide (q.length < cfg.recv.slots ∧ ByteStream.Ownership.visible q + cfg.recv.segment ≤ cfg.recv.bytes)

def pollData (id : Nat) (cfg : ByteStream.Service.Config) (s : ByteStream.Service.State)
    (h : TcpSpec.Host) : Option (HttpSpec.ByteStream.Range × TcpSpec.Host × ByteStream.Service.State) :=
  match h.userQueue.head? with
  | some (n, .data bs) =>
    let r : HttpSpec.ByteStream.Range := ⟨bs, bs.length⟩
    let result := ByteStream.Service.call cfg s (.receive (.data r))
    if n = id ∧ hasRoom cfg s ∧ result.1 = .received true then
      some (r, { h with userQueue := h.userQueue.drop 1 }, result.2)
    else none
  | _ => none

theorem poll_listener (id : Nat) (cfg : ByteStream.Service.Config) (s : ByteStream.Service.State)
    (h : TcpSpec.Host) (iss : TcpSpec.IssSource) :
    pollData id cfg s h = none ∨ ∃ r h' s', pollData id cfg s h = some (r,h',s') ∧
      TcpCalled iss h (.read (some (id,.data r.bytes))) h' ∧
      ByteStream.Service.call cfg s (.receive (.data r)) = (.received true, s') := by
  cases e : h.userQueue.head? with
  | none => exact .inl (by simp [pollData, e])
  | some x =>
    obtain ⟨n, effect⟩ := x
    cases effect <;> try (left; simp only [pollData, e]; done)
    rename_i bs
    let r : HttpSpec.ByteStream.Range := ⟨bs, bs.length⟩
    by_cases ok : n = id ∧ hasRoom cfg s ∧ (ByteStream.Service.call cfg s (.receive (.data r))).1 = .received true
    · obtain ⟨rfl, room, accepted⟩ := ok
      refine .inr ⟨r, { h with userQueue := h.userQueue.drop 1 }, (ByteStream.Service.call cfg s (.receive (.data r))).2, by simp only [r] at accepted; simp [pollData, e, room, r, accepted], ⟨e,rfl⟩, ?_⟩
      exact Prod.ext accepted rfl
    · exact .inl (by change ¬ (_ ∧ _ ∧ _) at ok; simpa only [pollData, e] using (ite_eq_right ok))

#print axioms listener_handoff
#print axioms listener_receive
#print axioms poll_listener
end EndToEnd.Http
