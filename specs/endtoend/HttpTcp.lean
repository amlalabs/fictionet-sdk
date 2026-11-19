import HttpIngress

namespace EndToEnd.Http.Transport
open TcpSpec

def peer : Side → Side | .agent => .server | .server => .agent

def iss (side : Side) : IssSource :=
  ⟨0, 0, fun _ _ => if side = .agent then 100 else 300⟩

def host (side : Side) : Host :=
  { addresses := [.v4 (addr side)], ip := {
      source := fun | .v4 _ => some (.v4 (addr side)) | _ => none
      pathMtu := fun _ => 1500, receiveMms := fun _ => 1480
      directedBroadcast := fun _ => false, optionOctets := fun _ _ => 0 } }

theorem source_sound (side : Side) : SourceSound (host side) := by
  intro remote localAddress eq
  cases remote <;> simp [host] at eq
  subst localAddress
  cases side <;> exact ⟨List.mem_singleton_self _, rfl, rfl⟩

def settings : Tcb :=
  { scaleEnabled := false, timestampsEnabled := false, sackEnabled := false
    ecnEnabled := false, nagle := false }

theorem valid_settings : ValidConfig settings := by
  simp only [ValidConfig, settings, Option.some.injEq, forall_eq']
  decide +kernel

def binding (side : Side) (clientPort : UInt16) : Binding :=
  match side with
  | .agent => ⟨some (.v4 (addr side)), clientPort, some ⟨.v4 (addr .server), 80⟩⟩
  | .server => ⟨some (.v4 (addr side)), 80, some ⟨.v4 (addr .agent), clientPort⟩⟩

def openAt (side : Side) (id : Nat) (port : UInt16) (h : Host) :=
  h.open id (binding side port) (side == .agent) settings
    (Http.openIss (iss side) h (binding side port)) {}

theorem open_step (side : Side) (id : Nat) (port : UInt16) (h : Host) :
    HostStep (iss side) h (openAt side id port h) :=
  .open _ _ _ _ _ _ _ valid_settings (by intro _ impossible; cases impossible)
    (Http.openIss_fresh _ _ _ _) (fun _ => Http.openIss_cycle _ _ _)

/-- Application calls on a connection. A write hands TCP an owned range;
TCP delivers owned ranges without read grants. -/
inductive UserOp where
  | write (span : ByteStream.Service.Range)
  | dispatch (n : Nat)
  | deliver
  | close

def UserOp.event : UserOp → TcpSpec.Event
  | .write span => .write span false
  | .dispatch n => .dispatch n
  | .deliver => .deliver
  | .close => .close

theorem command_step (side : Side) (h : Host) (id : Nat) (op : UserOp)
    (ready : h.connections.all (fun c => !c.engine.tcb.batchPending) = true) :
    HostStep (iss side) h (h.command id op.event (Http.commandIss (iss side) h id) {}) := by
  refine .command h id op.event _ {} ?_ ?_ ?_ ?_ (Http.commandIss_fresh _ _ _ _) ?_
    (fun _ _ _ _ => Http.commandIss_cycle _ _ _)
  · cases op <;> rfl
  · exact default_choice h
  · intro c mem eq
    cases op <;> trivial
  · intro c mem
    exact .inl (by simpa using List.all_eq_true.mp ready c mem)
  · cases op <;> trivial

def flagByte (f : Flags) : UInt8 :=
  UInt8.ofNat ([f.cwr,f.ece,f.urg,f.ack,f.psh,f.rst,f.syn,f.fin].foldl
    (fun n b => n * 2 + b.toNat) 0)

/-- The control enables MSS as its sole SYN option. Reject any other option
rather than silently removing it from the packet. -/
def segmentBytes (src dst : UInt32) (s : Segment) : Option Bytes := do
  let opts ← match s.options with
    | [] => some []
    | [.mss m] => some ([2,4] ++ TcpProtoSpec.beBytes 2 m.toNat)
    | _ => none
  let h := s.header
  let word := TcpProtoSpec.beBytes 2
  let long := TcpProtoSpec.beBytes 4
  let pre := word h.srcPort.toNat ++ word h.dstPort.toNat ++ long h.seq.toNat ++ long h.ack.toNat ++
    [(16 * (5 + opts.length / 4)).toUInt8, flagByte h.flags] ++ word h.window.toNat
  let post := word h.urgent.toNat ++ opts ++ s.data
  let net := TcpProtoSpec.Network.ipv4 src.toBitVec dst.toBitVec
  let check := TcpProtoSpec.computedChecksum net (pre ++ [0,0] ++ post)
  return pre ++ word check ++ post

def packet4 (ep : Side) (ident : Nat) (tcp : Bytes) : Bytes :=
  FictionetSpec.Ip.withChecksum ([69,0] ++ TcpProtoSpec.beBytes 2 (20 + tcp.length) ++
    TcpProtoSpec.beBytes 2 ident ++ [64,0,64,6,0,0] ++ addrBytes ep ++ addrBytes (peer ep)) 10 ++ tcp

def mac : Side → Bytes
  | .agent => [2,0,0,0,0,7]
  | .server => [2,0,0,0,0,53]

def ethernet (ep : Side) (p : Bytes) : Bytes :=
  mac (peer ep) ++ mac ep ++ [8,0] ++ p ++ List.replicate (46 - p.length) 0

structure SentFrame where
  side : Side
  packet : Bytes
  frame : Bytes
  segment : TcpProtoSpec.Segment
  ordinal : Nat

def frameFor (ep : Side) (ident ordinal : Nat) (out : TcpSpec.IpOutput) : Option SentFrame := do
  let .send o := out | none
  guard (o.pair.localSocket.address == .v4 (addr ep) && o.pair.remoteSocket.address == .v4 (addr (peer ep)))
  guard (o.dontFragment && o.ttl == 64 && o.diffserv == 0 && o.ecn == 0 && o.sourceRoute.isNone)
  let bytes ← segmentBytes (addr ep) (addr (peer ep)) o.segment
  let p := packet4 ep ident bytes
  let wire := ethernet ep p
  let .ok eth := Link.Eth.decode wire | none
  let .typed 2048 payload := eth.payload | none
  guard (eth.dst.toList == mac (peer ep) && eth.src.toList == mac ep && IpSpec.datagram4 payload == p)
  let d := delivery (peer ep) payload
  let .ok seg := TcpProtoSpec.decode (network d) d.payload | none
  let orig := o.segment.toProto
  guard (seg == { orig with header := { orig.header with checksum := seg.header.checksum, dataOffset := seg.header.dataOffset } })
  return ⟨ep, p, wire, seg, ordinal⟩

end EndToEnd.Http.Transport
