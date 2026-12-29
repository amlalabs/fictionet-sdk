import RfcFormLinkCalls.Memory
import CallTime
import LayerRfc

/-! # The calls the stack makes on its link

`Calls` holds every call `crates/stack/src/lib.rs` and `crates/stack/src/tx.rs` make on the link, `shipped m` is the
translated code of each, over the memory `m`. The acceptance statements of the link are over `Calls`, so the theorem to
prove is the statement at `shipped m` for every `m`, and a wrong link is `shipped` with one call changed.

`Link::call`, `deferred`, `unsent` and `set_addresses` are not here: the stack never calls them.

`Reached` is every state those calls reach from `Link::new`, with the caller's clock. A setting can come
at a clock the link has not seen yet (a poll with nothing due leaves the link's clock where it was), so
the two clocks are apart. The calls that read the link's own clock (`header`, `send_to`, `wrap`) come
only once the link has the caller's: the stack advances it before every send (`prepare_lower`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkCalls

/-- A datagram's request. -/
abbrev Request := fictionet_interface_packets.Frame U32

/-- A frame received. -/
abbrev Received := fictionet_interface_frames.Wire (Slice U8)

/-- The calls the stack makes on its link. -/
structure Calls (m : LinkMemory) where
  new : memory.Config → m.Arenas → Medium → Std.Array U8 6#usize → Sources → U32 →
    Result (Option m.State)
  /-- `arrive`, `refused`, `pull`, `header`, `want`, `want_retry`, `resolving_v6`, `prepare`, `emit`,
  `wrap` and `wake`. -/
  takes : fictionet_core.layer.Takes m.State Received (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_frames.Device fictionet_interface_packets.Taken Request
    fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal Unit
  advance : m.State → U64 → Result m.State
  send_to : m.State → Request → Result (SendTo × m.State)
  wrap_resolved : m.State → U64 → Request → Std.Array U8 6#usize → Slice U8 → Result (m.State × Slice U8)
  learn : m.State → U32 → Std.Array U8 6#usize → U64 → Insert → Announced → Result (Bool × m.State)
  address4 : m.State → fictionet_interface_packets.Address4Request → Result m.State
  set_ipv4_broadcasts : m.State → Slice U32 → Result m.State
  request : m.State → U64 → fictionet_interface_packets.AddressRequest → Result m.State
  set_hardware_addr : m.State → Option (Std.Array U8 6#usize) → Result (Bool × m.State)
  set_receive_limit : m.State → Usize → Result m.State
  receive_limit : m.State → Result Usize
  hardware_addr : m.State → Result (Option (Std.Array U8 6#usize))
  ipv6_disabled : m.State → Result Bool
  supports_family : m.State → fictionet_core.addresses.Address → Result Bool

/-- The code that ships. -/
def shipped (m : LinkMemory) : Calls m where
  new := Link.new m.mem
  takes := m.takes
  advance := Link.advance m.mem
  send_to := Link.send_to m.mem
  wrap_resolved := Link.wrap_resolved m.mem
  learn := Link.learn m.mem
  address4 := Link.address4 m.mem
  set_ipv4_broadcasts := Link.set_ipv4_broadcasts m.mem
  request := discovery.Link.request m.mem
  set_hardware_addr := Link.set_hardware_addr m.mem
  set_receive_limit := Link.set_receive_limit m.mem
  receive_limit := Link.impl.receive_limit m.mem
  hardware_addr := Link.hardware_addr m.mem
  ipv6_disabled := Link.ipv6_disabled m.mem
  supports_family := Link.supports_family m.mem

/-- `s` is reached from `Link::new` by the calls `calls`, and the caller's clock is at `t`. -/
inductive Reached {m : LinkMemory} (calls : Calls m) : m.State → U64 → Prop
  | new {config arenas medium address sources mtu s}
      (made : calls.new config arenas medium address sources mtu = ok (some s)) : Reached calls s 0#u64
  | later {s t t'} (before : Reached calls s t) (le : t.val ≤ t'.val) : Reached calls s t'
  | advance {s t s'} (before : Reached calls s t) (ran : calls.advance s t = ok s') : Reached calls s' t
  | arrive {s t frame answer s'} (before : Reached calls s t)
      (ran : calls.takes.arrive s t frame = ok (answer, s')) : Reached calls s' t
  | refused {s t why s'} (before : Reached calls s t)
      (ran : calls.takes.refused s t why = ok s') : Reached calls s' t
  | pull {s t record s'} (before : Reached calls s t)
      (ran : calls.takes.pull s t = ok (record, s')) : Reached calls s' t
  | prepare {s t answer s'} (before : Reached calls s t)
      (ran : calls.takes.LayerInst.prepare s t = ok (answer, s')) : Reached calls s' t
  | emit {s t header s' out s'' out'} (before : Reached calls s t)
      (offered : calls.takes.LayerInst.prepare s t = ok (some header, s')) (room : out.length = header.len.val)
      (ran : calls.takes.LayerInst.emit s' t out = ok (s'', out')) : Reached calls s'' t
  | want {s t request s'} (before : Reached calls s t)
      (ran : calls.takes.LayerInst.want s t request = ok s') : Reached calls s' t
  | want_retry {s t request retry s'} (before : Reached calls s t)
      (ran : calls.takes.LayerInst.want_retry s t request = ok (retry, s')) : Reached calls s' t
  | header {s t request answer s'} (before : Reached calls s t) (clock : s.now = Machines.callNow t)
      (ran : calls.takes.LayerInst.header s request = ok (answer, s')) : Reached calls s' t
  | wrap {s t request header s' out s'' out'} (before : Reached calls s t) (clock : s.now = Machines.callNow t)
      (answered : calls.takes.LayerInst.header s request = ok (.Now header, s'))
      (room : out.length = header.len.val + request.bytes.val)
      (ran : calls.takes.LayerInst.wrap s' t request out = ok (s'', out')) : Reached calls s'' t
  | send_to {s t request answer s'} (before : Reached calls s t) (clock : s.now = Machines.callNow t)
      (ran : calls.send_to s request = ok (answer, s')) : Reached calls s' t
  | wrap_resolved {s t request mac s' out s'' out'} (before : Reached calls s t)
      (clock : s.now = Machines.callNow t) (answered : calls.send_to s request = ok (.Now mac, s'))
      (room : out.length = HEADER.val + request.bytes.val)
      (ran : calls.wrap_resolved s' t request mac out = ok (s'', out')) : Reached calls s'' t
  | learn {s t address mac merged s'} (before : Reached calls s t)
      (ran : calls.learn s address mac t .Yes .No = ok (merged, s')) : Reached calls s' t
  | address4 {s t request s'} (before : Reached calls s t)
      (ran : calls.address4 s request = ok s') : Reached calls s' t
  | set_ipv4_broadcasts {s t broadcasts s'} (before : Reached calls s t)
      (ran : calls.set_ipv4_broadcasts s broadcasts = ok s') : Reached calls s' t
  | request {s t request s'} (before : Reached calls s t)
      (ran : calls.request s t request = ok s') : Reached calls s' t
  | set_hardware_addr {s t address taken s'} (before : Reached calls s t)
      (ran : calls.set_hardware_addr s address = ok (taken, s')) : Reached calls s' t
  | set_receive_limit {s t limit s'} (before : Reached calls s t)
      (ran : calls.set_receive_limit s limit = ok s') : Reached calls s' t

end LinkCalls
