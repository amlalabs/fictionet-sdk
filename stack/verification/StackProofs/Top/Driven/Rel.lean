import StackForm
import FictionetInterfaceDatagrams
import StackProofs.Top.Driven.Own
import LinkLayer.Effect.Advance
import StackProofs.Lemmas.Driven.Joins

/-! # The driven stack's relation and its meeting the RFC specs

* `Rel`: each layer related by its own `MeetsRfc` relation to its part of
  the log and to what crossed its sides; the four joined (`Joins`, with
  each layer's own API left out of the join); and the stack's own facts
  (`Own`).
* `Returns`: every entrance returns on any argument, a stack's emit on the
  plan its prepare gave and a buffer of that plan's length.
* `Crossed m H H'`: what crossed the stack's outer sides at a call that
  moved `m`:
  a delivery offers the link exactly the frame it was given (a complete
  short Ethernet frame zero-padded to 60 octets, as `deliver_short_eth`
  shows it, ruling S5); an emit hands down exactly the octets written;
  every other call neither.
* `MeetsRfc`: each layer meets its own RFC spec (the link's relation also
  kept by `Link::advance`, as `LinkDriven.link_driven_meets_rfc` gives
  it, `AdvanceKeeps`) and every related state is `Rel` of the four; every entrance returns from a related state; every
  call keeps the relation, each part's log grown by events at the clock
  that part reads at the stack's time and finishable (`StackWithin`), and
  what crossed grown as `Crossed` says.

TCP's takes and API at the device MTU (unit T1, #307) and IP's API with
the learned path MTU (unit D-I2) are parameters, so the release theorem
(`NetTop.net_driven_meets_rfc`) names them; the link's and UDP's are the
translated ones. -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

/-! ## The stack's seams -/

/-- A frame below the link. -/
abbrev Frame := fictionet_interface_frames.Wire (Slice U8)
/-- The device below the link. -/
abbrev Device := fictionet_interface_frames.Device
/-- A SEND's error. -/
abbrev Refusal := fictionet_interface_datagrams.SendRefusal
/-- A packet the link hands IP. -/
abbrev ToIp := fictionet_interface_packets.ToIp (Slice U8)
/-- What IP asks the link to send. -/
abbrev LinkReq := fictionet_interface_packets.Frame U32
/-- A record IP hands a transport. -/
abbrev IpUp := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.Errored (Slice U8))
/-- What a transport asks IP to send. -/
abbrev IpReq := fictionet_interface_datagrams.IpSend U32 Unit
/-- A transport's refusal of a record IP handed it. -/
abbrev Unreachable :=
  fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))
/-- What TCP hands up. -/
abbrev TcpUp := fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
  fictionet_interface_streams.tcp.TcpError
/-- What UDP hands up. -/
abbrev UdpUp := fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
  fictionet_interface_datagrams.IcmpMessage

/-- What crossed the link's sides. -/
abbrev LinkEv (Q A : Type) :=
  Ev Frame ToIp LinkReq fictionet_interface_packets.Taken Device Device Q A Refusal
/-- What crossed IP's sides. -/
abbrev IpEv (Q A : Type) :=
  Ev ToIp IpUp IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) LinkReq
    fictionet_interface_packets.Taken Q A Refusal
/-- What crossed TCP's sides. -/
abbrev TcpEv (Q X : Type) :=
  Ev IpUp TcpUp fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError IpReq Unreachable
    Q X Refusal
/-- What crossed UDP's sides. -/
abbrev UdpEv (Q X : Type) :=
  Ev IpUp UdpUp fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError IpReq
    Unreachable Q X Refusal
/-- What crossed the stack's outer sides: frames below and down, the
transports' records, refusals and API calls above and up. -/
abbrev DrivenEv (Q₃ X₃ Q₄ X₄ : Type) :=
  StackEv Frame TcpUp UdpUp fictionet_core.layer.NoUnit fictionet_core.layer.NoUnit
    fictionet_interface_streams.tcp.TcpError fictionet_interface_datagrams_with_ports.RecvError
    Device Device Q₃ X₃ Q₄ X₄ Refusal

/-- The translated `Routed` on IP's records: the protocol number a record
is for. -/
abbrev upRouted :=
  fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted
    (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8))

/-- The link as a layer of calls (the translated `Takes`). -/
abbrev linkTakes :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple
    fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32

/-- The link's own API: `Link::call`. -/
def linkApi : Api LinkState fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer where
  call s now q :=
    fictionet_layer_link.Link.call
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s now q

/-- IP as a layer of calls (the translated `Takes`). -/
abbrev ipTakes :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
    IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661

/-- UDP's own API: `Udp::call`, with the buffer it writes. -/
def udpApi {UX UM UP UR UAD : Type} (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD) :
    Api (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) where
  call s now qy := do
    let (x, s', out') ← fictionet_layer_udp.Udp.call umem s now qy.1 qy.2
    ok ((x, out'), s')


variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}

/-! ## The relation -/

variable {E₁ E₂ E₃ E₄ Q₁ A₁ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}

/-- **The driven relation.** Each layer related by its own relation to its
part of the log `g` and to what crossed its sides; link and IP joined, the
link's own API calls and answers left out of the join; IP joined to the
merge of TCP and UDP by their protocol numbers (TCP first, as
`Transports::arrive` asks TCP's number first); the frames below and down the
link's, the transports' items above and up the stack's; and the stack's own
facts. -/
def Rel (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop)
    (Rel₂ : IpState → List E₂ → List (IpEv Q₂ A₂) → Prop)
    (Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop)
    (Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop)
    (s : State M Bf Rn Rw Ow UX UM UP UR UAD) (g : List (Part E₁ E₂ E₃ E₄))
    (H : List (DrivenEv Q₃ X₃ Q₄ X₄)) : Prop :=
  ∃ h₁ h₂ hp h₃ h₄,
    Rel₁ s.stack.link (bottoms g) h₁ ∧ Rel₂ s.stack.ip (middles g) h₂ ∧
    Rel₃ s.up.tcp (firsts g) h₃ ∧ Rel₄ s.up.udp (seconds g) h₄ ∧
    Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL h₁ h₂ hp h₃ h₄ H ∧
    Own s

/-! ## Every entrance returns -/

/-- **No panic.** From `s`, every entrance of the stack `net` calls returns,
on any argument; an emit on the plan its prepare gave and a buffer of the
plan's length. -/
structure Returns (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (s : State M Bf Rn Rw Ow UX UM UP UR UAD) : Prop where
  advance_clock : ∀ raw, ∃ r, Stack.advance_clock s.stack raw = ok r
  advance_link_now : ∃ r, Stack.advance_link_now s.stack = ok r
  clamped_now : ∀ raw, ∃ r, Stack.clamped_now s.stack raw = ok r
  deliver_frame : ∀ frame, ∃ r, Stack.deliver_frame (transportsUpper tmem umem) s.stack s.up frame = ok r
  deliver_frame_ip : ∀ frame, ∃ r, Stack.deliver_frame_ip (transportsUpper tmem umem) s.stack s.up frame = ok r
  deliver_frame_eth : ∀ frame, ∃ r, Stack.deliver_frame_eth (transportsUpper tmem umem) s.stack s.up frame = ok r
  poll_maintenance_now : ∃ r, Stack.poll_maintenance_now s.stack = ok r
  sync6 : ∃ r, Stack.sync6 s.stack = ok r
  prepare_link : ∃ r, tx.Stack.prepare_link s.stack = ok r
  emit_link : ∀ plan st₁, tx.Stack.prepare_link s.stack = ok (some plan, st₁) →
    ∀ out : Slice U8, out.length = plan.frame_len.val → ∃ r, tx.Stack.emit_link st₁ plan out = ok r
  prepare_ip : ∃ r, tx.Stack.prepare_ip s.stack = ok r
  emit_ip : ∀ plan st₁, tx.Stack.prepare_ip s.stack = ok (some (.Emit plan), st₁) →
    ∀ out : Slice U8, out.length = plan.frame_len.val → ∃ r, tx.Stack.emit_ip st₁ plan out = ok r
  prepare_tcp_ip : ∃ r, tx.Stack.prepare_tcp_ip tmem s.stack s.up.tcp = ok r
  emit_tcp_ip : ∀ plan st₁ tcp₁,
    tx.Stack.prepare_tcp_ip tmem s.stack s.up.tcp = ok (.Emit plan, st₁, tcp₁) →
    ∀ out : Slice U8, out.length = plan.total.val →
      ∃ r, tx.Stack.emit_tcp_ip tmem st₁ tcp₁ plan out = ok r
  prepare_tcp_eth : ∃ r, tx.Stack.prepare_tcp_eth tmem s.stack s.up.tcp = ok r
  emit_tcp_eth : ∀ plan st₁ tcp₁,
    tx.Stack.prepare_tcp_eth tmem s.stack s.up.tcp = ok (.Emit plan, st₁, tcp₁) →
    ∀ out : Slice U8, out.length = plan.frame_len.val →
      ∃ r, tx.Stack.emit_tcp_eth tmem st₁ tcp₁ plan out = ok r
  prepare_udp_ip : ∃ r, tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok r
  emit_udp_ip : ∀ plan st₁ udp₁,
    tx.Stack.prepare_udp_ip umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁) →
    ∀ out : Slice U8, out.length = plan.total.val →
      ∃ r, tx.Stack.emit_udp_ip umem st₁ udp₁ plan out = ok r
  prepare_udp_eth : ∃ r, tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok r
  emit_udp_eth : ∀ plan st₁ udp₁,
    tx.Stack.prepare_udp_eth umem s.stack s.up.udp = ok (.Emit plan, st₁, udp₁) →
    ∀ out : Slice U8, out.length = plan.frame_len.val →
      ∃ r, tx.Stack.emit_udp_eth umem st₁ udp₁ plan out = ok r
  udp_pull : ∃ r, (udpTakes umem).pull s.up.udp s.stack.last_now = ok r
  tcp_call : ∀ q, ∃ r, TcpProtoSpec.HostCalls.inPlaceCall tmem s.up.tcp s.stack.last_now q = ok r
  udp_call : ∀ q out, ∃ r, fictionet_layer_udp.Udp.call umem s.up.udp s.stack.last_now q out = ok r
  seat : ∀ place row, ∃ r, fictionet_layer_tcp.Tcp.seat tmem s.up.tcp place row = ok r
  unseat : ∀ place, ∃ r, fictionet_layer_tcp.Tcp.unseat tmem s.up.tcp place = ok r
  last_now : ∃ r, Stack.impl.last_now s.stack = ok r
  medium : ∃ r, Stack.medium s.stack = ok r
  is_ip_medium : ∃ r, Stack.is_ip_medium s.stack = ok r
  config_gen : ∃ r, Stack.impl.config_gen s.stack = ok r
  sources : ∃ r, Stack.impl.sources s.stack = ok r
  sizes : ∃ r, Stack.impl.sizes s.stack = ok r
  addresses : ∃ r, Stack.impl.addresses s.stack = ok r
  link_mtu : ∃ r, Stack.link_mtu s.stack = ok r
  path_mtu : ∀ destination, ∃ r, Stack.path_mtu s.stack destination = ok r
  receive_limit : ∃ r, Stack.receive_limit s.stack = ok r
  reassembly_timeout_ms : ∃ r, Stack.reassembly_timeout_ms s.stack = ok r
  any_ip : ∃ r, Stack.any_ip s.stack = ok r
  has_group4 : ∀ group, ∃ r, Stack.has_group4 s.stack group = ok r
  has_group6 : ∀ group, ∃ r, Stack.has_group6 s.stack group = ok r
  link_failed : ∃ r, Stack.impl.link_failed s.stack = ok r
  has_link_owed : ∃ r, tx.Stack.has_link_owed s.stack = ok r
  needs_link_drain : ∃ r, tx.Stack.needs_link_drain s.stack = ok r
  needs_ip_drain : ∃ r, tx.Stack.needs_ip_drain s.stack = ok r
  has_ip_owed : ∃ r, tx.Stack.has_ip_owed s.stack = ok r
  ip_head_waits_on_link : ∃ r, tx.Stack.ip_head_waits_on_link s.stack = ok r
  lower_wake : ∃ r, Stack.lower_wake s.stack = ok r
  next_poll_ms : ∀ raw wake, ∃ r, Stack.next_poll_ms s.stack raw wake = ok r
  poll_delay_ms : ∀ raw wake, ∃ r, Stack.poll_delay_ms s.stack raw wake = ok r
  udp_max_sizes : ∀ src dst tos, ∃ r, Stack.udp_max_sizes s.stack src dst tos = ok r

/-! ## What crossed the outer sides -/

/-- The octets `o` are a received frame as the link is offered it: a
complete short Ethernet frame zero-padded to the least frame, as
`deliver_short_eth` pads it (ruling S5); any other frame as it came. -/
def Shown (eth : Bool) (frame : Slice U8) (o : List U8) : Prop :=
  (eth = true ∧ is_complete_short_eth frame = ok true →
      o = pad fictionet_layer_link.MIN_FRAME.val frame.val) ∧
    (¬ (eth = true ∧ is_complete_short_eth frame = ok true) → o = frame.val)

/-- A delivery: exactly the frame shown came to the link from below (taken
or left), and nothing went down. -/
def Delivered (eth : Bool) (frame : Slice U8) (H H' : List (DrivenEv Q₃ X₃ Q₄ X₄)) : Prop :=
  (∃ w : Frame, came H' = came H ++ [.record w] ∧ Shown eth frame w.bytes.val) ∧
    downs H' = downs H

/-- An emit: exactly the octets written went down, and nothing came from
below. -/
def Emitted (out' : Slice U8) (H H' : List (DrivenEv Q₃ X₃ Q₄ X₄)) : Prop :=
  came H' = came H ∧ ∃ d, downs H' = downs H ++ [.unit d out'.val]

/-- No frame crossed the outer sides. -/
def Quietly (H H' : List (DrivenEv Q₃ X₃ Q₄ X₄)) : Prop :=
  came H' = came H ∧ downs H' = downs H

/-- **What crossed at one call**, by what it moved: a received frame came to
the link as shown; a written frame went down; otherwise no frame. -/
def Crossed : Moved → List (DrivenEv Q₃ X₃ Q₄ X₄) → List (DrivenEv Q₃ X₃ Q₄ X₄) → Prop
  | .took eth frame, H, H' => Delivered eth frame H H'
  | .wrote out', H, H' => Emitted out' H H'
  | .quiet, H, H' => Quietly H H'

/-! ## The form -/

/-- `Link::advance` keeps the link's relation, its log grown by events at
the call's clock that take nothing, and on time: the third part of
`LinkDriven.link_driven_meets_rfc`, which the stack's `advance_link_now`
(`Call.clock` on Ethernet) needs besides the link's `MeetsRfc`. -/
def AdvanceKeeps {E₁ B₁ U₁ W₁ D₁ Q₁ A₁ : Type} (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (Rel₁ : LinkState → List E₁ → List (LinkEv Q₁ A₁) → Prop) : Prop :=
  ∀ {s l h} (now : U64), Rel₁ s l h →
    ∃ es, Rel₁ (LinkEffect.advancedLink s now) (l ++ es) h ∧ r₁.At (r₁.clock l now) es ∧
      OnTime r₁ l es (r₁.clock l now) (r₁.clock l now)

variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}

/-- **The driven stack meets its RFC specs.** -/
structure MeetsRfc (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (ipApi : Api IpState Q₂ A₂)
    (tcpTakes : fictionet_core.layer.Takes (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) IpUp TcpUp Unreachable
      fictionet_interface_streams.tcp.TcpError fictionet_core.layer.NoUnit IpReq Refusal Unit)
    (tcpApi : Api (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) Q₃ X₃)
    (r₁ : Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
      (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
      (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (Item Device Device))
    (r₂ : Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
      (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
      (Item LinkReq fictionet_interface_packets.Taken))
    (r₃ : Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Reading B₃ U₃ W₃ D₃ (Took IpUp Refusal) (Told TcpUp X₃ Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_streams.tcp.TcpError Q₃)
      (Item IpReq Unreachable))
    (r₄ : Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Reading B₄ U₄ W₄ D₄ (Took IpUp Refusal)
      (Told UdpUp (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8) Refusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item IpReq Unreachable))
    (b₁ b₂ b₃ b₄ : Nat) (back : Device → Frame → Prop)
    (bk₁ : fictionet_interface_packets.Taken → ToIp → Prop) (bk₂ : Unreachable → IpUp → Prop)
    (u₃ : fictionet_interface_streams.tcp.TcpError → TcpUp → Prop)
    (u₄ : fictionet_interface_datagrams_with_ports.RecvError → UdpUp → Prop)
    (DRel : State M Bf Rn Rw Ow UX UM UP UR UAD → List (Part E₁ E₂ E₃ E₄) →
      List (DrivenEv Q₃ X₃
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
        (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
          fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop)
    (sz₀ : Device → Nat → Prop := fun _ _ => True) (sz₁ : LinkReq → Nat → Prop := fun _ _ => True)
    (sz₂ : IpReq → Nat → Prop := fun _ _ => True)
    (sz₃ : fictionet_core.layer.NoUnit → Nat → Prop := fun _ _ => True)
    (sz₄ : fictionet_core.layer.NoUnit → Nat → Prop := fun _ _ => True) : Prop where
  /-- Each layer meets its own RFC spec, the link's relation kept by
  `Link::advance`, and every related state is `Rel` of the four. -/
  parts : ∃ (Rel₁ : LinkState → List E₁ →
        List (LinkEv fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer) → Prop)
      (Rel₂ : IpState → List E₂ → List (IpEv Q₂ A₂) → Prop)
      (Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop)
      (Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ →
        List (UdpEv (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
          (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
            fictionet_interface_datagrams.IcmpMessage) × Slice U8)) → Prop),
    Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ ∧ AdvanceKeeps r₁ Rel₁ ∧
    Machines.Calls.MeetsRfc ipTakes ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ ∧
    Machines.Calls.MeetsRfc tcpTakes tcpApi r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ ∧
    Machines.Calls.MeetsRfc (udpTakes umem) (udpApi umem) r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ ∧
    ∀ {s g H}, DRel s g H → Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H
  /-- From a related state every entrance returns, on any argument. -/
  returns : ∀ {s g H}, DRel s g H → Returns tmem umem s
  /-- Every call keeps the relation: each part's log grows by events at the
  clock that part reads at the stack's time and stays finishable
  (`StackWithin`), and what crossed grows by exactly the frame taken or
  written. -/
  keeps : ∀ {s s' m g H}, DRel s g H → Call tmem umem s s' m →
    ∃ H', StackWithin r₁ r₂ r₃ r₄ DRel g s.stack.last_now s' H' ∧ Crossed m H H'

end StackDriven
