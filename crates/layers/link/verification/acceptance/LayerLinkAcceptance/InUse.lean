import LayerLinkAcceptance.Calls
import LinkLayer.Top.ArpReads
import LinkLayer.Top.Learned
import LinkLayer.Top.Deps.Crossed
import LinkLayer.Top.Form.Requests
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.StationAddress
import RfcFormLinkReading

/-! # What the link must do in the running stack

`Meets calls`: every link the constructor builds, on every medium and for every device MTU, meets the
rules of `rfc/link` through the calls the stack makes, while its user changes the settings. The theorem
to prove is `Meets (shipped m)` for every memory `m`.

The rules are `linkConfigRfc`: RFC 826, 894, 1122, 4861 and 4862 as `rfc/link` has them, with one event
for each setting. `Machines.Calls.MeetsRfc` says what `arrive`, `refused`, `pull`, `header`, `wrap`,
`want`, `prepare`, `emit` and `wake` may do under them. The rest is said here:

* `Limited`: the receive limit in force is the one set last, and a longer frame is dropped.
* `Unwraps`: the stack takes an IPv4 packet out of its frame itself, past `arrive`, as `arrive` would.
* `Reads`: what the stack reads of the link is what was set.
* `Sends`: `send_to`, `wrap_resolved`, `want_retry` and `resolving_v6`, which the stack uses beside the
  layer's own `header` and `wrap`; and the 14 octets it writes itself in front of a TCP segment to an
  IPv4 next hop (`emit_tcp_eth`).
* `Settings`: each setting is taken, whatever the caller's clock, and is in the log as the event it is.
  So the link must act by it from then on.

Not said here: which rows of the IPv6 table an install leaves (`InstallRule`); that the token a
waiting datagram is told is the one its failure notice carries. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkCalls
open _root_.Link.Calls (LinkMemory placesOf)

set_option autoImplicit false

namespace LinkInUse

variable {m : LinkMemory}

/-- The rules' reading of what the constructor is given. -/
def configOf (config : memory.Config) (arenas : m.Arenas) (medium : Medium)
    (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) : _root_.Link.Calls.Config :=
  _root_.Link.Calls.linkLayerConfig address sources.nd
    (match medium with | .Ip => true | .Ethernet => false) nd.sample_from KEEP_MS
    config.unreachable_ms config.upward_notices nd.REACHABLE_TIME_MS
    (_root_.Link.Calls.linkRouterPlaces m.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst arenas.routers6)
    (placesOf m.noticesRef arenas.owed_up).length mtu

/-- A link, the receive limit its user set, the log and what crossed. -/
abbrev Relation (m : LinkMemory) := Usize → m.State → List LinkConfigEv → LinkCrossed → Prop

/-- The same with the caller's clock, which can be ahead of the link's. -/
abbrev AheadRelation (m : LinkMemory) := Usize → m.State → U64 → List LinkConfigEv → LinkCrossed → Prop

/-- The stack makes no call of `Link::call`. -/
def noCalls : Machines.Calls.Api m.State fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer where
  call s _ _ := ok (.Done, s)
  admits _ _ := False

/-- `events` only move the clock, to `t` at most, and drop ARP entries out of date by then. -/
def JustTime (t : U64) (events : List LinkConfigEv) : Prop :=
  ∀ e ∈ events, (∃ u, u ≤ t.val ∧ e = .normal (.tick u)) ∨
    ∃ u table after, u ≤ t.val ∧ e = .normal (.station (.flush u table after))

/-- A frame longer than the limit is dropped, and only the clock moves. -/
def Limited (calls : Calls m) (Rel : Relation m) : Prop :=
  ∀ {limit s l h} (now : U64) (frame : Received), Rel limit s l h → limit.val < frame.bytes.length →
    ∃ s' events, calls.takes.arrive s now frame = ok (.Done, s') ∧ JustTime now events ∧
      Rel limit s' (l ++ events) (h ++ [.offered frame])

/-- An IPv4 packet for the station, which the stack takes out of its frame itself: it only tells the link
the time (`deliver_frame_eth`), or nothing on bare IP (`deliver_frame_ip`). That is what `arrive` does. -/
structure Unwraps (calls : Calls m) (medium : Medium) (Rel : Relation m) : Prop where
  ethernet : ∀ {limit s l h} (now : U64) (frame : Received), medium = .Ethernet → Rel limit s l h →
    60 ≤ frame.bytes.length → frame.bytes.length ≤ 1996 → frame.bytes.length ≤ limit.val →
    frame.bytes.val.take 6 = s.address.val → (frame.bytes.val.drop 12).take 2 = [0x08#u8, 0x00#u8] →
    ∃ s' packet, calls.advance s now = ok s' ∧ packet.val = frame.bytes.val.drop 14 ∧
      calls.takes.arrive s now frame = ok (.Up (.Packet (.Ipv4 packet .Unicast)), s')
  bare : ∀ {limit s l h} (now : U64) (frame : Received), medium = .Ip → Rel limit s l h →
    frame.bytes.length ≤ limit.val → (∃ first ∈ frame.bytes.val.head?, first.val / 16 = 4) →
    calls.takes.arrive s now frame = ok (.Up (.Packet (.Ipv4 frame.bytes .Unicast)), s)

/-- What the stack reads: the limit, the address set last, and whether IPv6 runs (RFC 8200 5: on a link
that carries 1280 octets). -/
structure Reads (calls : Calls m) (medium : Medium) (mtu : U32) (c₀ : _root_.Link.Calls.Config)
    (Rel : Relation m) : Prop where
  receive_limit : ∀ {limit s l h}, Rel limit s l h → calls.receive_limit s = ok limit
  hardware_addr : ∀ {limit s l h}, Rel limit s l h →
    match medium with
    | .Ethernet => calls.hardware_addr s = ok (some s.address) ∧
        _root_.Link.Calls.linkMacOf s.address = (linkAddress c₀ l).mac
    | .Ip => calls.hardware_addr s = ok none
  /-- The IPv4 addresses, which the stack reads as rows to take them back: the rows are the addresses the
  rules hold, no other and none left out, each in one row. The order is free: no RFC names one. -/
  addresses4 : ∀ {limit s l h}, Rel limit s l h → ∃ cs, Machines.Rfc.Runs (fun x => x = linkConfigInit c₀)
      (LinkConfigStep c₀) l cs ∧
    let rows := (s.addresses.val.take s.addresses_len.val).map fun a => (0x0800, bytes4 a)
    rows.Nodup ∧ ∀ a, a ∈ rows ↔ a ∈ cs.state.addrs4
  ipv6_disabled : ∀ {limit s l h}, Rel limit s l h → calls.ipv6_disabled s = ok (decide (mtu.val < 1280))
  supports_family : ∀ {limit s l h} (address : fictionet_core.addresses.Address), Rel limit s l h →
    calls.supports_family s address = ok (match address with
      | .V4 _ => true
      | .V6 _ => decide (1280 ≤ mtu.val))

/-- The IPv6 next hop of `request` has an address resolution open in the rules' state `cs`. -/
def Resolving (cs : LinkConfigState) (request : Request) : Prop :=
  ∃ hop entry, (∃ octets, request.next_hop = .V6 octets) ∧
    hop.toList = _root_.Link.Calls.linkAddressOf request.next_hop ∧
    cs.state.nd.cache hop = some entry ∧ entry.reach = .incomplete

/-- A state the rules allow after the log `l`. -/
def After (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (cs : LinkConfigState) : Prop :=
  Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs

/-- `events` are the start of a call at `t` after the log `l`: the clock moves (`JustTime`), and the solicitations owed while
the address to send them from is under test are put off to `t` (`nsUnsendable`, which the rules allow at no other time). -/
def CallStarts (c₀ : _root_.Link.Calls.Config) (l : List LinkConfigEv) (t : U64) (events : List LinkConfigEv) : Prop :=
  (∀ e ∈ events, JustTime t [e] ∨ ∃ target act, e = .normal (.nsUnsendable t.val target act)) ∧
  ∀ cs, After c₀ l cs → cs.state.nd.ipv6Disabled = false → cs.state.nd.AwaitsTest →
    ∀ p ∈ cs.state.nd.owedNs, .normal (.nsUnsendable t.val p.1 p.2) ∈ events

/-- The calls the stack sends through. -/
structure Sends (calls : Calls m) (medium : Medium) (c₀ : _root_.Link.Calls.Config) (Rel : Relation m) : Prop where
  /-- `send_to` answers what `header` does, with the destination in place of the lengths, which are the
  Ethernet header's 14 octets and the least frame's 60. `wrap_resolved` to that destination is the
  layer's `wrap`. To an IPv4 next hop it leaves the link as it was and writes the destination, the
  link's own address and 0800 (RFC 894): the octets the stack writes itself for TCP. -/
  send_to : ∀ {limit s l h} (request : Request), Rel limit s l h → ∃ answer s',
    calls.takes.LayerInst.header s request = ok (answer, s') ∧ Rel limit s' l h ∧
    match answer with
    | .Now header => ∃ mac, calls.send_to s request = ok (.Now mac, s') ∧
        (medium = .Ethernet → header.len.val = 14 ∧ header.least.val = 60) ∧
        (∀ now out, calls.wrap_resolved s' now request mac out = calls.takes.LayerInst.wrap s' now request out) ∧
        ∀ (hop : Std.Array U8 4#usize) (now : U64) (out : Slice U8), medium = .Ethernet →
          request.next_hop = .V4 hop → 14 ≤ out.length →
          ∃ frame, calls.wrap_resolved s' now request mac out = ok (s', frame) ∧
            frame.val = mac.val ++ s.address.val ++ [0x08#u8, 0x00#u8] ++ out.val.drop 14
    | .Later => calls.send_to s request = ok (.Later, s')
    | .Never why => calls.send_to s request = ok (.Never why, s')
  /-- `want_retry` is `want`; it says to ask again at the link's next wake, or when there is none to come,
  once the link makes progress. -/
  want_retry : ∀ {limit s l h} (now : U64) (request : Request), Rel limit s l h → ∃ s' wake,
    calls.takes.LayerInst.want s now request = ok s' ∧ calls.takes.LayerInst.wake s' = ok wake ∧
    calls.takes.LayerInst.want_retry s now request = ok (some
      (if s'.now.val < wake.val ∧ wake.val ≠ U64.max then .At wake else .OnLowerProgress), s')
  /-- `resolving_v6` changes nothing, and names a resolution exactly while one is open. -/
  resolving_v6 : ∀ {limit s l h} (request : Request), Rel limit s l h → ∃ token,
    calls.takes.LayerInst.resolving_v6 s request = ok (token, s) ∧
    Rel limit s l (h ++ token.toList.map fun t => .resolving t.val) ∧
    ∃ cs, After c₀ l cs ∧ (token.isSome ↔ Resolving cs request)

/-- The settings, at any clock of the caller, and what the link does while that clock is ahead of its
own. -/
structure Settings (c₀ : _root_.Link.Calls.Config) (calls : Calls m) (config : memory.Config) (medium : Medium) (mtu : U32)
    (Rel : Relation m) (Ahead : AheadRelation m) : Prop where
  here : ∀ {limit s l h}, Rel limit s l h → Ahead limit s s.now l h
  /-- Time passes and the link is not told. -/
  later : ∀ {limit s t l h} (now : U64), Ahead limit s t l h → t.val ≤ now.val → now.val < U64.max →
    ∃ events, JustTime now events ∧ Ahead limit s now (l ++ events) h
  /-- The link is told the time. What it then does is what it would have done untold: the stack tells it
  only before it sends. -/
  advance : ∀ {limit s t l h} (now : U64), Ahead limit s t l h → t.val ≤ (Machines.callNow now).val →
    ∃ s' events, calls.advance s now = ok s' ∧ s'.now = Machines.callNow now ∧ JustTime now events ∧
      Rel limit s' (l ++ events) h ∧
      (medium = .Ethernet →
        (∀ frame, calls.takes.arrive s now frame = calls.takes.arrive s' now frame) ∧
        calls.takes.LayerInst.prepare s now = calls.takes.LayerInst.prepare s' now ∧
        (calls.takes.pull s now = calls.takes.pull s' now ∨
          calls.takes.pull s now = ok (.Nothing, s) ∧ calls.takes.pull s' now = ok (.Nothing, s'))) ∧
      ∃ wake wake', calls.takes.LayerInst.wake s = ok wake ∧ calls.takes.LayerInst.wake s' = ok wake' ∧
        wake.val ≤ max wake'.val now.val
  /-- On bare IP no rule reads the clock: the link is never behind. -/
  bare : ∀ {limit s t l h}, medium = .Ip → Ahead limit s t l h → Rel limit s l h
  set_receive_limit : ∀ {limit s t l h} (limit' : Usize), Ahead limit s t l h →
    ∃ s', calls.set_receive_limit s limit' = ok s' ∧ s'.now = s.now ∧ Ahead limit' s' t l h
  address4 : ∀ {limit s t l h} (request : fictionet_interface_packets.Address4Request), Ahead limit s t l h →
    ∃ s', calls.address4 s request = ok s' ∧ s'.now = s.now ∧
      Ahead limit s' t (l ++ [.directAddress4 (readAddress4Request request)]) h
  /-- The directed broadcasts, as many as the link was built for. -/
  set_ipv4_broadcasts : ∀ {limit s t l h} (broadcasts : Slice U32), Ahead limit s t l h →
    ∃ s', calls.set_ipv4_broadcasts s broadcasts = ok s' ∧ s'.now = s.now ∧
      Ahead limit s' t (l ++ [.directSetIpv4Broadcasts
        ((broadcasts.val.take config.addresses.val).map bytes4)]) h
  /-- An IPv6 address comes or goes at `t`, after the start of the call. Where IPv6 does not run nothing reads the time. -/
  request : ∀ {limit s t l h} (request : fictionet_interface_packets.AddressRequest), Ahead limit s t l h →
    ∃ s' time own reports events, calls.request s t request = ok s' ∧ s'.now = s.now ∧ CallStarts c₀ l t events ∧
      time ≤ t.val ∧ (medium = .Ethernet → 1280 ≤ mtu.val → time = t.val) ∧
      Ahead limit s' t (l ++ events ++ [.directRequest6 time (readAddressRequest request) own reports]) h
  /-- RFC 894, IEEE 802.3 3.2.3: an address neither all zero nor a group's is taken, for what is received
  and what is sent alike. Any other changes nothing. On bare IP there is none to set. -/
  set_hardware_addr : ∀ {limit s t l h} (address : Option (Std.Array U8 6#usize)), Ahead limit s t l h →
    match medium, address with
    | .Ethernet, some mac =>
      (LinkEffect.isInvalidEthAddress .Ethernet mac = true ∧
        calls.set_hardware_addr s address = ok (false, s)) ∨
      ∃ individual, LinkEffect.isInvalidEthAddress .Ethernet mac = false ∧
        calls.set_hardware_addr s address = ok (true, { s with address := mac }) ∧
        Ahead limit { s with address := mac } t
          (l ++ [LinkConfigEv.directSetAddress
            (LinkStationAddress.ofMac (_root_.Link.Calls.linkMacOf mac) individual)]) h
    | .Ethernet, none => calls.set_hardware_addr s address = ok (false, s)
    | .Ip, none => calls.set_hardware_addr s address = ok (true, s)
    | .Ip, some _ => calls.set_hardware_addr s address = ok (false, s)
  /-- The caller teaches an IPv4 neighbour, and `Learned` says what the ARP table makes of it. On
  Ethernet the rules' table has the pair from then on, or `Learned` had a reason to leave the link as it
  was. The rules merge the pair into the one they hold, so the pairs the bounded table had given up by then
  ("Bounded ARP table" in `rfc/link/DEVIATIONS.md`) go out of it first. -/
  learn : ∀ {limit s t l h} (address : U32) (mac : Std.Array U8 6#usize), Ahead limit s t l h →
    ∃ merged s', calls.learn s address mac t .Yes .Told = ok (merged, s') ∧
      LinkLearn.Learned s t address mac s' ∧
      match medium with
      | .Ethernet => s' = s ∨ ∃ forgot : List _root_.Link.Calls.Ev, (∀ e ∈ forgot, ArpForgetShown { s with now := t } e) ∧
          Ahead limit s' t (l ++ forgot.map .normal ++ [.directLearn4 address mac t]) h
      | .Ip => Ahead limit s' t l h

/-- **The link in the running stack**. The first clause has the configurations the stack makes: the default one, with
as many neighbours as the memory has places, more of them for IPv6 neighbours than for default routers, and places for
the ordinary notices and for the failure of a lookup in every neighbour place. The second refuses memory with no IPv6
place beside those of the default routers: the routers keep theirs, and no other host could be found. The third has
every link the constructor builds. -/
def Meets (calls : Calls m) : Prop :=
  (∀ (neighbours neighbours6 : Usize) (arenas : m.Arenas) (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32),
    neighbours.val = (placesOf m.neighboursRef arenas.neighbours).length → 0 < neighbours.val →
    neighbours6.val = (placesOf m.neighbours6Ref arenas.neighbours6).length → nd.ROUTERS6.val < neighbours6.val →
    neighbours.val + neighbours6.val + memory.Config.DEFAULT.upward_notices.val ≤
      (placesOf m.noticesRef arenas.owed_up).length →
    68 ≤ mtu.val → mtu.val ≤ 65535 → LinkEffect.isInvalidEthAddress medium address = false →
    ∃ s, calls.new { memory.Config.DEFAULT with neighbours, neighbours6 } arenas medium address sources mtu = ok (some s)) ∧
  (∀ (config : memory.Config) (arenas : m.Arenas) (medium : Medium) (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32),
    (placesOf m.neighbours6Ref arenas.neighbours6).length ≤ nd.ROUTERS6.val →
    calls.new config arenas medium address sources mtu = ok none) ∧
  ∀ (config : memory.Config) (arenas : m.Arenas) (medium : Medium) (address : Std.Array U8 6#usize)
    (sources : Sources) (mtu : U32) (s₀ : m.State),
    calls.new config arenas medium address sources mtu = ok (some s₀) →
    ∃ (Rel : Relation m) (Ahead : AheadRelation m), Rel core.num.Usize.MAX s₀ [] [] ∧
      (∀ limit, Machines.Calls.MeetsRfc calls.takes noCalls
        (linkConfigRfc (configOf config arenas medium address sources mtu)) _root_.Link.Calls.linkReading
        (_root_.Link.Calls.linkMaxFrameFor mtu) (fun _ _ => True) (fun _ _ => True) (Rel limit)
        _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor mtu)
        (arrivalEvidence := some fun frame => frame.bytes.length ≤ limit.val)) ∧
      Limited calls Rel ∧ Unwraps calls medium Rel ∧
      Reads calls medium mtu (configOf config arenas medium address sources mtu) Rel ∧
      Sends calls medium (configOf config arenas medium address sources mtu) Rel ∧
      Settings (configOf config arenas medium address sources mtu) calls config medium mtu Rel Ahead

end LinkInUse
