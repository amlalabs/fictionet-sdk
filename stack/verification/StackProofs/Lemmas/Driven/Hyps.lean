import StackProofs.Lemmas.Driven.Within

/-! # Facts the driven steps take of the layers

The driven steps (`Step/Driven/`) are stated over any RFC specs `r₁ … r₄`,
any relations `Rel₁ … Rel₄` and IP's and TCP's API and takes as
parameters, each layer meeting its spec (`Machines.Calls.MeetsRfc`). The
fused code calls a few things of a layer that `MeetsRfc` says nothing of;
each is a fact about the layer, named here, and a hypothesis of the steps
that use it. The release theorem discharges each from the layer's own
proof (`NetTop.net_driven_meets_rfc`, unit D-M).

* `NeverHeld m Rel`: from a related state `arrive` never answers `Held`.
  `Transports::arrive` drops a transport's `Held` (TCP's and UDP's arrive
  never answer it: UDP `UdpLayerSim.ArriveOut.not_held`).
* `TcpAt tcpTakes tmem mtu`: the takes the TCP part meets its spec with is
  the TCP host read at the device's IP MTU `mtu`
  (`Tcp::arrive_with_mtu`, bridge T1), and its `unblocked` is the host's.
* `TakeTooBigKeeps tmem Rel₃`: `Tcp::take_too_big` returns from a related
  state and keeps the relation, log and crossed unchanged (bridge T2).
* `PathTooBigCall ipApi`: IP's `path_too_big` is a call of IP's API, admitted
  in every state (bridge I2, the API's `pathTooBig` arm).
* `NeverRefused m Rel`: from a related state `arrive` never answers
  `Refused` (the link refuses no frame: `layers/link/src` has no
  `Arrival::Refused`).
* `IpKeepsOwn`, `LinkKeepsOwn`: the calls a delivery makes of IP and the link
  at `T` keep what `Own` reads of them (`IpOwnKept`, `LinkOwnKept`): IP's MTU,
  IP's clock at most `T`; the link's medium and MTUs, its clock at `T` on
  Ethernet (`stack/src/own_tests.rs` checks `Own` after every call). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

/-- From a related state, `arrive` never answers `Held`. -/
def NeverHeld {S Bl Ab Rf Ur Rq Rd N K E Hv : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (Rel : S → List E → List Hv → Prop) :
    Prop :=
  ∀ (s : S) (l : List E) (h : List Hv) (now : U64) (b : Bl) (a : fictionet_core.layer.Arrival Ab Rf)
    (s' : S), Rel s l h →
    m.arrive s now b = ok (a, s') → a ≠ .Held

variable {M Bf Rn Rw Ow : Type}

/-- TCP's takes, as the stack's driven relation reads it. -/
abbrev TcpTakes (M Bf Rn Rw Ow : Type) :=
  fictionet_core.layer.Takes (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) IpUp TcpUp Unreachable
    fictionet_interface_streams.tcp.TcpError fictionet_core.layer.NoUnit IpReq Refusal Unit

/-- **Bridge T1, the reads.** The takes `tcpTakes` is the TCP host read at
the device's IP MTU `mtu`: its `arrive` is `Tcp::arrive_with_mtu` at `mtu`,
and its `unblocked` is the host's. -/
structure TcpAt (tcpTakes : TcpTakes M Bf Rn Rw Ow)
    (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow) (mtu : U32) : Prop where
  arrive : ∀ t now y, tcpTakes.arrive t now y = fictionet_layer_tcp.Tcp.arrive_with_mtu tmem t now y mtu
  unblocked : ∀ t, tcpTakes.LayerInst.unblocked t =
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked tmem t

/-- **Bridge T2, `take_too_big`.** From a related state TCP's
`take_too_big` returns and keeps the relation, its log and what crossed
unchanged. -/
def TakeTooBigKeeps {E₃ Hv : Type} (tmem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow)
    (Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List Hv → Prop) : Prop :=
  ∀ (t : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (l : List E₃) (h : List Hv), Rel₃ t l h →
    ∃ o t', fictionet_layer_tcp.Tcp.take_too_big tmem t = ok (o, t') ∧ Rel₃ t' l h

/-- **Bridge I2, the API arm.** IP's `path_too_big` at `now` on `t` is the
call `q t` of IP's API, admitted in every state, answering `x t`. -/
structure PathTooBigCall {Q₂ A₂ : Type} (ipApi : Api (IpState R MB) Q₂ A₂) where
  /-- The call. -/
  q : fictionet_interface_datagrams.TooBig → Q₂
  /-- Its answer. -/
  x : fictionet_interface_datagrams.TooBig → A₂
  admits : ∀ s t, ipApi.admits s (q t)
  call : ∀ s now t, ipApi.call s now (q t) =
    (do let s' ← fictionet_layer_ip.Ip.path_too_big
          (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
          s now t
        ok (x t, s'))

/-- From a related state, `arrive` never answers `Refused`. -/
def NeverRefused {S Bl Ab Rf Ur Rq Rd N K E Hv : Type}
    (m : fictionet_core.layer.Takes S Bl Ab Rf Ur Rq Rd N K) (Rel : S → List E → List Hv → Prop) :
    Prop :=
  ∀ (s : S) (l : List E) (h : List Hv) (now : U64) (b : Bl) (f : Rf) (s' : S), Rel s l h →
    m.arrive s now b ≠ ok (.Refused f, s')

/-- What `Own` reads of IP, kept by a call at `T`: the MTU, and the clock no
later than `T` if it was. -/
def IpOwnKept (ip ip' : (IpState R MB)) (T : U64) : Prop :=
  ip'.host.config.mtu = ip.host.config.mtu ∧ (ip.host.now.val ≤ T.val → ip'.host.now.val ≤ T.val)

theorem IpOwnKept.refl (ip : (IpState R MB)) (T : U64) : IpOwnKept ip ip T := ⟨rfl, id⟩

theorem IpOwnKept.trans {ip ip₁ ip₂ : (IpState R MB)} {T : U64} (a : IpOwnKept ip ip₁ T)
    (b : IpOwnKept ip₁ ip₂ T) : IpOwnKept ip ip₂ T :=
  ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩

/-- **IP's calls keep what `Own` reads of IP.** -/
structure IpKeepsOwn (R MB : Usize) : Prop where
  arrive : ∀ ip T p a ip', (ipTakes R MB).arrive ip T p = ok (a, ip') → IpOwnKept ip ip' T
  refused : ∀ ip T w ip', (ipTakes R MB).refused ip T w = ok ip' → IpOwnKept ip ip' T
  release : ∀ ip T k ip', (ipTakes R MB).HoldsInst.release ip T k = ok ip' → IpOwnKept ip ip' T
  path_too_big : ∀ ip T t ip', fictionet_layer_ip.Ip.path_too_big
    (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage2ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
    ip T t = ok ip' → IpOwnKept ip ip' T
  want : ∀ ip T rq ip', (ipTakes R MB).LayerInst.want ip T rq = ok ip' → IpOwnKept ip ip' T
  wrap : ∀ ip T rq out ip' out', (ipTakes R MB).LayerInst.wrap ip T rq out = ok (ip', out') →
    IpOwnKept ip ip' T

/-- What `Own` reads of the link, kept by a call at `T`: the medium, the
device MTU, on a bare IP link the link MTU, and on Ethernet the clock at `T`
if it was. -/
def LinkOwnKept (s s' : LinkState) (T : U64) : Prop :=
  s'.medium = s.medium ∧ s'.device_mtu = s.device_mtu ∧
    (s.medium = .Ip → s'.nd.link_mtu = s.nd.link_mtu) ∧
    (s.medium = .Ethernet → s.now.val = callTime T → s'.now.val = callTime T)

theorem LinkOwnKept.refl (s : LinkState) (T : U64) : LinkOwnKept s s T :=
  ⟨rfl, rfl, fun _ => rfl, fun _ h => h⟩

theorem LinkOwnKept.trans {s s₁ s₂ : LinkState} {T : U64} (a : LinkOwnKept s s₁ T)
    (b : LinkOwnKept s₁ s₂ T) : LinkOwnKept s s₂ T :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1,
    fun h => (b.2.2.1 (a.1.trans h)).trans (a.2.2.1 h),
    fun h e => b.2.2.2 (a.1.trans h) (a.2.2.2 h e)⟩

/-- **The link's calls keep what `Own` reads of the link**: `arrive`,
`want`, and `wrap` (which, to an IPv4 hop, leaves the link's timers: the
fused Ethernet emit syncs the stack's deadline after an IPv6 wrap only). -/
structure LinkKeepsOwn : Prop where
  arrive : ∀ s T b a s', linkTakes.arrive s T b = ok (a, s') → LinkOwnKept s s' T
  want : ∀ s T rq s', linkTakes.LayerInst.want s T rq = ok s' → LinkOwnKept s s' T
  wrap : ∀ s T rq out s' out', linkTakes.LayerInst.wrap s T rq out = ok (s', out') →
    LinkOwnKept s s' T ∧
      ((∃ a, rq.next_hop = .V4 a) → s'.due = s.due ∧ s'.arp_due = s.arp_due)

/-- The link's `refused` changes nothing (`Link::refused` is empty). -/
theorem link_refused_same {s s' : LinkState} {T : U64} {w : fictionet_interface_packets.Taken}
    (h : linkTakes.refused s T w = ok s') : s' = s := by
  have e : linkTakes.refused s T w = ok s := rfl
  rw [e] at h
  exact (Result.ok_injective h).symm

/-- The link's `release` changes nothing (`Holds::release` of the link is empty). -/
theorem link_release_same {s s' : LinkState} {T : U64} {k : Option Unit}
    (h : linkTakes.HoldsInst.release s T k = ok s') : s' = s := by
  have e : linkTakes.HoldsInst.release s T k = ok s := rfl
  rw [e] at h
  exact (Result.ok_injective h).symm

theorem link_refused_kept {s s' : LinkState} {T : U64} {w : fictionet_interface_packets.Taken}
    (h : linkTakes.refused s T w = ok s') : LinkOwnKept s s' T := by
  rw [link_refused_same h]
  exact LinkOwnKept.refl s T

theorem link_release_kept {s s' : LinkState} {T : U64} {k : Option Unit}
    (h : linkTakes.HoldsInst.release s T k = ok s') : LinkOwnKept s s' T := by
  rw [link_release_same h]
  exact LinkOwnKept.refl s T

/-- **Bridge L4** (`LinkDriven.arrive_unicast_ipv4`, lane
`rebuild/opus-stagea-c-t-l`, not yet posted when this was written): a unicast
IPv4 frame of 60 to 1996 octets to the link's address, within the receive
limit, at a time that does not move the link's clock: the link's `arrive`
hands the octets after the Ethernet header up as a unicast IPv4 packet and
leaves the link as it was. -/
def BridgeL4 : Prop :=
  ∀ (s : LinkState) (now : U64) (below : Frame), s.medium = .Ethernet →
    (callNow now).val ≤ s.now.val → 60 ≤ below.bytes.length → below.bytes.length ≤ 1996 →
    ¬ Slice.len below.bytes > s.receive_limit →
    (∀ i < 6, below.bytes.val[i]! = s.address.val[i]!) → (below.bytes.val[0]!).val % 2 = 0 →
    below.bytes.val[12]! = 8#u8 → below.bytes.val[13]! = 0#u8 →
    ∃ sub : Slice U8, sub.val = below.bytes.val.drop 14 ∧
      linkTakes.arrive s now below = ok (.Up (.Packet (.Ipv4 sub .Unicast)), s)

/-- **Bridge U1.** A pull of UDP from a related state with a SEND error owed
clears it (`UdpLayerDriven.udp_pull_send_error_clears`), so
`drain_udp_pulls` ends after one pull. -/
def PullClears {UX UM UP UR UAD E₄ Hv : Type}
    (umem : fictionet_layer_udp.memory.Memory UX UM UP UR UAD)
    (Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List Hv → Prop) : Prop :=
  ∀ (u : fictionet_layer_udp.Udp UX UM UP UR UAD) (l : List E₄) (h : List Hv) (now : U64) p u',
    Rel₄ u l h → u.send_error ≠ none → (udpTakes umem).pull u now = ok (p, u') → u'.send_error = none

/-- Two addresses of one family. -/
def SameFamily : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Prop
  | .V4 _, .V4 _ => True
  | .V6 _, .V6 _ => True
  | _, _ => False

/-- **IP's header facts** (`Host::header_for`, `header_to`): a header IP
answers `Now` from a related state goes to a next hop of the destination's
family, asks the link for at most IP's MTU, and asks no least length beyond
its own (`PadsNothing`). -/
def IpHeaderFacts {E₂ Hv : Type} (Rel₂ : (IpState R MB) → List E₂ → List Hv → Prop) : Prop :=
  ∀ (ip : (IpState R MB)) (l : List E₂) (h : List Hv) (rq : IpReq) hd, Rel₂ ip l h →
    (ipTakes R MB).LayerInst.header ip rq = ok (.Now hd) →
    SameFamily hd.requested.next_hop rq.destination ∧
      hd.requested.bytes.val ≤ ip.host.config.mtu.val ∧ hd.least.val ≤ hd.len.val

/-- **Bridge L2** (`LinkDriven.send_to_header`, `send_to_wrap`, lane
`rebuild/opus-stagea-c-t-l` 4cc647db00): `send_to` is `header` with the
destination in place of the header (so it returns as `header` does); under
`Now mac` the link's `wrap` is
`wrap_resolved` on the link after `send_to`; and on Ethernet a `Now` header is
the Ethernet header (`HEADER` octets, at least `MIN_FRAME`). -/
structure BridgeL2 : Prop where
  returns : ∀ s rq, ∃ r, fictionet_layer_link.Link.send_to
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s rq = ok r
  now : ∀ s rq mac s', fictionet_layer_link.Link.send_to
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s rq = ok (.Now mac, s') →
    ∃ hd, linkTakes.LayerInst.header s rq = ok (.Now hd) ∧
      (s.medium = .Ethernet → hd.len = fictionet_layer_link.HEADER ∧
        hd.least = fictionet_layer_link.MIN_FRAME) ∧
      ∀ now out, linkTakes.LayerInst.wrap s now rq out =
        fictionet_layer_link.Link.wrap_resolved
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          s' now rq mac out
  later : ∀ s rq s', fictionet_layer_link.Link.send_to
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s rq = ok (.Later, s') → linkTakes.LayerInst.header s rq = ok .Later ∧ s' = s
  never : ∀ s rq why s', fictionet_layer_link.Link.send_to
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s rq = ok (.Never why, s') → linkTakes.LayerInst.header s rq = ok (.Never why) ∧ s' = s

/-- **`send_to`'s hint keeps the link.** The IPv4 neighbour place `send_to`
remembers (`destination_for_send`) keeps the link's relation, log and
crossed unchanged, its timers, and what `Own` reads of it. -/
def SendToKeeps {E₁ Hv : Type} (Rel₁ : LinkState → List E₁ → List Hv → Prop) : Prop :=
  ∀ (s : LinkState) (l : List E₁) (h : List Hv) rq mac s', Rel₁ s l h →
    fictionet_layer_link.Link.send_to
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s rq = ok (.Now mac, s') →
    Rel₁ s' l h ∧ s'.due = s.due ∧ s'.arp_due = s.arp_due ∧ ∀ T, LinkOwnKept s s' T

/-- A `prepare` with nothing to send was on time at the clock (its clause
gives the next millisecond). -/
theorem onTime_of_next {E B U W D : Type} {r : Rfc E B U W D} {l es : List E} {t : Nat}
    (h : OnTime r l es (t + 1) t) : OnTime r l es t t :=
  fun hr => Rfc.Recoverable.mono (h hr) (Nat.le_succ t)

end StackDriven
