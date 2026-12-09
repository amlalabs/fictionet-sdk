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
structure PathTooBigCall {Q₂ A₂ : Type} (ipApi : Api IpState Q₂ A₂) where
  /-- The call. -/
  q : fictionet_interface_datagrams.TooBig → Q₂
  /-- Its answer. -/
  x : fictionet_interface_datagrams.TooBig → A₂
  admits : ∀ s t, ipApi.admits s (q t)
  call : ∀ s now t, ipApi.call s now (q t) =
    (do let s' ← fictionet_layer_ip.Ip.path_too_big
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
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
def IpOwnKept (ip ip' : IpState) (T : U64) : Prop :=
  ip'.host.config.mtu = ip.host.config.mtu ∧ (ip.host.now.val ≤ T.val → ip'.host.now.val ≤ T.val)

theorem IpOwnKept.refl (ip : IpState) (T : U64) : IpOwnKept ip ip T := ⟨rfl, id⟩

theorem IpOwnKept.trans {ip ip₁ ip₂ : IpState} {T : U64} (a : IpOwnKept ip ip₁ T)
    (b : IpOwnKept ip₁ ip₂ T) : IpOwnKept ip ip₂ T :=
  ⟨b.1.trans a.1, fun h => b.2 (a.2 h)⟩

/-- **IP's calls keep what `Own` reads of IP.** -/
structure IpKeepsOwn : Prop where
  arrive : ∀ ip T p a ip', ipTakes.arrive ip T p = ok (a, ip') → IpOwnKept ip ip' T
  refused : ∀ ip T w ip', ipTakes.refused ip T w = ok ip' → IpOwnKept ip ip' T
  release : ∀ ip T k ip', ipTakes.HoldsInst.release ip T k = ok ip' → IpOwnKept ip ip' T
  path_too_big : ∀ ip T t ip', fictionet_layer_ip.Ip.path_too_big
    IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU87280ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
    ip T t = ok ip' → IpOwnKept ip ip' T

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

/-- **The link's `arrive` keeps what `Own` reads of the link.** -/
structure LinkKeepsOwn : Prop where
  arrive : ∀ s T b a s', linkTakes.arrive s T b = ok (a, s') → LinkOwnKept s s' T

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

end StackDriven
