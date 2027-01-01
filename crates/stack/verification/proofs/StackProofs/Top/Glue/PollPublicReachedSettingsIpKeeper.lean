import StackProofs.Effect.Tx.InsideRun
import IpLayer.Top.LocalCall
import StackProofs.Top.Glue.PollNativeLowerIpFrame
import StackProofs.Top.Driven.Seams

/-! # A property every IP call keeps

`IpKeeper P` lists the IP calls the stack makes outside a configuration, and
says that each keeps `P`; `DeferralKeeps` says it of the one call that is made on Ethernet alone.
With them every frame, send and poll of the stack keeps `P`, so a property of IP is followed once per IP call and never again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory}

/-- The two IP calls of a transport's send keep `P`. -/
structure IpAskKeeper (P : StackEffect.StackIp im → Prop) : Prop where
  want : ∀ {s s' : StackEffect.StackIp im} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (_ : (ipTakes im).LayerInst.want s now rq = ok s'),
    IpKept P s s'
  wrap : ∀ {s s' : StackEffect.StackIp im} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (_ : (ipTakes im).LayerInst.wrap s now rq out = ok (s', out')),
    IpKept P s s'

/-- Every IP call a send to the link makes keeps `P`. -/
structure IpAwayKeeper (P : StackEffect.StackIp im → Prop) : Prop extends IpLowerKeeper P, IpAskKeeper P

/-- And so do those for a packet that stays inside the host. -/
structure IpSendKeeper (P : StackEffect.StackIp im → Prop) : Prop extends IpAwayKeeper P where
  inside : ∀ {ip : StackEffect.StackIp im} {now : U64} {host memory}
    (_ : IpLayerTop.LocalCall (ipMem im) now ip.host host),
    IpKept P ip { ip with host := host, reasm := { ip.reasm with memory := memory } }

/-- Every IP call a pull makes keeps `P`: what Link reports, and the failure IP then tells the transports. -/
structure IpPullKeeper (P : StackEffect.StackIp im → Prop) : Prop where
  notice : ∀ {ip ip' : StackEffect.StackIp im} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a} (_ : ∀ packet, below ≠ .Packet packet)
    (_ : (ipTakes im).arrive ip now below = ok (a, ip')),
    IpKept P ip ip'
  take_failed_v6 : ∀ {ip ip' : StackEffect.StackIp im} {failure : Option U128}
    (_ : (ipTakes im).LayerInst.take_failed_v6 ip = ok (failure, ip')),
    IpKept P ip ip'

/-- Every IP call the stack makes outside a configuration keeps `P`, but for the arrival of a packet and the two
that give IP a refused datagram back. Only a frame makes those. -/
structure IpQuietKeeper (P : StackEffect.StackIp im → Prop) : Prop extends IpSendKeeper P, IpPullKeeper P where
  unblocked : ∀ {s s' : StackEffect.StackIp im}
    (_ : (ipTakes im).LayerInst.unblocked s = ok s'),
    IpKept P s s'
  set_acquiring4 : ∀ {s s' : StackEffect.StackIp im} {enabled : Bool}
    (_ : Ip.set_acquiring4 (ipMem im) s enabled = ok s'),
    IpKept P s s'
  path_too_big : ∀ {ip ip' : StackEffect.StackIp im} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (_ : Ip.path_too_big (ipMem im) ip now t = ok ip'),
    IpKept P ip ip'
  expire : ∀ {ip ip' : StackEffect.StackIp im} {now : U64}
    (_ : Ip.expire (ipMem im) ip now = ok ip'),
    IpKept P ip ip'

/-- `IpQuietKeeper`, and the two calls that give IP a refused datagram back keep `P`. -/
structure IpAnswerKeeper (P : StackEffect.StackIp im → Prop) : Prop extends IpQuietKeeper P where
  refused : ∀ {ip ip' : StackEffect.StackIp im} {now : U64} {why}
    (_ : (ipTakes im).refused ip now why = ok ip'),
    IpKept P ip ip'
  release : ∀ {ip ip' : StackEffect.StackIp im} {now : U64}
    {refusal : Option (Option Refused)}
    (_ : (ipTakes im).HoldsInst.release ip now refusal = ok ip'),
    IpKept P ip ip'

/-- Every IP call the stack makes outside a configuration keeps `P`. -/
structure IpKeeper (P : StackEffect.StackIp im → Prop) : Prop extends IpAnswerKeeper P where
  arrive : ∀ {ip ip' : StackEffect.StackIp im} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (_ : (ipTakes im).arrive ip now below = ok (a, ip')),
    IpKept P ip ip'
  notice := fun _ ran => arrive ran

/-- They keep it while IP settles what it owes the host itself. -/
theorem IpQuietKeeper.settles {P : StackEffect.StackIp im → Prop} (keep : IpQuietKeeper P) {V : Type} {above : Upper V}
    {s s' : stackOn! lm im} {upper upper' : V} (settles : StackEffect.Tx.SettlesInside above s upper s' upper') :
    IpKept P s.ip s'.ip :=
  settles.keeps_ip keep.inside keep.expire

/-- What the quiet calls keep, they keep under a condition. -/
theorem IpQuietKeeper.under {P : StackEffect.StackIp im → Prop} (keep : IpQuietKeeper P) (w : Prop) :
    IpQuietKeeper fun ip => w → P ip where
  notice up ran held at_ := keep.notice up ran (held at_)
  unblocked ran held at_ := keep.unblocked ran (held at_)
  lower_progress ran held at_ := keep.lower_progress ran (held at_)
  set_acquiring4 ran held at_ := keep.set_acquiring4 ran (held at_)
  emit ran held at_ := keep.emit ran (held at_)
  unsent ran held at_ := keep.unsent ran (held at_)
  want ran held at_ := keep.want ran (held at_)
  wrap ran held at_ := keep.wrap ran (held at_)
  inside call held at_ := keep.inside call (held at_)
  prepare ran held at_ := keep.prepare ran (held at_)
  path_too_big ran held at_ := keep.path_too_big ran (held at_)
  take_failed_v6 ran held at_ := keep.take_failed_v6 ran (held at_)
  path_mtu_clock ran held at_ := keep.path_mtu_clock ran (held at_)
  expire ran held at_ := keep.expire ran (held at_)

theorem IpQuietKeeper.and {P Q : StackEffect.StackIp im → Prop} (one : IpQuietKeeper P) (two : IpQuietKeeper Q) :
    IpQuietKeeper fun ip => P ip ∧ Q ip where
  notice up ran held := ⟨one.notice up ran held.1, two.notice up ran held.2⟩
  unblocked ran held := ⟨one.unblocked ran held.1, two.unblocked ran held.2⟩
  lower_progress ran held := ⟨one.lower_progress ran held.1, two.lower_progress ran held.2⟩
  set_acquiring4 ran held := ⟨one.set_acquiring4 ran held.1, two.set_acquiring4 ran held.2⟩
  emit ran held := ⟨one.emit ran held.1, two.emit ran held.2⟩
  unsent ran held := ⟨one.unsent ran held.1, two.unsent ran held.2⟩
  want ran held := ⟨one.want ran held.1, two.want ran held.2⟩
  wrap ran held := ⟨one.wrap ran held.1, two.wrap ran held.2⟩
  inside call held := ⟨one.inside call held.1, two.inside call held.2⟩
  prepare ran held := ⟨one.prepare ran held.1, two.prepare ran held.2⟩
  path_too_big ran held := ⟨one.path_too_big ran held.1, two.path_too_big ran held.2⟩
  take_failed_v6 ran held := ⟨one.take_failed_v6 ran held.1, two.take_failed_v6 ran held.2⟩
  path_mtu_clock ran held := ⟨one.path_mtu_clock ran held.1, two.path_mtu_clock ran held.2⟩
  expire ran held := ⟨one.expire ran held.1, two.expire ran held.2⟩

end StackGlue.Poll
