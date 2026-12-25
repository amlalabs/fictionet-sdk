import StackProofs.Top.Glue.PollNativeLowerIpFrame
import StackProofs.Top.Driven.Rel
import LinkLayer.Effect.Pull

/-! # A property every IP call keeps

`IpKeeper P` lists the IP calls the stack makes outside a configuration, and
says that each keeps `P`; `DeferralKeeps` says it of the one call that is made on Ethernet alone.
With them every frame, send and poll of the stack keeps `P`, so a property of IP is followed once per IP call and never again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Every IP call the stack makes outside a configuration keeps `P`, but for the arrival of a packet and the two
that give IP a refused datagram back. Only a frame makes those. -/
structure IpQuietKeeper (P : StackEffect.StackIp R MB → Prop) : Prop where
  notice : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a} (_ : LinkEffect.UpNotice below)
    (_ : (ipTakes R MB).arrive ip now below = ok (a, ip')),
    IpKept P ip ip'
  unblocked : ∀ {s s' : StackEffect.StackIp R MB}
    (_ : (ipTakes R MB).LayerInst.unblocked s = ok s'),
    IpKept P s s'
  lower_progress : ∀ {s s' : StackEffect.StackIp R MB}
    (_ : (ipTakes R MB).LayerInst.lower_progress s = ok s'),
    IpKept P s s'
  set_acquiring4 : ∀ {s s' : StackEffect.StackIp R MB} {enabled : Bool}
    (_ : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s'),
    IpKept P s s'
  emit : ∀ {s s' : StackEffect.StackIp R MB} {now : U64} {out out' : Slice U8}
    (_ : (ipTakes R MB).LayerInst.emit s now out = ok (s', out')),
    IpKept P s s'
  unsent : ∀ {s s' : StackEffect.StackIp R MB} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    (_ : (ipTakes R MB).LayerInst.unsent s now why = ok s'),
    IpKept P s s'
  want : ∀ {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (_ : (ipTakes R MB).LayerInst.want s now rq = ok s'),
    IpKept P s s'
  wrap : ∀ {s s' : StackEffect.StackIp R MB} {now : U64}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (_ : (ipTakes R MB).LayerInst.wrap s now rq out = ok (s', out')),
    IpKept P s s'
  expire : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    (_ : Ip.expire (ipMem R MB) ip now = ok ip'),
    IpKept P ip ip'

/-- Every IP call the stack makes outside a configuration keeps `P`. -/
structure IpKeeper (P : StackEffect.StackIp R MB → Prop) : Prop extends IpSendKeeper P where
  arrive : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (_ : (ipTakes R MB).arrive ip now below = ok (a, ip')),
    IpKept P ip ip'
  unblocked : ∀ {s s' : StackEffect.StackIp R MB}
    (_ : (ipTakes R MB).LayerInst.unblocked s = ok s'),
    IpKept P s s'
  set_acquiring4 : ∀ {s s' : StackEffect.StackIp R MB} {enabled : Bool}
    (_ : Ip.set_acquiring4 (ipMem R MB) s enabled = ok s'),
    IpKept P s s'
  path_too_big : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {t : fictionet_interface_datagrams.TooBig}
    (_ : Ip.path_too_big (ipMem R MB) ip now t = ok ip'),
    IpKept P ip ip'
  take_failed_v6 : ∀ {ip ip' : StackEffect.StackIp R MB} {failure : Option U64}
    (_ : (ipTakes R MB).LayerInst.take_failed_v6 ip = ok (failure, ip')),
    IpKept P ip ip'
  path_mtu_clock : ∀ {ip : StackEffect.StackIp R MB} {host} {now : U64}
    (_ : Host.path_mtu_clock (ipMem R MB) ip.host now = ok host),
    IpKept P ip { ip with host }

/-- `IpQuietKeeper`, and the two calls that give IP a refused datagram back keep `P`. -/
structure IpAnswerKeeper (P : StackEffect.StackIp R MB → Prop) : Prop extends IpQuietKeeper P where
  refused : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (_ : (ipTakes R MB).refused ip now why = ok ip'),
    IpKept P ip ip'
  release : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refusal : Option (Option Refused)}
    (_ : (ipTakes R MB).HoldsInst.release ip now refusal = ok ip'),
    IpKept P ip ip'

/-- Every IP call the stack makes outside a configuration keeps `P`. -/
structure IpKeeper (P : StackEffect.StackIp R MB → Prop) : Prop extends IpAnswerKeeper P where
  arrive : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (_ : (ipTakes R MB).arrive ip now below = ok (a, ip')),
    IpKept P ip ip'
  notice := fun _ ran => arrive ran

/-- What the quiet calls keep, they keep under a condition. -/
theorem IpQuietKeeper.under {P : StackEffect.StackIp R MB → Prop} (keep : IpQuietKeeper P) (w : Prop) :
    IpQuietKeeper fun ip => w → P ip where
  notice up ran held at_ := keep.notice up ran (held at_)
  unblocked ran held at_ := keep.unblocked ran (held at_)
  lower_progress ran held at_ := keep.lower_progress ran (held at_)
  set_acquiring4 ran held at_ := keep.set_acquiring4 ran (held at_)
  emit ran held at_ := keep.emit ran (held at_)
  unsent ran held at_ := keep.unsent ran (held at_)
  want ran held at_ := keep.want ran (held at_)
  wrap ran held at_ := keep.wrap ran (held at_)
  prepare ran held at_ := keep.prepare ran (held at_)
  path_too_big ran held at_ := keep.path_too_big ran (held at_)
  take_failed_v6 ran held at_ := keep.take_failed_v6 ran (held at_)
  path_mtu_clock ran held at_ := keep.path_mtu_clock ran (held at_)

theorem IpQuietKeeper.and {P Q : StackEffect.StackIp R MB → Prop} (one : IpQuietKeeper P) (two : IpQuietKeeper Q) :
    IpQuietKeeper fun ip => P ip ∧ Q ip where
  notice up ran held := ⟨one.notice up ran held.1, two.notice up ran held.2⟩
  unblocked ran held := ⟨one.unblocked ran held.1, two.unblocked ran held.2⟩
  lower_progress ran held := ⟨one.lower_progress ran held.1, two.lower_progress ran held.2⟩
  set_acquiring4 ran held := ⟨one.set_acquiring4 ran held.1, two.set_acquiring4 ran held.2⟩
  emit ran held := ⟨one.emit ran held.1, two.emit ran held.2⟩
  unsent ran held := ⟨one.unsent ran held.1, two.unsent ran held.2⟩
  want ran held := ⟨one.want ran held.1, two.want ran held.2⟩
  wrap ran held := ⟨one.wrap ran held.1, two.wrap ran held.2⟩
  prepare ran held := ⟨one.prepare ran held.1, two.prepare ran held.2⟩
  path_too_big ran held := ⟨one.path_too_big ran held.1, two.path_too_big ran held.2⟩
  take_failed_v6 ran held := ⟨one.take_failed_v6 ran held.1, two.take_failed_v6 ran held.2⟩
  path_mtu_clock ran held := ⟨one.path_mtu_clock ran held.1, two.path_mtu_clock ran held.2⟩

theorem lower_step_keeps_ip_property {P : StackEffect.StackIp R MB → Prop} {D : Type}
    (keep : IpQuietKeeper P) {driver : device.Device D} {now : time.Instant}
    {s next : Stack R MB} {dev nextDev : D} {ans : iface.Went} (deferral : DeferralKeeps s.link.medium P)
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (ans, next, nextDev)) :
    IpKept P s.ip next.ip :=
  native_lower_step_keeps_ip_property
    ⟨keep.lower_progress, keep.emit, keep.unsent, keep.prepare, keep.path_mtu_clock⟩ deferral step

end StackGlue.Poll
