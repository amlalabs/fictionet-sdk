import StackProofs.Top.Glue.PollNativeLowerIpFrame
import StackProofs.Top.Driven.Rel

/-! # A property every IP call keeps

`IpKeeper P` lists the IP calls the stack makes outside a configuration, and
says that each keeps `P`. With it every frame, send and poll of the stack
keeps `P`, so a property of IP is followed once per IP call and never again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Every IP call of the egress loop keeps `P`. -/
structure IpSendKeeper (P : StackEffect.StackIp R MB → Prop) : Prop extends IpLowerKeeper P where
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
  refused : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64} {why}
    (_ : (ipTakes R MB).refused ip now why = ok ip'),
    IpKept P ip ip'
  release : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {refusal : Option (Option Refused)}
    (_ : (ipTakes R MB).HoldsInst.release ip now refusal = ok ip'),
    IpKept P ip ip'
  take_failed_v6 : ∀ {ip ip' : StackEffect.StackIp R MB} {failure : Option U64}
    (_ : (ipTakes R MB).LayerInst.take_failed_v6 ip = ok (failure, ip')),
    IpKept P ip ip'

end StackGlue.Poll
