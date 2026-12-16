import StackProofs.Effect.Tx.LinkIpChain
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

/-- If `P` held before, it holds after. -/
def IpKept (P : StackEffect.StackIp R MB → Prop) (before after : StackEffect.StackIp R MB) : Prop :=
  P before → P after

theorem IpKept.refl {P : StackEffect.StackIp R MB → Prop} (ip : StackEffect.StackIp R MB) : IpKept P ip ip := id

theorem IpKept.trans {P : StackEffect.StackIp R MB → Prop} {a b c : StackEffect.StackIp R MB}
    (first : IpKept P a b) (next : IpKept P b c) : IpKept P a c := next ∘ first

/-- Every IP call the stack makes outside a configuration keeps `P`. -/
structure IpKeeper (P : StackEffect.StackIp R MB → Prop) : Prop where
  arrive : ∀ {ip ip' : StackEffect.StackIp R MB} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (_ : (ipTakes R MB).arrive ip now below = ok (a, ip')),
    IpKept P ip ip'
  unblocked : ∀ {s s' : StackEffect.StackIp R MB}
    (_ : (ipTakes R MB).LayerInst.unblocked s = ok s'),
    IpKept P s s'
  lower_progress : ∀ {s s' : StackEffect.StackIp R MB}
    (_ : (ipTakes R MB).LayerInst.lower_progress s = ok s'),
    IpKept P s s'
  deferred_for : ∀ {s s' : StackEffect.StackIp R MB} {now : U64} {retry : layer.Retry}
    (_ : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
      (ipMem R MB) s now retry = ok s'),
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
  prepare : ∀ {s s' : StackEffect.StackIp R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (_ : (ipTakes R MB).LayerInst.prepare s now = ok (o, s')),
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
  path_mtu_clock : ∀ {ip : StackEffect.StackIp R MB} {host} {now : U64}
    (_ : Host.path_mtu_clock (ipMem R MB) ip.host now = ok host),
    IpKept P ip { ip with host }

end StackGlue.Poll
