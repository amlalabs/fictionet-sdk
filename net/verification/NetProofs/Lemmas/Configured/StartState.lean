import NetProofs.Lemmas.Configured.InitialFields
import NetProofs.Lemmas.Configured.LinkInitialFields
import StackProofs.Lemmas.StackMemory
import StackProofs.Lemmas.IpLimits

/-! # Configured startup state -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- What `Stack::new` and `set_loopback` leave, by name: IP made by
`Ip::new` (`ip0`) and finished by `Ip::configured`. -/
structure StartIp {R MB : Usize} (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : Usize) (loopback : Bool) (sources : fictionet_layer_link.Sources)
    (st₀ : Stack R MB) (ip0 : StackEffect.StackIp R MB)
    (limits : fictionet_layer_ip.memory.Limits) : Prop where
  computedLimits : StackDifftest.configuredIpLimits R MB = ok limits
  limitsValid : fictionet_layer_ip.memory.limits_valid limits mtu = ok true
  reassembles : fictionet_layer_ip.memory.reassembles limits mtu = ok true
  messageFits : ¬ limits.message_bytes < mtu
  new : fictionet_layer_ip.Ip.new (StackEffect.stackMem R MB) (NetTopCore.stackIpConfig mtu loopback)
    limits (StackEffect.stackIpArenas R MB) = ok (some ip0)
  configured : fictionet_layer_ip.Ip.configured (StackEffect.stackMem R MB) ip0 = ok st₀.ip
  v4_len : ip0.host.v4_len = 0#usize
  v6_len : ip0.host.v6_len = 0#usize
  config : ip0.host.config = NetTopCore.stackIpConfig mtu loopback
  icmp_len : ip0.host.icmp.len = 0#usize
  routes4_len : ip0.host.routes4_len = 0#usize
  routes6_len : ip0.host.routes6_len = 0#usize
  last_now : st₀.last_now = 0#u64
  link : ∃ arenas,
    fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
      ok arenas ∧
    fictionet_layer_link.Link.new NetTopCore.LinkMem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources (UScalar.cast .U32 mtu) = ok (some st₀.link)

end NetConfigured
