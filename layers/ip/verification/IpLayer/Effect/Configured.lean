import FictionetLayerIp
import IpLayer.Effect.Ip.Unblocked
import Library

/-! # `Ip::configured`, the one place proofs read it

`configured` finishes a layer once its addresses and groups are in: it forgets
the cached next hops and the IPv4 redirect (`clearedHost`), keeps the path MTUs,
and sets the payload limits from the configured MTU (`payload_limits`) for IPv4
and from the host's IPv6 MTU (`Host.mtu6`) for IPv6. A message the layer below
put off waits no more.

`configured_effect` states a run as `ConfiguredRun`. It is the only proof
that unfolds `Ip.configured`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- Intermediate host state prepared before querying `Host.mtu6` in `Ip.configured`. -/
def clearedHost
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { h with
    last4 := (0#u32, none)
    last6 := (0#u128, 0#u128, none)
    last4_until := core.num.U64.MAX
    last6_until := core.num.U64.MAX
    redirect4_set := false
    redirect4_gw := 0#u32 }

/-- Witness data produced by `Ip::configured`. -/
structure ConfiguredWitness where
  p4 : U32
  p4Unused : U32
  mtu6 : Usize
  p6Unused : U32
  p6 : U32

/-- Pure effect relation of `Ip::configured`. -/
structure ConfiguredRun
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (w : ConfiguredWitness) : Prop where
  payload4Call : payload_limits ip.host.config.mtu = ok (w.p4, w.p4Unused)
  mtu6Call : Host.mtu6 mem (clearedHost ip.host) = ok w.mtu6
  payload6Call : payload_limits w.mtu6 = ok (w.p6Unused, w.p6)
  outEq : out = { ip with
    host := { clearedHost ip.host with payload_max := (w.p4, w.p6) }
    deferred_at := core.num.U64.MAX
    retry := none }

theorem configured_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Ip.configured mem self = ok out) :
    ∃ w, ConfiguredRun mem self out w := by
  unfold Ip.configured at h
  rw [ip_unblocked_effect, Std.bind_ok] at h
  obtain ⟨⟨p4, p4Unused⟩, hp4, h⟩ := Library.bind_ok_inv h
  obtain ⟨mtu6, hmtu6, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨p6Unused, p6⟩, hp6, h⟩ := Library.bind_ok_inv h
  obtain rfl := Result.ok_injective h
  exact ⟨{
    p4 := p4
    p4Unused := p4Unused
    mtu6 := mtu6
    p6Unused := p6Unused
    p6 := p6
  }, {
    payload4Call := hp4
    mtu6Call := hmtu6
    payload6Call := hp6
    outEq := rfl
  }⟩

theorem configured_of_run
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {w : ConfiguredWitness}
    (r : ConfiguredRun mem self out w) :
    Ip.configured mem self = ok out := by
  unfold Ip.configured
  simp only [ip_unblocked_effect, r.payload4Call, Std.bind_ok, Std.uncurry_apply_pair]
  have hmtu : Host.mtu6 mem (clearedHost self.host) = ok w.mtu6 := r.mtu6Call
  unfold clearedHost at hmtu
  rw [hmtu, Std.bind_ok, r.payload6Call, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, ok.injEq]
  rw [r.outEq]
  rfl

/-- Characterization of `Ip::configured` in terms of `ConfiguredRun`. -/
theorem configured_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Ip.configured mem self = ok out ↔ ∃ w, ConfiguredRun mem self out w :=
  ⟨configured_to_run mem self out,
   fun ⟨_, r⟩ => configured_of_run mem self out r⟩

end IpEffect
