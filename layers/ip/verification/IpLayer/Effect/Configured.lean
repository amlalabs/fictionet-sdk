import FictionetLayerIp

/-! # `Ip::configured`, the one place proofs read it

Effect relation characterizing every callee call and field update performed by
`Ip.configured`. Calls to `payload_limits` and `Host.mtu6` appear directly as
callee premises without unfolding them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

private theorem bind_ok_elim {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | vis _ _ => simp at h
  | div => simp at h

/-- Intermediate host state prepared before querying `Host.mtu6` in `Ip.configured`. -/
def clearedHost
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Host M A4 A6 R4 R6 Sl Re Ms Mb :=
  { h with
    last4 := (0#u32, none)
    last6 := (0#u128, 0#u128, none)
    last4_until := core.num.U64.MAX
    last6_until := core.num.U64.MAX
    redirect4_set := false
    redirect4_gw := 0#u32
    pmtu4 := Std.Array.repeat 61#usize NO_PMTU4 }

/-- Witness data produced by `Ip::configured`. -/
structure ConfiguredWitness where
  p4 : U32
  p4Unused : U32
  mtu6 : Usize
  p6Unused : U32
  p6 : U32

/-- Pure effect relation of `Ip::configured`. -/
structure ConfiguredRun
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (w : ConfiguredWitness) : Prop where
  payload4Call : payload_limits ip.host.config.mtu = ok (w.p4, w.p4Unused)
  mtu6Call : Host.mtu6 mem (clearedHost ip.host) = ok w.mtu6
  payload6Call : payload_limits w.mtu6 = ok (w.p6Unused, w.p6)
  outEq : out = { ip with host := { clearedHost ip.host with payload_max := (w.p4, w.p6) } }

theorem configured_to_run
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Ip.configured mem self = ok out) :
    ∃ w, ConfiguredRun mem self out w := by
  unfold Ip.configured at h
  obtain ⟨⟨p4, p4Unused⟩, hp4, h⟩ := bind_ok_elim h
  obtain ⟨mtu6, hmtu6, h⟩ := bind_ok_elim h
  obtain ⟨⟨p6Unused, p6⟩, hp6, h⟩ := bind_ok_elim h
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
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb) {w : ConfiguredWitness}
    (r : ConfiguredRun mem self out w) :
    Ip.configured mem self = ok out := by
  unfold Ip.configured
  simp only [r.payload4Call, Std.bind_ok, Std.uncurry_apply_pair]
  have hmtu : Host.mtu6 mem (clearedHost self.host) = ok w.mtu6 := r.mtu6Call
  unfold clearedHost at hmtu
  rw [hmtu, Std.bind_ok, r.payload6Call, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, ok.injEq]
  rw [r.outEq]
  rfl

/-- Characterization of `Ip::configured` in terms of `ConfiguredRun`. -/
theorem configured_effect
    {M A4 A6 R4 R6 Sl Re Ms Mb : Type _}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb) :
    Ip.configured mem self = ok out ↔ ∃ w, ConfiguredRun mem self out w :=
  ⟨configured_to_run mem self out,
   fun ⟨_, r⟩ => configured_of_run mem self out r⟩

end IpEffect
