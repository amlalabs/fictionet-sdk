import NetProofs.Lemmas.Configured.SettlesQuiet
import NetProofs.Lemmas.Configured.Start
import NetProofs.Lemmas.Configured.Run
import NetProofs.Lemmas.Configured.LinkLoop4
import NetProofs.Lemmas.Configured.LinkLoop6
import NetProofs.Lemmas.Configured.LinkStart
import StackProofs.Effect.AddressCount
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.ConfigureLoop3Keeps

/-! # The link `configure` leaves after its address calls is `Quiet`

`Stack::new` makes the link with `Link::new` (`quiet_new`). An accepted
`Stack::configure` on it (`ConfigureRun`) withdraws no IPv4 address (there
is none), installs the IPv4 addresses with `address4`, sets the directed
broadcasts, installs each IPv6 address with a unicast `request` at the
stack's clock, 0, and withdraws with `request` the own addresses missing
from the list. Each call keeps `Quiet`, so the link `l5` it leaves before
`configure6` is `Quiet` (`quiet_of_run`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem link_eq_of_fields {a b : LinkLayerState.ArrayLink}
    (h : LinkEffect.linkFields a = LinkEffect.linkFields b) : a = b := by
  cases a
  cases b
  simp only [LinkEffect.linkFields, Prod.mk.injEq] at h
  simp only [h]

private theorem link_eq_of_loop3Fields {a b : LinkLayerState.ArrayLink}
    (h : StackEffect.loop3Fields a = StackEffect.loop3Fields b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, ⟨an0, an1, an2, an3, an4, an5, an6, an7, an8, an9, an10, an11, an12, an13, an14, an15, an16, an17, an18, an19, an20, an21⟩, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, ⟨bn0, bn1, bn2, bn3, bn4, bn5, bn6, bn7, bn8, bn9, bn10, bn11, bn12, bn13, bn14, bn15, bn16, bn17, bn18, bn19, bn20, bn21⟩, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23⟩ := b
  simp only [StackEffect.loop3Fields, Prod.mk.injEq] at h
  simp only [h]

/-- The link an accepted `Stack::configure` on a new stack leaves after its
address calls is `Quiet` on the medium and the device MTU `Link::new` was
given. -/
theorem quiet_of_run {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits} {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ st : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize} {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize}
    {routing : Routing} {ip0 : StackEffect.StackIp R MB}
    {len4 len6 : Usize} {l1 : NetTopCore.ArrayLink} {host : StackHost R MB} {l2 : NetTopCore.ArrayLink}
    {bcasts : Std.Array U32 4#usize} {count : Usize} {s2 : Slice U32} {l3 l4 l5 : NetTopCore.ArrayLink}
    {host1 : StackHost R MB} {i45 : StackEffect.StackIp R MB} {self1 self2 : Stack R MB}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀))
    (start : StartIp medium address mtu loopback sources st₀ ip0 limits)
    (run : ConfigureRun st₀ addrs4 n4 addrs6 n6 routing st len4 len6 l1 host l2 bcasts count s2
      l3 l4 l5 host1 i45 self1 self2) :
    Quiet medium (UScalar.cast .U32 mtu) l5 := by
  obtain ⟨arenas, -, made⟩ := start.link
  have q0 := quiet_new made
  obtain ⟨lastNow, -, -, noAddr, -⟩ := start_link mtuLo created
  -- No IPv4 address to withdraw: the link is `Link::new`'s.
  have loop0 := run.loop0
  have none0 : ¬ (st₀.link.addresses_len > 0#usize) := by
    rw [noAddr]
    simp
  rw [StackEffect.configure_loop0_eq, ite_eq_right none0] at loop0
  obtain rfl : st₀.link = l1 := link_eq_of_fields (Library.ok_inj loop0)
  -- The IPv4 loop, the directed broadcasts, the IPv6 installs and withdrawals.
  have len4v : len4.val = min n4.val 8 := StackEffect.address_count_val run.count4
  obtain ⟨-, -, -, -, q2, -, -⟩ := loop4_link (P := Quiet medium (UScalar.cast .U32 mtu))
    (fun q r => quiet_address4 q r) addrs4 len4 (by omega) _ _ _ _ _ _ _ _ _ _ rfl (by simp)
    (by simp) run.loop1 q0
  have q3 := quiet_broadcasts q2 run.broadcasts
  have q4 := loop6_install (P := Quiet medium (UScalar.cast .U32 mtu))
    (fun q r => quiet_request q (fun _ _ _ h => by cases h) (lastNow ▸ r)) addrs6 len6 _ l3 l4
    0#usize rfl q3 run.loop2
  obtain ⟨l5', q5, fields⟩ := StackEffect.configure_loop3_keeps addrs6 st₀.last_now len6
    (Quiet medium (UScalar.cast .U32 mtu))
    (fun _ _ _ q r => quiet_request q (fun _ _ _ h => by cases h) (lastNow ▸ r)) l4 0#usize _
    run.loop3 q4
  rw [link_eq_of_loop3Fields fields]
  exact q5

end NetConfigured
