import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite

/-! # What a host can carry in one IPv6 packet

`Carries6`: a fragment always has room for data behind its headers. `IpInv.carries6` gives it for every host of a run, and
`Carries6.kept` for a host whose settings and path estimates are the same. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerPmtu IpLayerSend
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The host sends at any time at least 16 octets behind the IPv6 header in one packet. -/
def Carries6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∀ now destination, ∃ most, Host.payload_max6 mem { host with now } destination = ok most ∧ 16 ≤ most.val

/-- What the size of an IPv6 packet follows from, but the clock. -/
def sizes6 (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (host.payload_max, host.has_pmtu6, host.pmtu6, host.path_mtu_entries, host.config)

theorem Carries6.kept (carries : Carries6 mem host) (same : sizes6 after = sizes6 host) : Carries6 mem after := by
  intro now destination
  obtain ⟨most, run, enough⟩ := carries now destination
  refine ⟨most, ?_, enough⟩
  simp only [sizes6, Prod.mk.injEq] at same
  rw [← run]
  simp only [Host.payload_max6, Host.pmtu6_entries, same]

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- A host with these limits and path estimates carries that much. -/
theorem Carries6.of_limits (pmtu : Pmtu6Related mem s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths)
    (pmax : PayloadMax c e4 e6 g4 g6 s q) (least : 68 ≤ c.mtu.val) : Carries6 mem s.host := by
  intro now destination
  obtain ⟨entries, view, same, -, bounds⟩ := pmtu
  obtain ⟨most, run, value⟩ := payload_max6_native mem { s.host with now } entries view destination
  refine ⟨most, run, ?_⟩
  have link := pmax.payload6
  have floor := pmax.mtu6_floor
  rw [same] at bounds
  dsimp only at value
  split at value
  · rename_i held
    have := bounds _ (slot_learned held.1) held.1
    omega
  · omega

/-- **A host of a run carries that much.** -/
theorem _root_.IpLayerSend.IpInv.carries6 (inv : IpInv mem c e4 e6 g4 g6 s q) : Carries6 mem s.host :=
  .of_limits inv.pmtu inv.pmax ((by decide : 68 ≤ 576).trans (hostOf_mtu4_ge_576 inv.cfgOk).1)

end IpLayerTop
