import IpLayer.Lemmas.Host.IsDirect4Loop
import RfcFormIpHost
import IpLayer.Top.HostReading

/-! # IP's IPv6 address table as `rfc/ip` reads it (`SixRel`)

The native table `Host.six` (`Configured6`: the configured addresses, which of
them the link reported unique and which deprecated, the configured router and
the one the link named) stands for `rfc/ip`'s `Whole.Six`; the addresses IP
holds are its IPv6 address table `e6`, exactly the configured ones the link
reported unique (`Whole.Six.assigned`), and its IPv6 gateway the configured
router, else the one the link named (`Ip::apply6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-- The configured places of the native table, the first `len`: each address
with whether the link reported it unique and whether deprecated. -/
def placesOf (six : Configured6) : List (Cidr6 × Bool × Bool) :=
  (six.addresses.val.take six.len.val).zip
    ((six.assigned.val.take six.len.val).zip (six.deprecated.val.take six.len.val))

/-- The configured addresses of the native table, the first `len`, each with
whether the link reported it unique and whether deprecated. -/
def configuredOf (six : Configured6) : List Whole.SixEntry :=
  (placesOf six).map fun e => ⟨cidr6Of e.1, e.2.1, e.2.2⟩

/-- The addresses the RFC state configures are those of the native table. -/
theorem configuredOf_cidrs (six : Configured6) :
    (configuredOf six).map (·.cidr) = (configuredCidrs six).map cidr6Of := by
  have places : (six.addresses.val.take six.len.val).length ≤
      ((six.assigned.val.take six.len.val).zip (six.deprecated.val.take six.len.val)).length := by
    simp [six.addresses.property, six.assigned.property, six.deprecated.property]
  unfold configuredOf placesOf configuredCidrs
  rw [List.map_map, show ((·.cidr) ∘ fun e : Cidr6 × Bool × Bool => (⟨cidr6Of e.1, e.2.1, e.2.2⟩ : Whole.SixEntry)) =
    cidr6Of ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip places]

/-- The RFC state's IPv6 addresses and router `v` are those of the native table
`six`, with the addresses `e6` IP holds and its IPv6 gateway `gateway6`; the
addresses held are exactly the configured ones the link reported unique, so IP
holds no address it does not configure. -/
structure SixRel (six : Configured6) (e6 : Addresses6) (gateway6 : U128) (v : Whole.Six) : Prop where
  configured : v.configured = configuredOf six
  /-- The networks on the link are those of the native table's configured addresses. -/
  networks : e6.configured = configuredCidrs six
  held : v.held = e6.held.map cidr6Of
  held_assigned : v.held = v.assigned
  gateway : v.gateway = routerOf six.gateway
  router : v.router = routerOf six.router
  default : gateway6 = if six.gateway = 0#u128 then six.router else six.gateway

/-- The configured IPv6 addresses fit IP's address table, so `Ip::apply6` installs every one of
them the link reported unique: each is one a host may hold (`Ip::addrs_valid`, the rule
`Host::add6` applies), there are no more of them than the table takes (its limit and its arena),
and with any configured the MTU is at least IPv6's 1280 octets (RFC 8200 5, `Ip::build`). -/
structure SixFit {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  valid : ∀ e ∈ h.six.addresses.val.take h.six.len.val, e.«prefix».val ≤ 128 ∧
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  limit : h.six.len.val ≤ h.address_limits.2.val
  arena : ∀ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6 →
    h.six.len.val ≤ s6.length
  mtu : h.six.len.val ≠ 0 → 1280 ≤ h.config.mtu.val

end IpLayerSend
