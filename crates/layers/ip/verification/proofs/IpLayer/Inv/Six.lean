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
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSend

/-- The configured places of the native table, the first `len`: each address
with whether the link reported it unique, whether deprecated, and whether a
duplicate. -/
def placesOf (six : Configured6) : List (Cidr6 × Bool × Bool × Bool) :=
  (six.addresses.val.take six.len.val).zip
    ((six.assigned.val.take six.len.val).zip
      ((six.deprecated.val.take six.len.val).zip (six.duplicate.val.take six.len.val)))

/-- The configured addresses of the native table, the first `len`, each with
whether the link reported it unique, whether deprecated, and whether a
duplicate. -/
def configuredOf (six : Configured6) : List Whole.SixEntry :=
  (placesOf six).map fun e => ⟨cidr6Of e.1, e.2.1, e.2.2.1, e.2.2.2⟩

/-- Checking whether `a` is marked duplicate in `configuredOf six` matches `duplicateCidrs six`. -/
theorem configuredOf_duplicates (six : Configured6) (a : U128) :
    ((configuredOf six).any fun e => decide (e.cidr.1 = natBytes 16 a.val) && e.duplicate) =
      (duplicateCidrs six).any fun d => decide (d = a) := by
  have fits (x : U128) : x.val < 256 ^ 16 := by have := u128_lt x; norm_num at *; omega
  have hA : six.addresses.val.length = 8 := six.addresses.property
  have hB : six.assigned.val.length = 8 := six.assigned.property
  have hD : six.deprecated.val.length = 8 := six.deprecated.property
  have hU : six.duplicate.val.length = 8 := six.duplicate.property
  rw [Bool.eq_iff_iff]
  simp only [configuredOf, placesOf, duplicateCidrs, List.any_eq_true, List.mem_map,
    List.mem_filterMap, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, haddr, hdup⟩
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
    simp only [List.length_zip, List.length_take, hA, hB, hD, hU] at hj
    have hjl : j < min six.len.val 8 := by omega
    simp only [List.getElem_zip, List.getElem_take] at hjp
    subst hjp
    dsimp only at haddr hdup
    have haddr' : (six.addresses.val[j]'(by omega)).address = a :=
      UScalar.eq_of_val_eq (natBytes_inj 16 _ _ (fits _) (fits _) haddr)
    refine ⟨(six.addresses.val[j]'(by omega)).address, ⟨⟨six.addresses.val[j]'(by omega),
      six.duplicate.val[j]'(by omega)⟩, ?_, ?_⟩, haddr'⟩
    · rw [List.mem_iff_getElem]
      exact ⟨j, by simp [List.length_take, List.length_zip, hA, hU]; omega, by simp⟩
    · simp [hdup]
  · rintro ⟨d, ⟨p, hp, hres⟩, rfl⟩
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
    simp only [List.length_take, List.length_zip, hA, hU] at hj
    have hjl : j < min six.len.val 8 := by omega
    simp only [List.getElem_take, List.getElem_zip] at hjp
    subst hjp
    simp only at hres
    split at hres
    · rename_i hdup
      injection hres with haddr
      refine ⟨_, ⟨(six.addresses.val[j]'(by omega), six.assigned.val[j]'(by omega),
        six.deprecated.val[j]'(by omega), six.duplicate.val[j]'(by omega)), ?_, rfl⟩, ?_, hdup⟩
      · rw [List.mem_iff_getElem]
        exact ⟨j, by simp [List.length_zip, List.length_take, hA, hB, hD, hU]; omega, by simp⟩
      · simp [cidr6Of, haddr]
    · cases hres

/-- The RFC state's IPv6 addresses and router `v` are those of the native table
`six`, with the addresses `e6` IP holds and its IPv6 gateway `gateway6`; the
addresses held are exactly the configured ones the link reported unique, so IP
holds no address it does not configure. -/
structure SixRel (six : Configured6) (e6 : Addresses6) (gateway6 : U128) (v : Whole.Six) : Prop where
  configured : v.configured = configuredOf six
  /-- The networks on the link are those of the native table's configured addresses. -/
  networks : e6.configured = configuredCidrs six
  /-- The duplicate addresses are those the native table marks as duplicates. -/
  duplicates : e6.duplicates = duplicateCidrs six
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
