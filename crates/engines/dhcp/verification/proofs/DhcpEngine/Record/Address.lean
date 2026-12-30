import FictionetEngineDhcp
import AddressOctets
import CoreProofs.Lemmas.AddressSame

/-! # An address and the number its octets spell

The engine's calls and rows hold an address as `core::net::Ipv4Addr`, four
octets, and a message's fixed fields hold it as a `u32`. `num` and `addr` go
from one to the other as `to_bits` and `from_bits` do. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpAddress

/-- The number the octets of `a` spell, the first octet the highest. -/
def num (a : core.net.ip_addr.Ipv4Addr) : U32 := core.num.U32.from_be_bytes a.octets

/-- The address whose octets spell `x`. -/
@[irreducible] def addr (x : U32) : core.net.ip_addr.Ipv4Addr := ⟨core.num.U32.to_be_bytes x⟩

/-- 0.0.0.0. -/
abbrev unspecified : core.net.ip_addr.Ipv4Addr := addr 0#u32

/-- 255.255.255.255. -/
abbrev broadcast : core.net.ip_addr.Ipv4Addr := addr 4294967295#u32

@[simp] theorem num_addr (x : U32) : num (addr x) = x := by
  unfold addr
  exact AddressOctets.u32_from_to x

@[simp] theorem addr_num (a : core.net.ip_addr.Ipv4Addr) : addr (num a) = a := by
  unfold addr
  exact congrArg core.net.ip_addr.Ipv4Addr.mk (AddressOctets.u32_to_from a.octets)

@[simp] theorem num_inj {a b : core.net.ip_addr.Ipv4Addr} : num a = num b ↔ a = b :=
  ⟨fun h => by rw [← addr_num a, h, addr_num], congrArg num⟩

instance : DecidableEq core.net.ip_addr.Ipv4Addr := fun _ _ => decidable_of_iff _ num_inj

/-- An address is `addr x` when its number is `x`. -/
theorem eq_addr {a : core.net.ip_addr.Ipv4Addr} {x : U32} : a = addr x ↔ num a = x := by
  rw [← num_inj, num_addr]

theorem max_eq : core.num.U32.MAX = 4294967295#u32 := by decide +kernel

/-- Every bit of its number is set: the limited broadcast address. -/
@[simp] theorem num_eq_max {a : core.net.ip_addr.Ipv4Addr} :
    num a = core.num.U32.MAX ↔ a = broadcast := by
  rw [max_eq, eq_addr]

/-! ## The calls of `core::net` -/

@[simp] theorem to_bits_eq (a : core.net.ip_addr.Ipv4Addr) :
    core.net.ip_addr.Ipv4Addr.to_bits a = ok (num a) := by
  unfold core.net.ip_addr.Ipv4Addr.to_bits
  rfl

@[simp] theorem from_bits_eq (x : U32) :
    core.net.ip_addr.Ipv4Addr.from_bits x = ok (addr x) := by
  simp only [core.net.ip_addr.Ipv4Addr.from_bits, lift, bind_ok, addr]

@[simp] theorem octets_eq (a : core.net.ip_addr.Ipv4Addr) :
    core.net.ip_addr.Ipv4Addr.impl.octets a = ok a.octets := by
  unfold core.net.ip_addr.Ipv4Addr.impl.octets
  rfl

@[simp] theorem clone_eq (a : core.net.ip_addr.Ipv4Addr) :
    core.net.ip_addr.Ipv4Addr.Insts.CoreCloneClone.clone a = ok a := by
  unfold core.net.ip_addr.Ipv4Addr.Insts.CoreCloneClone.clone
  rfl

@[simp] theorem eq_eq (a b : core.net.ip_addr.Ipv4Addr) :
    core.net.ip_addr.Ipv4Addr.Insts.CoreCmpPartialEqIpv4Addr.eq a b = ok (decide (a = b)) := by
  cases a
  cases b
  simp only [core.net.ip_addr.Ipv4Addr.Insts.CoreCmpPartialEqIpv4Addr.eq, AddressSame.octets_eq,
    core.net.ip_addr.Ipv4Addr.mk.injEq]

@[simp] theorem unspecified_eq : core.net.ip_addr.Ipv4Addr.UNSPECIFIED = ok unspecified := by
  simp only [core.net.ip_addr.Ipv4Addr.UNSPECIFIED, core.net.ip_addr.Ipv4Addr.new]
  exact congrArg ok (eq_addr.mpr (by decide +kernel))

@[simp] theorem broadcast_eq : core.net.ip_addr.Ipv4Addr.BROADCAST = ok broadcast := by
  simp only [core.net.ip_addr.Ipv4Addr.BROADCAST, core.net.ip_addr.Ipv4Addr.new]
  exact congrArg ok (eq_addr.mpr (by decide +kernel))

end DhcpAddress
