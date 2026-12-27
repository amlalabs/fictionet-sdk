import StackWork.Loops.IpConfigureSix
import StackWork.Loops.RevalidateOwed

/-! # IP's IPv6 configuration with the revalidation's work counted

`ip_apply6_work` and `ip_configure6_work` with the revalidation of the owed
IPv6 messages bounded: one round per queued message, each a next-hop lookup
over at most IP's IPv6 address limit and its IPv6 routes, and a move of a
message of at most `N` octets. -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_ip.Counted
set_option autoImplicit false

namespace fictionet_stack.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The IPv6 revalidation's work for an IP `self` holds: its queue, routes and limit. -/
noncomputable def revalidateWork (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (N : Nat) : Nat :=
  3 + self.host.icmp.len.val * revalidateRoundCost
    (1 + revalidateHopCost6 self.host.address_limits.2.val self.host.routes6_len.val) N

private theorem revalidate_fits (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    ∀ host : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6,
      host.icmp = self.host.icmp → host.routes6_len = self.host.routes6_len →
      host.v6_len.val ≤ self.host.address_limits.2.val →
      Bounded (Host.revalidate_owed mem host now .V6) (revalidateWork self N) := by
  intro host icmp routes len
  apply (Host.revalidate_owed_work mem host now .V6 N hCap).mono
  unfold revalidateWork revalidateRoundCost revalidateHopCost revalidateHopCost6
  dsimp only
  rw [icmp, routes]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  omega

theorem ip_apply6_capacity_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Ip.apply6 mem self now)
      (3 + self.host.six.len.val * 10 + revalidateWork self N) :=
  ip_apply6_work mem self now _ (revalidate_fits mem self now N hCap)

theorem ip_configure6_capacity_work (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (addresses : Slice fictionet_layer_ip.Cidr6) (gateway : U128) (N : Nat)
    (hCap : ∀ q bytes, mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q =
      ok bytes → ∀ j m, bytes.index_usize j = ok m → m.len.val ≤ N) :
    Bounded (Ip.configure6 mem self now addresses gateway)
      (5 + (13 + self.host.six.len.val) * (Slice.len addresses).val + revalidateWork self N) :=
  ip_configure6_work mem self now addresses gateway _ (revalidate_fits mem self now N hCap)

end fictionet_stack.Counted
