import Ip.Facts.IcmpActs
import IpLayer.Top.OwedOfOtherFamily
import StackProofs.Top.GivenTime.IpSettings
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Top.Admission.Check6

/-! # A message whose route ends at 3 seconds

IP looks at the messages it owes again when a setting changes, at the time it is given: before 3
seconds this one stays, after it goes no more. So the time a setting hands IP shows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop
open StackEffect.Tx (ipMem)
open FictionetSpec.Ip.Witness (reply6 reply6_encodes)

set_option autoImplicit false

namespace StackAccept

variable {im : IpMemory}

/-- The host's address. -/
def own : U128 := 0x20010db8000000000000000000000002#u128

/-- An Echo Reply to `2001:db8::1`, which is not on the host's network. -/
def octets : List U8 :=
  [0x60#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0xa#u8, 0x3a#u8, 0x40#u8,
   0x20#u8, 1#u8, 0xd#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 2#u8,
   0x20#u8, 1#u8, 0xd#u8, 0xb8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
   0x81#u8, 0#u8, 0xba#u8, 0xda#u8, 0#u8, 1#u8, 0#u8, 1#u8, 0x68#u8, 0x69#u8]

theorem octets_reply : HostMessage (IpLayerWire.wire octets) := by
  rw [show IpLayerWire.wire octets = reply6 by decide +kernel]
  exact .icmp6 (x := .echoReply 0 1 1 [0x68, 0x69])
    ⟨reply6_encodes, by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel⟩ trivial

theorem octets_fit : octets.length ≤ Usize.max := by
  rw [show octets.length = 50 from rfl]
  scalar_tac

theorem two_fit : 1 + 1 ≤ Usize.max := by scalar_tac

/-- The router `fe80::aa`. -/
def router : Array U8 16#usize :=
  .make 16#usize [0xfe#u8, 0x80#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0xaa#u8]

/-- Its route to `2001:db8::/48`, which ends at 3 seconds. -/
def route : routes.Route6 :=
  ⟨0x20010db8000000000000000000000000#u128, 48#u8, 0xfe8000000000000000000000000000aa#u128, 3000#u64⟩

def owed : StackBoundary.Frame := ⟨IpLayerWire.addrOf (.V6 router), IpLayerWire.wire octets, 0⟩

/-- One place, which holds the message. -/
def ring :
    icmp.Icmp IpMemory.owned.M (Array Cidr4 4#usize) (Array Cidr6 4#usize) (Array routes.Route4 8#usize)
      (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize) IpMemory.owned.Reassembly IpMemory.owned.Messages
      IpMemory.owned.MessageBytes (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) where
  queue := ⟨.from [⟨50#usize, .V6 router, 0#usize, 0#usize, 0#u32⟩] (by scalar_tac)⟩
  bytes := ⟨.from octets octets_fit⟩
  count := 1#usize
  most := 1#usize
  size := 50#usize
  start := 0#usize
  len := 1#usize

theorem ring_owes : Owes (ipMem IpMemory.owned) ring [owed] := by
  refine ⟨[{ owed with piece := 0, gone := 0, identification := 0 }], ?_, by simp [OwedMessage.frames_whole]⟩
  exact {
    count_pos := (by decide : 0 < 1)
    start_lt := (by decide : 0 < 1)
    len_le := (by decide : 1 ≤ 1)
    arena_bound := by simp only [ring]; scalar_tac
    size_ge := (by decide : 40 ≤ 50)
    size_le := (by decide : 50 ≤ 65576)
    held_len := rfl
    begun := nofun
    sound := List.forall_mem_singleton.mpr ⟨⟨by decide, rfl⟩, rfl, octets_reply⟩
    slices := by
      refine ⟨ring.queue.slice, ring.bytes.slice, rfl, rfl, (by decide : 1 ≤ 1), (by decide : 1 * 50 ≤ 50), fun i inside => ?_⟩
      obtain rfl : i = 0 := by simpa using inside
      refine ⟨⟨50#usize, .V6 router, 0#usize, 0#usize, 0#u32⟩, rfl, le_refl _, ?_⟩
      simp only [messageAt, frameAt, ring, owed, Slice.from_val, List.getElem_cons_zero]
      rfl }

/-- `host`, holding `own`, which the link found unique, with the route alone, and owing the message. -/
def owing (host : IpHost IpMemory.owned) : IpHost IpMemory.owned :=
  { host with
    config := { host.config with any_ip := false, gateway6 := 0#u128 }
    v6 := Array.repeat 4#usize ⟨own, 128#u8⟩, v6_len := 1#usize
    v4_len := 0#usize
    routes6 := Array.repeat 8#usize route, routes6_len := 1#usize
    six := { host.six with
      addresses := Array.repeat 8#usize ⟨own, 128#u8⟩, assigned := Array.repeat 8#usize true
      deprecated := Array.repeat 8#usize false, duplicate := Array.repeat 8#usize false, len := 1#usize, router := 0#u128 }
    redirect4_set := false
    address_limits := (4#usize, 4#usize), route_limits := (8#usize, 8#usize)
    now := 0#u64
    icmp := ring }

/-- The route takes the message until it ends. -/
theorem stays_until (now : U64) (dups : List U128) :
    revalidate_frame6_static 0#u128 ⟨[⟨own, 128#u8⟩], [⟨own, 128#u8⟩], dups⟩ [route] now false owed = if now.val < 3000 then some owed
        else none := by
  have chosen : selectRoute6 [route] 0x20010db8000000000000000000000001#u128 now =
      if now.val < 3000 then some route.gateway else none := by
    by_cases early : now.val < 3000
    · have takes : route6MatchesAt now 0x20010db8000000000000000000000001#u128 route = true := by
        unfold route6MatchesAt
        rw [show decide (now.val < route.expires_at.val) = true from decide_eq_true early]
        decide
      simp only [selectRoute6, List.foldl, selectRoute6Step, takes, ↓reduceIte, Option.map_some, early]
    · rw [selectRoute6_expired_cons route [] _ now (Nat.le_of_not_lt early), ite_eq_right early]
      rfl
  unfold revalidate_frame6_static
  have hop : owed.nextHop.length ≠ 4 := by decide
  have six : 40 ≤ owed.bytes.length ∧ FictionetSpec.Ip.v6Version owed.bytes = 6 := by decide
  have source : (⟨BitVec.ofNat 128 (FictionetSpec.Ip.v6Src owed.bytes)⟩ : U128) = own := by decide
  have destination : (⟨BitVec.ofNat 128 (FictionetSpec.Ip.v6Dst owed.bytes)⟩ : U128) =
      0x20010db8000000000000000000000001#u128 := by decide
  have held : [(⟨own, 128#u8⟩ : Cidr6)].any (fun address => decide (address.address = own)) = true := by decide
  simp only [hop, six, source, destination, held, and_self, or_true, ↓reduceIte, chosen]
  split_ifs <;> first | contradiction | rfl

/-- So it does with the message as all that is owed. -/
theorem stays_owed_until (now : U64) (dups : List U128) :
    IpLayerTop.recheckAll (revalidate_frame6_static 0#u128 ⟨[⟨own, 128#u8⟩], [⟨own, 128#u8⟩], dups⟩ [route] now) [owed] =
      if now.val < 3000 then [owed] else [] := by
  have first : FictionetSpec.Ip.Host.Whole.laterFragment owed = false := by decide
  simp only [IpLayerTop.recheckAll, List.takeWhile_cons, List.dropWhile_cons, first, Bool.false_eq_true, ↓reduceIte,
    List.filterMap_cons, stays_until]
  split_ifs <;> rfl

/-- The recheck of the IPv4 messages leaves it as it is. -/
theorem four_looks (host : IpHost im) (now : U64) (fits : host.v4_len.val ≤ 4)
    (owes : Owes (ipMem im) host.icmp [owed]) (half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed (ipMem im) host now .V4 = ok after ∧ after = { host with icmp := after.icmp } ∧
      after.icmp.count = host.icmp.count ∧ after.icmp.most = host.icmp.most ∧ Owes (ipMem im) after.icmp [owed] :=
  revalidate_owed4_keeps6 (ipMem im) StackDriven.ipMem_laws host (addresses := host.v4.to_slice)
    (table := host.routes4.to_slice) rfl (by simpa [Array.to_slice, Slice.length] using fits) rfl now owes (by decide) half

/-- The recheck of the IPv6 messages at `now`, on a host that holds `own` and has the route alone:
the message stays until the route ends, and goes no more after. -/
theorem six_looks (host : IpHost im) (now : U64) (holds : host.v6.val.take host.v6_len.val = [⟨own, 128#u8⟩])
    (given : IpLayerHost.configuredCidrs host.six = [⟨own, 128#u8⟩])
    (fits : host.v6_len.val ≤ 4) (routed : host.routes6.val.take host.routes6_len.val = [route])
    (off : host.config.any_ip = false) (direct : host.config.gateway6 = 0#u128) (begun : host.now.val ≤ now.val)
    (owes : Owes (ipMem im) host.icmp [owed]) (half : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ after, Host.revalidate_owed (ipMem im) host now .V6 = ok after ∧
      after.icmp.len.val = if now.val < 3000 then 1 else 0 := by
  obtain ⟨after, run, _, _, _, _, _, left⟩ := revalidate_owed6_static_spec (ipMem im) StackDriven.ipMem_laws host
    now host.v6.to_slice host.routes6.to_slice rfl (by simpa [Array.to_slice, Slice.length] using fits) rfl off
    [owed] owes half
  refine ⟨after, run, ?_⟩
  rw [← left.messages, Array.val_to_slice, Array.val_to_slice, holds, given, routed, triedOrder_no_default (by decide),
    direct, stays_owed_until]
  have clock : (core.cmp.impls.OrdU64.max now host.now).val = now.val := by
    unfold core.cmp.impls.OrdU64.max
    split_ifs with less
    · rfl
    · have : ¬ host.now.val < now.val := less
      omega
  rw [clock]
  split_ifs <;> rfl

end StackAccept
