import IpLayer.Effect.Hold6Installs
import IpLayer.Effect.Configure6Table
import IpLayer.Lemmas.NativeOwedAnswers
import IpLayer.Top.Configure6.Assignable

/-! # `Ip::apply6` and `Ip::configure6` answer, and what IP holds after

`configure6_answers`: IP holds the addresses given that the link reported unique, its IPv6 router is
the one given or else the one the link named, and of the messages owed those stay that the recheck
keeps. `apply6_answers` is the part both a configure and a report of the link run. With static
routes installed and `any_ip` on or off, on any memory. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerDropTo

set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- What `Ip::apply6` leaves, its address arena having `places`: the addresses `installedSix` names,
the router configured or else the one the link named, no IPv6 route kept from the last lookup, and
of the messages owed those that `check`, read on the host as it is after, keeps. Nothing else
changes. -/
structure Apply6Answers (mem : Mem) (before : IpState) (now : U64) (places : Nat)
    (check : HostState → Bool → StackBoundary.Frame → Option StackBoundary.Frame)
    (frames : List StackBoundary.Frame) (after : IpState) : Prop where
  run : Ip.apply6 mem before now = ok after
  frame : after = { before with host :=
    { before.host with
      v6 := after.host.v6, v6_len := after.host.v6_len,
      config := { before.host.config with gateway6 := gatewayOf before.host.six },
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX,
      icmp := after.host.icmp,
      six := { before.host.six with
        changes := core.num.U64.wrapping_add before.host.six.changes 1#u64 } } }
  addresses : ∃ held, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref after.host.v6 = ok held ∧
    held.length = places ∧
    held.val.take after.host.v6_len.val =
      installedSix before.host.six (min places before.host.address_limits.2.val)
  room : after.host.v6_len.val ≤ min places before.host.address_limits.2.val
  count : after.host.icmp.count = before.host.icmp.count
  most : after.host.icmp.most = before.host.icmp.most
  size : after.host.icmp.size = before.host.icmp.size
  start : after.host.icmp.start = before.host.icmp.start
  owes : Owes mem after.host.icmp
    (IpLayerTop.recheckAll (check { after.host with icmp := before.host.icmp, six := before.host.six }) frames)

/-- `Ip::apply6` answers. `check` is any reading of the recheck's decisions on the host with the new
addresses and router. -/
theorem apply6_answers (mem : Mem) (laws : MemLaws mem) (before : IpState) (now : U64)
    (small : before.host.six.len.val ≤ 8) {places : Slice Cidr6}
    (arena : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref before.host.v6 = ok places)
    (check : HostState → Bool → StackBoundary.Frame → Option StackBoundary.Frame)
    (reads : ∀ (host : HostState) (held : Slice Cidr6),
      host = { before.host with
        v6 := host.v6, v6_len := host.v6_len,
        config := { before.host.config with gateway6 := gatewayOf before.host.six },
        last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX } →
      mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok held →
      host.v6_len.val ≤ held.length →
      NativeOwedCheckReads mem .V6 (core.cmp.impls.OrdU64.max now before.host.now) (check host) host)
    (frames : List StackBoundary.Frame) (owed : Owes mem before.host.icmp frames)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max) :
    ∃ after, Apply6Answers mem before now places.length check frames after := by
  obtain ⟨v6a, na, s6a, runA, a1, a2, a3, a3b, a4⟩ := hold6_installs mem laws false
    { before.host with v6_len := 0#usize } places small arena (Nat.zero_le _)
  have capA : v6CapOf { before.host with v6_len := 0#usize } places =
      min places.length before.host.address_limits.2.val := rfl
  rw [capA] at a3 a3b a4
  have capB : v6CapOf { before.host with v6 := v6a, v6_len := na } s6a =
      min places.length before.host.address_limits.2.val := by rw [v6CapOf, a2]
  obtain ⟨v6b, nb, s6b, runB, b1, b2, b3, b3b, b4⟩ := hold6_installs mem laws true
    { before.host with v6 := v6a, v6_len := na } s6a small a1 (by rw [capB]; exact a3b)
  rw [capB] at b3 b3b b4
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_add, Nat.sub_zero, List.take_zero,
    List.nil_append] at a3 a4
  have held : s6b.val.take nb.val =
      installedSix before.host.six (min places.length before.host.address_limits.2.val) := by
    rw [b4, a4, installedSix, assignedFrom, List.filter_append, List.take_append]
    congr 2
    rw [a3]
    omega
  have length : s6b.length = places.length := b2.trans a2
  let routed : HostState :=
    { before.host with
      v6 := v6b, v6_len := nb,
      config := { before.host.config with gateway6 := gatewayOf before.host.six },
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX }
  by_cases empty : before.host.icmp.len = 0#usize
  · have none : frames = [] := owed.nil_iff.mpr (by rw [empty]; rfl)
    subst none
    refine ⟨{ before with host := { routed with six := { before.host.six with
      changes := core.num.U64.wrapping_add before.host.six.changes 1#u64 } } },
      { run := ?_, frame := rfl, addresses := ⟨s6b, b1, length, held⟩, room := b3b, count := rfl
        most := rfl, size := rfl, start := rfl, owes := owed }⟩
    exact (apply6_stages mem).mpr ⟨_, _, _, runA, runB, by rw [ite_eq_left empty]; rfl, rfl⟩
  · obtain ⟨rechecked, recheck, same, count, most, size, start, owes⟩ := native_revalidate_owed_checked mem laws
      routed now .V6 _ (reads routed s6b rfl b1 (by rw [length]; exact b3b.trans (Nat.min_le_left _ _)))
      frames owed countBound
    have sixSame : rechecked.six = before.host.six := by rw [same]
    refine ⟨{ before with host := { rechecked with six := { rechecked.six with
      changes := core.num.U64.wrapping_add before.host.six.changes 1#u64 } } },
      { run := ?_, frame := ?_, addresses := ⟨s6b, ?_, length, ?_⟩, room := ?_, count := count
        most := most, size := size, start := start, owes := ?_ }⟩
    · exact (apply6_stages mem).mpr ⟨_, _, _, runA, runB, by rw [ite_eq_right empty]; exact recheck,
        by rw [sixSame]⟩
    · generalize rechecked.icmp = ring at same
      subst same
      rfl
    · show mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref rechecked.v6 = _
      rw [same]; exact b1
    · show s6b.val.take rechecked.v6_len.val = _
      rw [same]; exact held
    · show rechecked.v6_len.val ≤ _
      rw [same]; exact b3b
    · generalize rechecked.icmp = ring at same owes ⊢
      subst same
      exact owes

/-- What `Ip::configure6` leaves, given the addresses `addrs` and the router `gateway`, its address
arena having `places`: the table of the first eight given with what the link reported of each, the
addresses it installs, the router given or else the one the link named, one more change counted, and
of the messages owed those that the IPv6 recheck keeps. Nothing else changes. -/
structure Configure6Answers (mem : Mem) (before : IpState) (now : U64) (addrs : Slice Cidr6)
    (gateway : U128) (places : Nat) (frames : List StackBoundary.Frame) (after : IpState) : Prop where
  run : Ip.configure6 mem before now addrs gateway = ok after
  frame : after = { before with host :=
    { before.host with
      v6 := after.host.v6, v6_len := after.host.v6_len,
      config := { before.host.config with gateway6 := gatewayOf after.host.six },
      last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX,
      icmp := after.host.icmp, six := after.host.six } }
  kept : after.host.six.len.val = min addrs.length 8
  table : ConfiguredTable addrs before.host.six after.host.six after.host.six.len
  given : after.host.six.gateway = gateway
  router : after.host.six.router = before.host.six.router
  changes : after.host.six.changes = core.num.U64.wrapping_add before.host.six.changes 1#u64
  addresses : ∃ held, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref after.host.v6 = ok held ∧
    held.val.take after.host.v6_len.val =
      installedSix after.host.six (min places before.host.address_limits.2.val)
  room : after.host.v6_len.val ≤ min places before.host.address_limits.2.val
  count : after.host.icmp.count = before.host.icmp.count
  most : after.host.icmp.most = before.host.icmp.most
  size : after.host.icmp.size = before.host.icmp.size
  start : after.host.icmp.start = before.host.icmp.start
  owes : Owes mem after.host.icmp (nativeRechecked mem { after.host with icmp := before.host.icmp } .V6
    (core.cmp.impls.OrdU64.max now before.host.now) frames)

/-- `Ip::configure6` answers. -/
theorem configure6_answers (mem : Mem) (laws : MemLaws mem) (before : IpState) (now : U64)
    (addrs : Slice Cidr6) (gateway : U128) (small : before.host.six.len.val ≤ 8)
    {places : Slice Cidr6} {routes : Slice routes.Route6}
    (arena : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref before.host.v6 = ok places)
    (routesRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref before.host.routes6 = ok routes)
    (frames : List StackBoundary.Frame) (owed : Owes mem before.host.icmp frames)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max) :
    ∃ after, Configure6Answers mem before now addrs gateway places.length frames after := by
  obtain ⟨six, count, loop, counted, router, changes, table⟩ := configure6_loop_table addrs before.host.six small
  obtain ⟨after, post⟩ := apply6_answers mem laws
    { before with host := { before.host with six := { six with len := count, gateway } } } now
    (by show count.val ≤ 8; omega) arena
    (fun host begun packet => (nativeObservedHop mem host .V6 begun
      (core.cmp.impls.OrdU64.max now before.host.now) packet).map fun hop => { packet with nextHop := addrOf hop })
    (fun host held same read fits => native_observed_hop6_reads mem host held routes read fits
      (by rw [same]; exact routesRead) _)
    frames owed countBound
  obtain ⟨run, frame, addresses, room, ringCount, ringMost, ringSize, ringStart, owes⟩ := post
  have run : Ip.configure6 mem before now addrs gateway = ok after :=
    (configure6_stages mem).mpr ⟨six, count, loop, run⟩
  have sixIs := congrArg (fun state : IpState => state.host.six) frame
  have same : SameRouting { after.host with icmp := before.host.icmp }
      { after.host with icmp := before.host.icmp, six := { six with len := count, gateway } } := by
    constructor <;> first | rfl | exact (congrArg configuredCidrs sixIs).trans rfl | exact (congrArg duplicateCidrs sixIs).trans rfl
  have owes : Owes mem after.host.icmp (nativeRechecked mem { after.host with icmp := before.host.icmp } .V6
      (core.cmp.impls.OrdU64.max now before.host.now) frames) := by
    simp only [nativeRechecked, nativeObservedHop6_reads mem same]
    exact owes
  obtain ⟨held, read, -, value⟩ := addresses
  refine ⟨after, ?_⟩
  generalize v6Is : after.host.v6 = v6, lenIs : after.host.v6_len = len, ringIs : after.host.icmp = ring at *
  subst frame
  exact { run, frame := rfl, kept := counted, table := ⟨table.addresses, table.assigned, table.deprecated, table.duplicate⟩
          given := rfl, router, changes := congrArg (core.num.U64.wrapping_add · 1#u64) changes
          addresses := ⟨held, read, value⟩, room, count := ringCount, most := ringMost, size := ringSize, start := ringStart
          owes }

/-- `Ip::configure6` leaves as many messages owed as the recheck of the IPv6 messages leaves, run on
the host with the new addresses and router and the messages owed before. -/
theorem Configure6Answers.owed_as_rechecked {mem : Mem} (laws : MemLaws mem) {before after : IpState}
    {now : U64} {addrs : Slice Cidr6} {gateway : U128} {places : Nat} {frames : List StackBoundary.Frame}
    (post : Configure6Answers mem before now addrs gateway places frames after)
    {addresses : Slice Cidr6} {table : Slice routes.Route6}
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref after.host.v6 = ok addresses)
    (addressFits : after.host.v6_len.val ≤ addresses.length)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref after.host.routes6 = ok table)
    (owed : Owes mem before.host.icmp frames)
    (countBound : before.host.icmp.count.val + before.host.icmp.count.val ≤ Usize.max)
    {rechecked : HostState}
    (run : Host.revalidate_owed mem { after.host with icmp := before.host.icmp } now .V6 = ok rechecked) :
    after.host.icmp.len = rechecked.icmp.len := by
  obtain ⟨same, again, _, _, _, _, _, owes⟩ := native_revalidate6_answers mem laws
    { after.host with icmp := before.host.icmp } addresses table addressRead addressFits tableRead now
    frames owed countBound
  obtain rfl := Library.ok_inj (run.symm.trans again)
  have clock := congrArg (fun state : IpState => state.host.now) post.frame
  refine UScalar.eq_of_val_eq ?_
  rw [← owes.messages, ← post.owes.messages]
  simp only [clock]

/-- After `Ip::configure6` with addresses that a host `cfg`, whose own they are, may use (`Assignable`:
RFC 4291 2.5.2, 2.5.3, 2.7) and prefixes of at most 128 bits, IP holds `heldSix` of the first eight
given, in the places it has (its arena, and its limit of addresses), and its IPv6 router is the one
given, or with none given (zero) the one the link named.

What the link reported (each address, whether unique and whether deprecated; the router) is read from
IP's own table before the call, `before.host.six`. That the table is what the link said is not
stated here. -/
theorem Configure6Answers.holds {mem : Mem} {before after : IpState} {now : U64} {addrs : Slice Cidr6}
    {gateway : U128} {places : Nat} {frames : List StackBoundary.Frame}
    (post : Configure6Answers mem before now addrs gateway places frames after)
    {cfg : FictionetSpec.Ip.Host.HostConfig}
    (may : ∀ cidr ∈ addrs.val, cidr.«prefix».val ≤ 128 ∧
      FictionetSpec.Ip.Host.Assignable cfg true (FictionetSpec.Ip.natBytes 16 cidr.address.val)) :
    (∃ held, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref after.host.v6 = ok held ∧
      held.val.take after.host.v6_len.val =
        heldSix before.host.six (min places before.host.address_limits.2.val) (addrs.val.take 8)) ∧
    after.host.config.gateway6 = if gateway.val = 0 then before.host.six.router else gateway := by
  constructor
  · obtain ⟨held, read, value⟩ := post.addresses
    have front : addrs.val.take (min addrs.length 8) = addrs.val.take 8 := by
      rw [Nat.min_comm, ← List.take_take, Slice.length, List.take_length]
    exact ⟨held, read, value.trans ((post.table.installed _ fun cidr inside =>
      addr6Ok_of_assignable (may cidr inside).1 (may cidr inside).2).trans (by rw [post.kept, front]))⟩
  · have set := congrArg (fun state : IpState => state.host.config.gateway6) post.frame
    refine set.trans ?_
    show gatewayOf after.host.six = _
    rw [gatewayOf, post.given, post.router]
    by_cases zero : gateway = 0#u128
    · subst zero; rfl
    · have nonzero : gateway.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      simp only [bne_iff_ne, ne_eq, zero, not_false_eq_true, ↓reduceIte, nonzero]

end IpLayerSix
