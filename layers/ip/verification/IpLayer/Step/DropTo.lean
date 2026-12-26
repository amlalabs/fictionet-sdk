import IpLayer.Effect.Ip.Unblocked
import IpLayer.Lemmas.Revalidate
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.UnresolvedHop
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Inv.IpInv.FrameTactic

/-! # `Icmp::drop_to`: the owed messages to a next hop the link could not resolve are dropped

This file: `revalidate_frame6_owed_ok`, `revalidate_owed6_spec`, `unreachable_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

open IpLayerSend IpLayerRedirect in
/-- Each surviving frame satisfies the existing owed-frame route invariant
with the installed IPv6 addresses and gateway. -/
theorem revalidate_frame6_owed_ok (c : Config) (e4 : List Cidr4)
    (before after : Addresses6) (g4 : List U32) (g6 : List U128)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (paths : PathsInv c redir st)
    (gateway : U128) (packet updated : StackBoundary.Frame)
    (valid : OwedFrameOk c e4 before g4 g6 redir packet)
    (survives : revalidate_frame6 gateway after packet = some updated) :
    OwedFrameOk { c with gateway6 := gateway } e4 after g4 g6 redir updated := by
  by_cases family : packet.nextHop.length = 4
  · simp only [revalidate_frame6, family, ↓reduceIte, Option.some.injEq] at survives
    subst updated
    by_cases ipv6 : decide (packet.bytes.length ≥ 40 ∧ byteAt packet.bytes 0 / 16 = 6) = true
    · have enough := (of_decide_eq_true ipv6).1
      obtain ⟨dst, key⟩ := key6_form packet.bytes enough
      have old := (valid.2.2.2 st paths).1
      simp only [ipv6, ↓reduceIte, key] at old
      obtain ⟨hop, _, same⟩ := owedHop6 c e4 before g4 g6 redir st paths
        (source6 packet.bytes) dst (trafficClass6 packet.bytes) packet.nextHop old
      rw [same, length_natBytes] at family
      omega
    · have ipv4 : decide (packet.bytes.length ≥ 40 ∧ byteAt packet.bytes 0 / 16 = 6) = false := by
        simpa using ipv6
      obtain ⟨carried, _⟩ := valid.2.2.1 ipv4
      obtain ⟨data, datagram⟩ := owed_ipv4 carried
      obtain ⟨source, destination, tos, key⟩ :=
        key4_form packet.bytes (ipv4Meaning_len datagram.meaning)
      have old := (valid.2.2.2 st paths).1
      simp only [ipv4, Bool.false_eq_true, ↓reduceIte, key] at old
      obtain ⟨hop, chosen, same⟩ := owedHop4 c e4 before g4 g6 redir st paths
        source destination tos packet.nextHop old
      refine ⟨valid.1, valid.2.1, valid.2.2.1, fun current currentPaths => ?_⟩
      have route := firstHop4_of_hop4For { c with gateway6 := gateway } e4 after g4 g6
        redir current currentPaths source destination tos
      have chosenAfter :
          hop4For { c with gateway6 := gateway } e4 redir source destination tos = some hop := chosen
      rw [chosenAfter] at route
      simpa only [ipv4, Bool.false_eq_true, ↓reduceIte, key, same] using route
  · by_cases ipv6 : 40 ≤ packet.bytes.length ∧ v6Version packet.bytes = 6
    · let source : U128 := ⟨BitVec.ofNat 128 (v6Src packet.bytes)⟩
      let destination : U128 := ⟨BitVec.ofNat 128 (v6Dst packet.bytes)⟩
      simp only [revalidate_frame6, family, ipv6, ↓reduceIte] at survives
      change (if (source = 0#u128 ∧ destination = mld.ALL_MLDV2_ROUTERS) ∨
          after.held.any (fun address => decide (address.address = source)) = true then
        (hop6Of gateway after destination).map (fun hop => { packet with nextHop := natBytes 16 hop.val })
        else none) = some updated at survives
      split at survives
      · cases selected : hop6Of gateway after destination with
        | none => simp only [selected, Option.map_none, reduceCtorEq] at survives
        | some hop =>
          simp only [selected, Option.map_some, Option.some.injEq] at survives
          subst updated
          have version : decide (packet.bytes.length ≥ 40 ∧ byteAt packet.bytes 0 / 16 = 6) = true :=
            decide_eq_true (show 40 ≤ packet.bytes.length ∧ byteAt packet.bytes 0 / 16 = 6 from ipv6)
          have dst : destination.val = v6Dst packet.bytes := by
            change (BitVec.ofNat 128 (v6Dst packet.bytes)).toNat = _
            rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (beNat_lt _ 24 16)
          have key : Whole.key6 packet.bytes =
              ⟨true, source6 packet.bytes, natBytes 16 destination.val, trafficClass6 packet.bytes⟩ := by
            unfold Whole.key6
            rw [IpLayerV6.destination6_eq _ ipv6.1, dst]
          refine ⟨valid.1, valid.2.1, ?_, fun current currentPaths => ?_⟩
          · intro invalid
            rw [version] at invalid
            cases invalid
          · have route := firstHop6_of_hop6 { c with gateway6 := gateway } e4 after g4 g6
              redir current currentPaths (source6 packet.bytes) destination (trafficClass6 packet.bytes)
            change (match hop6Of gateway after destination with
              | some chosen => _
              | none => _) at route
            rw [selected] at route
            simpa only [version, ↓reduceIte, key] using route
      · cases survives
    · simp only [revalidate_frame6, family, ipv6, ↓reduceIte, reduceCtorEq] at survives


/-- `Host.revalidate_owed` for IPv6 gives `updated`, which changes only the owed queue: same ring, size and start,
owing the frames still valid against the host's IPv6 addresses and gateway. -/
structure RevalidatedOwed6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (addresses : Slice Cidr6)
    (fs : List StackBoundary.Frame) (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  revalidate_eq : Host.revalidate_owed mem host now .V6 = ok updated
  icmp_only : updated = { host with icmp := updated.icmp }
  count_eq : updated.icmp.count = host.icmp.count
  size_eq : updated.icmp.size = host.icmp.size
  start_eq : updated.icmp.start = host.icmp.start
  owes : Owes mem updated.icmp (fs.filterMap (revalidate_frame6 host.config.gateway6
    ⟨addresses.val.take host.v6_len.val, configuredCidrs host.six⟩))

/-- Reconfigure the native owed FIFO in place, retaining order and using
the same memory geometry. All other host fields are carried through. -/
theorem revalidate_owed6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (addresses : Slice Cidr6)
    (addressRead : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok addresses)
    (addressFits : host.v6_len.val ≤ addresses.length) (noStatic : host.routes6_len = 0#usize)
    (fs : List StackBoundary.Frame) (owed : Owes mem host.icmp fs)
    (countBound : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    ∃ (updated : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6), RevalidatedOwed6 mem host now addresses fs updated := by
  obtain ⟨ms, bs, arenas⟩ := owed.slices
  have initial : Part mem host.icmp (0#usize).val [] fs :=
    { count_pos := owed.count_pos, start_lt := owed.start_lt, len_le := owed.len_le,
      arena_bound := owed.arena_bound, size_le_u32 := owed.size_le, pre_le := by simp,
      cursor_end := by simpa using owed.frames_len,
      arenas := ⟨ms, bs,
        { messages_ref := arenas.queue_ref, bytes_ref := arenas.bytes_ref,
          message_room := arenas.message_room, byte_room := arenas.byte_room,
          slots_pre := fun _ inside => by simp at inside,
          slots_post := fun j inside => by simpa using arenas.slots j inside }⟩ }
  let effectiveNow := core.cmp.impls.OrdU64.max now host.now
  obtain ⟨metadata, bytes, kept, hloopPost⟩ := revalidate_loop_spec mem laws
    addresses effectiveNow host.icmp.len.val host [] fs 0#usize 0#usize
    (by simp) (by simp) initial countBound addressRead addressFits noStatic
  have loop := hloopPost.run; have stillOwed := hloopPost.owes
  refine ⟨{ host with icmp := { host.icmp with queue := metadata, bytes := bytes, len := kept } },
    { revalidate_eq := ?_, icmp_only := rfl, count_eq := rfl, size_eq := rfl, start_eq := rfl, owes := ?_ }⟩
  · unfold Host.revalidate_owed
    simp only [lift, bind_ok]
    unfold revalidateLoop at loop
    rw [loop]
    simp only [bind_ok, uncurry_apply_pair]
  · simpa only [List.nil_append] using stillOwed

/-- IP once the link could not resolve `hop`, but for the messages it owes: it has no Redirect through the hop and no
wait for it, and keeps the notice of an IPv6 one. -/
def gaveUp (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hop : fictionet_core.addresses.Address) (resolution : U64) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  let waited := ip.retry.any fun wait => decide (addrOf wait.1 = addrOf hop)
  { ip with
    host := { ip.host with redirect4_set := holdsPast ip.host hop }
    deferred_at := if waited then core.num.U64.MAX else ip.deferred_at
    retry := if waited then none else ip.retry
    failed_v6 := match (generalizing := false) hop with | .V4 _ => ip.failed_v6 | .V6 _ => resolution }

/-- What `Ip::unreachable` returns: IP that gave the hop up, without the owed messages to it. -/
theorem unreachable_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hop : fictionet_core.addresses.Address} {resolution : U64} {left}
    (dropped : icmp.Icmp.drop_to mem ip.host.icmp hop = ok left) :
    Ip.unreachable mem ip hop resolution =
      ok { gaveUp ip hop resolution with host := { (gaveUp ip hop resolution).host with icmp := left } } := by
  unfold Ip.unreachable gaveUp
  rw [dropped, bind_ok]
  cases hop <;> rcases ip.retry with _ | ⟨waited, _⟩ <;>
    simp [same_hop_spec, IpEffect.ip_unblocked_effect, holdsPast_v6, holdsPast_v4, lift] <;>
    repeat' (split <;> try simp_all)

open IpLayerSend in
/-- `Ip::unreachable hop` drops the owed messages to the failed hop and what the host routes through it. -/
theorem unreachable_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hop : fictionet_core.addresses.Address) (resolution : U64) :
    ∃ s', Ip.unreachable mem s hop resolution = ok s' ∧ s'.host.now = s.host.now ∧
      IpInv mem c e4 e6 g4 g6 s' (hopLost hop q) := by
  obtain ⟨i, hdropPost⟩ :=
    drop_to_spec mem hinv.memLaws s.host.icmp q.owed hop hinv.owed hinv.icmpCountHalf
  have hi := hdropPost.run; have hc := hdropPost.count_eq; have hsz := hdropPost.size_eq
  have hO := hdropPost.owes
  refine ⟨_, unreachable_run (resolution := resolution) hi, rfl, ?_⟩
  exact
    IpInvFrame.inv_frame hinv [.icmpQueue, .icmpBytes, .icmpStart, .icmpLen, .redirect4Set, .deferredAt] [.owed, .paths]
        (by ip_frame_same [hdropPost.count_eq, hdropPost.size_eq])
        (by ip_frame_same)
        (by
          ip_frame_rest
          case owed => exact hO
          case last4 =>
            exact fun d nh read => ⟨holdsPast_of_unset (hinv.last4 d nh read).1, (hinv.last4 d nh read).2⟩
          case last4Redir => exact fun held => hinv.last4Redir (held_of_holdsPast held)
          case redirGateway => exact fun held => hinv.redirGateway (held_of_holdsPast held)
          case redirStands => exact fun held => hinv.redirStands (held_of_holdsPast held)
          case owedOk =>
            intro f hf
            obtain ⟨old, other⟩ := List.mem_filter.mp hf
            exact (redirOf_past s.host hop i).symm ▸ owedOk_past hinv.paths (hinv.owedOk f old) (of_decide_eq_true other)
          case paths => exact (redirOf_past s.host hop i).symm ▸ pathsInv_past hinv.paths _
          case pmtu => exact hinv.pmtu)

/-- What a run of `Ip::unreachable` did: it dropped the owed messages to the failed hop, and left the state of
`unreachable_run`. -/
theorem unreachable_ran {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hop : fictionet_core.addresses.Address} {resolution : U64}
    (ran : Ip.unreachable mem ip hop resolution = ok ip') :
    ∃ left, icmp.Icmp.drop_to mem ip.host.icmp hop = ok left ∧
      ip' = { gaveUp ip hop resolution with host := { (gaveUp ip hop resolution).host with icmp := left } } := by
  have read := ran
  unfold Ip.unreachable at read
  obtain ⟨left, dropped, -⟩ := Library.bind_ok_inv read
  exact ⟨left, dropped, Library.ok_inj (ran.symm.trans (unreachable_run dropped))⟩

end IpLayerDropTo
