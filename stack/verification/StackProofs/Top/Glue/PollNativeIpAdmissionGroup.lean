import StackProofs.Top.Glue.PollNativeIpAdmissionWire
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken4
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken6
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Multicast.IgmpPacketRead
import IpLayer.Top.Multicast.MldPacketRead

/-! The group reports: an IGMPv2 Report and Leave from the host's first address or the
unspecified one, an MLDv2 Report from a link-local address or the unspecified one. Each
call makes at most one message, which the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

/-- The part the three emit calls share: a place is asked for, the packet written into it
and counted. -/
private def emitted (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (write : Slice U8 → Result (Option Usize × Slice U8)) (address : Result fictionet_core.addresses.Address) :
    Result (Bool × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (o, slot_back) ← icmp.Icmp.slot mem host.icmp
  match o with
  | none => ok (false, { host with icmp := slot_back none })
  | some place =>
    let (o1, place1) ← write place
    match o1 with
    | none => ok (false, { host with icmp := slot_back (some place1) })
    | some len =>
      let a ← address
      let i1 ← icmp.Icmp.push mem (slot_back (some place1)) len a
      ok (true, { host with icmp := i1 })

private theorem made_emitted (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {write : Slice U8 → Result (Option Usize × Slice U8)} {address : Result fictionet_core.addresses.Address}
    {hop : fictionet_core.addresses.Address} {sent : Bool} {about : StackBoundary.Frame → Prop} (hopped : address = ok hop)
    (writes : ∀ place answer, write place = ok answer → answer.2.length = place.length ∧
      ∀ length, answer.1 = some length → length.val ≤ place.length ∧
        view.recheckBoth host.now ⟨addrOf hop, wire (answer.2.val.take length.val), 0⟩ =
          some ⟨addrOf hop, wire (answer.2.val.take length.val), 0⟩ ∧
        about ⟨addrOf hop, wire (answer.2.val.take length.val), 0⟩)
    (run : emitted mem host write address = ok (sent, after)) :
    IpAdmissionMade mem view about host after := by
  have frameOnly : after = { host with icmp := after.icmp } := by
    unfold emitted at run
    obtain ⟨⟨place, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases place with
    | none => rw [← (Library.ok_pair_inj run).2]
    | some place =>
      obtain ⟨⟨length, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases length with
      | none => rw [← (Library.ok_pair_inj run).2]
      | some length =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        rw [← (Library.ok_pair_inj run).2]
  refine ⟨by rw [frameOnly]; exact reads.ring after.icmp, by rw [frameOnly],
    fun countBound frames owed => ?_⟩
  unfold emitted at run
  by_cases free : host.icmp.len.val < host.icmp.count.val
  swap
  · have full : host.icmp.len.val = host.icmp.count.val :=
      Nat.le_antisymm owed.len_le (Nat.le_of_not_lt free)
    obtain ⟨back, slotted, same⟩ := slot_full mem host.icmp frames owed countBound full
    rw [slotted, bind_ok] at run
    obtain rfl := (Library.ok_pair_inj run).2
    exact ⟨by rw [same], .inl (by rw [same]; exact owed)⟩
  obtain ⟨place, back, slot⟩ := slot_push mem laws host.icmp frames owed countBound free
  rw [slot.run, bind_ok] at run
  obtain ⟨⟨length, place1⟩, wrote, run⟩ := Library.bind_ok_inv run
  obtain ⟨size, good⟩ := writes place _ wrote
  have back1 := slot.write_back place1 (size.trans slot.slot_length)
  cases length with
  | none =>
    obtain rfl := (Library.ok_pair_inj run).2
    exact ⟨back1.count_eq, .inl back1.owes⟩
  | some length =>
    obtain ⟨fits, kept⟩ := good length rfl
    obtain ⟨_, named, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj (hopped.symm.trans named)
    obtain ⟨pushed, push⟩ := back1.push length hop (fits.trans (Nat.le_of_eq slot.slot_length))
    obtain ⟨_, ran, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj (push.run.symm.trans ran)
    obtain rfl := (Library.ok_pair_inj run).2
    exact ⟨push.count_eq, .inr ⟨_, push.owes, kept⟩⟩

/-- The check keeps an IGMP message to a group, from an address the host sends from or the
unspecified one. -/
private theorem recheck_igmp {clock : U64} {bytes : List UInt8} {kind : Igmp2Kind}
    {source target group : U32} {datagram : Ipv4Datagram}
    (read : IpLayerMulticast.IgmpPacketRead kind source target group bytes datagram)
    (clean : Clean4 bytes) (admitted : source = 0#u32 ∨ view.sends4 source = true)
    (toGroup : target.val / 268435456 = 14) :
    view.recheckBoth clock ⟨natBytes 4 target.val, bytes, 0⟩ = some ⟨natBytes 4 target.val, bytes, 0⟩ ∧
      Datagram4Of 2 source target ⟨natBytes 4 target.val, bytes, 0⟩ := by
  obtain ⟨sound, src', dst', _, proto'⟩ := encoded4_reads read.encodes
  have source' : wireSource4 bytes = source :=
    src'.trans (UScalar.eq_of_val_eq (congrArg BitVec.toNat read.source))
  have target' : wireDestination4 bytes = target :=
    dst'.trans (UScalar.eq_of_val_eq (congrArg BitVec.toNat read.destination))
  have first : view.recheckBoth clock ⟨natBytes 4 target.val, bytes, 0⟩ =
      view.recheck4 clock ⟨natBytes 4 target.val, bytes, 0⟩ := ite_eq_left (length_natBytes 4 _)
  have admits : view.admits4 bytes := by
    rcases admitted with none_ | sends
    · exact .inl ⟨source'.trans none_, proto'.trans read.protocol⟩
    · exact .inr (by rw [source']; exact sends)
  have kept : view.recheck4 clock ⟨natBytes 4 target.val, bytes, 0⟩ =
      (view.hop4 clock bytes).map fun next => ⟨natBytes 4 next.val, bytes, 0⟩ :=
    ite_eq_left ⟨sound, clean, admits⟩
  have direct : view.hop4 clock bytes = some target := by
    rw [IpAdmissionView.hop4, target', IpAdmissionView.nextHop4, hop4WithStatic]
    split
    · rfl
    refine ite_eq_left ?_
    rw [direct4, (IpLayerV4.multicast4_natBytes target).mpr toGroup, Bool.or_true, Bool.true_or]
  refine ⟨?_, proto'.trans read.protocol, source', target'⟩
  rw [first, kept, direct]
  rfl

/-- The source of an IGMP message: the first address, or the unspecified one. -/
private theorem igmp_source (reads : IpAdmissionReads mem host view) {source : U32}
    (run : (if host.v4_len > 0#usize then do
        let s ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4
        let c ← Slice.index_usize s 0#usize
        ok c.address
      else ok 0#u32) = ok source) : source = 0#u32 ∨ view.holds4 source = true := by
  split at run
  · rename_i some_
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, found, run⟩ := Library.bind_ok_inv run
    rw [← Library.ok_inj run]
    exact .inr (reads.holds4_of_place read some_ found)
  · exact .inl (Library.ok_inj run).symm

/-- What the IGMP writer leaves in a place: a message the check keeps. -/
private theorem igmp_kept {clock : U64} {source group : U32} {kind : igmp.Kind}
    (notQuery : kind ≠ .Query) (admitted : source = 0#u32 ∨ view.holds4 source = true)
    (toGroup : igmpReportableGroup group.bv →
      (IpLayerMulticast.igmpTo kind group).val / 268435456 = 14)
    (place : Slice U8) (answer : Option Usize × Slice U8)
    (wrote : multicast.write_igmp_packet source kind group place = ok answer) :
    answer.2.length = place.length ∧ ∀ length, answer.1 = some length → length.val ≤ place.length ∧
      let frame : StackBoundary.Frame := ⟨natBytes 4 (IpLayerMulticast.igmpTo kind group).val,
        wire (answer.2.val.take length.val), 0⟩
      view.recheckBoth clock frame = some frame ∧
        ∃ source, (source = 0#u32 ∨ view.holds4 source = true) ∧
          Datagram4Of 2 source (IpLayerMulticast.igmpTo kind group) frame := by
  obtain ⟨⟨found, written⟩, ran, post⟩ :=
    IpLayerMulticast.write_igmp_packet_spec source kind notQuery group place
  obtain rfl := Library.ok_inj (ran.symm.trans wrote)
  cases found with
  | none => exact ⟨by rw [post.1], fun _ h => nomatch h⟩
  | some length =>
    obtain ⟨reportable, room, size, packet⟩ := post
    refine ⟨packet.length_eq, fun other same => ?_⟩
    obtain rfl := Option.some.inj same
    obtain ⟨_, read⟩ := IpLayerMulticast.igmpPacket_read kind notQuery source
      (IpLayerMulticast.igmpTo kind group) group
    have octets : wire (written.val.take length.val) = igmpPacket (IpLayerMulticast.igmpKindOf kind)
        source (IpLayerMulticast.igmpTo kind group) group := by
      have front := packet.front
      rwa [IpLayerMulticast.igmpPacket_length, ← size] at front
    dsimp only
    rw [octets]
    have made := recheck_igmp (view := view) (clock := clock) read
      (IpLayerMulticast.igmpPacket_clean _ _ _ _) (admitted.imp id IpAdmissionView.sends4_of_held)
      (toGroup reportable)
    exact ⟨by omega, made.1, source, admitted, made.2⟩

/-- An IGMPv2 Report. -/
theorem made_igmp_report (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {group : U32} {sent : Bool} (run : Host.emit_igmp_report mem host group = ok (sent, after)) :
    IpAdmissionMade mem view (fun frame => ∃ source, (source = 0#u32 ∨ view.holds4 source = true) ∧
      Datagram4Of 2 source group frame) host after := by
  unfold Host.emit_igmp_report at run
  obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
  refine made_emitted laws reads (write := multicast.write_igmp_packet source .V2Report group)
    (addrOf_v4 group).1 ?_ run
  rw [(addrOf_v4 group).2]
  exact igmp_kept (by simp) (igmp_source reads picked) (·.1)

/-- An IGMPv2 Leave Group. -/
theorem made_igmp_leave (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {group : U32} {sent : Bool} (run : Host.emit_igmp_leave mem host group = ok (sent, after)) :
    IpAdmissionMade mem view (fun frame => ∃ source, (source = 0#u32 ∨ view.holds4 source = true) ∧
      Datagram4Of 2 source igmp.ALL_ROUTERS frame) host after := by
  unfold Host.emit_igmp_leave at run
  obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
  refine made_emitted laws reads (write := multicast.write_igmp_packet source .Leave group)
    (addrOf_v4 igmp.ALL_ROUTERS).1 ?_ run
  rw [(addrOf_v4 igmp.ALL_ROUTERS).2]
  exact igmp_kept (by simp) (igmp_source reads picked) fun _ => by
    show igmp.ALL_ROUTERS.val / 268435456 = 14
    unfold igmp.ALL_ROUTERS; decide

private theorem mld_source (reads : IpAdmissionReads mem host view) {slice : Slice Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok slice) {source : U128} :
    ∀ (fuel : Nat) (cursor : Usize), host.v6_len.val - cursor.val ≤ fuel →
      Host.mld_report_source_loop host.v6_len slice cursor = ok source →
      source = 0#u128 ∨ view.holds6 source = true := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cursor enough run
    rw [Host.mld_report_source_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨_, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · rw [← Library.ok_inj run]
        exact .inr (reads.holds6_of_place read active found)
      · obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        have less : host.v6_len.val - next.val < host.v6_len.val - cursor.val := by
          have below : cursor.val < host.v6_len.val := active
          have sum := UScalar.add_equiv cursor 1#usize
          rw [stepped] at sum
          have one : (1#usize : Usize).val = 1 := rfl
          have := sum.2.1
          omega
        exact ih _ (Nat.lt_of_lt_of_le less enough) next (Nat.le_refl _) run
    · exact .inl (Library.ok_inj run).symm

/-- An MLDv2 Report, for a join or a leave. -/
theorem made_mld_report (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {group : U128} {join : Bool} {sent : Bool}
    (run : Host.emit_mld_report mem host group join = ok (sent, after)) :
    IpAdmissionMade mem view (fun frame => ∃ source kind,
      (source = 0#u128 ∨ view.holds6 source = true) ∧ frame.bytes = mldPacket kind source group)
      host after := by
  unfold Host.emit_mld_report at run
  obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
  have admitted : source = 0#u128 ∨ view.holds6 source = true := by
    unfold Host.mld_report_source at picked
    obtain ⟨_, read, picked⟩ := Library.bind_ok_inv picked
    exact mld_source reads read _ 0#usize (Nat.le_refl _) picked
  obtain ⟨record, _, run⟩ := Library.bind_ok_inv run
  refine made_emitted laws reads (write := multicast.write_mld_report_packet source group record)
    (addrOf_v6 mld.ALL_MLDV2_ROUTERS).1 (fun place answer wrote => ?_) run
  obtain ⟨⟨found, written⟩, ran, post⟩ :=
    IpLayerMulticast.write_mld_report_packet_spec source group record place
  obtain rfl := Library.ok_inj (ran.symm.trans wrote)
  cases found with
  | none => exact ⟨by rw [post.1], fun _ h => nomatch h⟩
  | some length =>
    obtain ⟨_, _, room, size, packet⟩ := post
    refine ⟨packet.length_eq, fun other same => ?_⟩
    obtain rfl := Option.some.inj same
    obtain ⟨_, read⟩ := IpLayerMulticast.mldPacket_read ⟨fun _ => false, fun _ => false, fun _ => 0⟩
      record source group
    have octets : wire (written.val.take length.val) =
        mldPacket (IpLayerMulticast.mldRecordTypeOf record) source group := by
      have front := packet.front
      rwa [IpLayerMulticast.mldPacket_length, ← size] at front
    dsimp only
    rw [octets, (addrOf_v6 mld.ALL_MLDV2_ROUTERS).2]
    refine ⟨by omega, ?_, source, _, admitted, rfl⟩
    have meaning := (Ipv6Encodes.fields read.encodes).meaning
    have src := read.source
    have dst := read.destination
    generalize mldPacket _ source group = bytes at meaning ⊢
    unfold ipv6Meaning at meaning
    split at meaning
    swap
    · cases meaning
    rename_i shape
    split at meaning
    swap
    · cases meaning
    cases meaning
    have source' : wireSource6 bytes = source := UScalar.eq_of_val_eq (congrArg BitVec.toNat src)
    have group' : wireDestination6 bytes = mld.ALL_MLDV2_ROUTERS :=
      UScalar.eq_of_val_eq (congrArg BitVec.toNat (dst.trans IpLayerMulticast.mld_all_routers_bv.symm))
    have second : view.recheckBoth host.now ⟨natBytes 16 mld.ALL_MLDV2_ROUTERS.val, bytes, 0⟩ =
        view.recheck6 host.now ⟨natBytes 16 mld.ALL_MLDV2_ROUTERS.val, bytes, 0⟩ :=
      ite_eq_right (by rw [length_natBytes]; decide)
    have admits : view.admits6 bytes := by
      rcases admitted with none_ | sends
      · exact .inl ⟨source'.trans none_, group'⟩
      · exact .inr (by rw [source']; exact IpAdmissionView.sends6_of_held sends)
    have kept : view.recheck6 host.now ⟨natBytes 16 mld.ALL_MLDV2_ROUTERS.val, bytes, 0⟩ =
        (view.hop6 host.now bytes).map fun next => ⟨natBytes 16 next.val, bytes, 0⟩ :=
      ite_eq_left ⟨shape.1, shape.2.2, admits⟩
    have direct : view.hop6 host.now bytes = some mld.ALL_MLDV2_ROUTERS := by
      rw [IpAdmissionView.hop6, group', hop6Of]
      exact ite_eq_left (.inl (by unfold mld.ALL_MLDV2_ROUTERS; decide))
    rw [second, kept, direct]
    rfl

#print axioms made_igmp_report
#print axioms made_igmp_leave
#print axioms made_mld_report

end StackGlue.Poll
