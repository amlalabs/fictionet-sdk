import StackProofs.Top.Glue.PollNativeIpAdmissionWire
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken4
import StackProofs.Top.Glue.PollNativeIpAdmissionTaken6
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Multicast.WriteIgmpReportPacket
import IpLayer.Top.Multicast.WriteMldReportPacket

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

/-- The check keeps an IGMP message of eight octets to a group, from an address the host
sends from or the unspecified one. -/
private theorem recheck_igmp {clock : U64} {bytes : List UInt8} {datagram : Ipv4Datagram}
    {source group : U32} (encodes : Ipv4Encodes datagram bytes) (long : bytes.length = 28)
    (src : datagram.header.src = source.bv) (dst : datagram.header.dst = group.bv)
    (protocol : datagram.header.protocol.toNat = igmpProtocol) (body : datagram.payload.length = 8)
    (admitted : source = 0#u32 ∨ view.sends4 source = true) (toGroup : group.val / 268435456 = 14) :
    view.recheckBoth clock ⟨natBytes 4 group.val, bytes, 0⟩ = some ⟨natBytes 4 group.val, bytes, 0⟩ ∧
      Datagram4Of 2 source group ⟨natBytes 4 group.val, bytes, 0⟩ := by
  have plain : datagram.header.ihl.toNat = 5 := by
    have fields := encodes.fields
    obtain ⟨_, _, ihl, _, _⟩ := FictionetSpec.Ip.Witness.valid_trusted fields.valid
    have total := fields.length_eq
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := FictionetSpec.Ip.Witness.meaning_parts fields.meaning
    have size : v4TotalLength bytes - v4HeaderLen bytes = 8 := by
      change (slice bytes (v4HeaderLen bytes) (v4TotalLength bytes - v4HeaderLen bytes)).length = 8 at body
      unfold slice at body
      rw [List.length_take, List.length_drop] at body
      omega
    have five : v4Ihl bytes = 5 := by unfold v4HeaderLen at size; omega
    change (BitVec.ofNat 4 (v4Ihl bytes)).toNat = 5
    rw [five]; rfl
  obtain ⟨sound, clean, src', dst', _, proto'⟩ := encoded4_reads encodes plain
  have source' : wireSource4 bytes = source := src'.trans (UScalar.eq_of_val_eq (congrArg BitVec.toNat src))
  have group' : wireDestination4 bytes = group := dst'.trans (UScalar.eq_of_val_eq (congrArg BitVec.toNat dst))
  have first : view.recheckBoth clock ⟨natBytes 4 group.val, bytes, 0⟩ =
      view.recheck4 clock ⟨natBytes 4 group.val, bytes, 0⟩ := ite_eq_left (length_natBytes 4 _)
  have admits : view.admits4 bytes := by
    rcases admitted with none_ | sends
    · exact .inl ⟨source'.trans none_, proto'.trans protocol⟩
    · exact .inr (by rw [source']; exact sends)
  have kept : view.recheck4 clock ⟨natBytes 4 group.val, bytes, 0⟩ =
      (view.hop4 clock bytes).map fun next => ⟨natBytes 4 next.val, bytes, 0⟩ :=
    ite_eq_left ⟨sound, clean, admits⟩
  have direct : view.hop4 clock bytes = some group := by
    rw [IpAdmissionView.hop4, group', IpAdmissionView.nextHop4, hop4WithStatic]
    split
    · rfl
    refine ite_eq_left ?_
    rw [direct4, (IpLayerV4.multicast4_natBytes group).mpr toGroup, Bool.or_true, Bool.true_or]
  refine ⟨?_, proto'.trans protocol, source', group'⟩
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

private theorem taken_length {place : Slice U8} {length : Usize} (fits : length.val ≤ place.length) :
    (wire (place.val.take length.val)).length = length.val := by
  rw [wire_length, List.length_take]
  exact Nat.min_eq_left fits

/-- An IGMPv2 Report. -/
theorem made_igmp_report (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {group : U32} {sent : Bool} (run : Host.emit_igmp_report mem host group = ok (sent, after)) :
    IpAdmissionMade mem view (fun frame => ∃ source, (source = 0#u32 ∨ view.holds4 source = true) ∧
      Datagram4Of 2 source group frame) host after := by
  unfold Host.emit_igmp_report at run
  obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
  have admitted := igmp_source reads picked
  refine made_emitted laws reads (write := multicast.write_igmp_report_packet source group)
    (addrOf_v4 group).1 (fun place answer wrote => ?_) run
  obtain ⟨found, ran, post⟩ := IpLayerMulticast.write_igmp_report_packet_rfc source group place
  obtain rfl := Library.ok_inj (ran.symm.trans wrote)
  cases some_ : found.1 with
  | none => rw [some_] at post; exact ⟨by rw [post.1], fun _ h => nomatch h⟩
  | some length =>
    rw [some_] at post
    obtain ⟨reportable, n28, fits, size, datagram, encodes, src, report, _⟩ := post
    obtain ⟨_, dst, _, protocol, message⟩ := report
    refine ⟨size, fun other same => ?_⟩
    obtain rfl := Option.some.inj same
    refine ⟨fits, ?_⟩
    rw [(addrOf_v4 group).2]
    have made := recheck_igmp (view := view) (clock := host.now) encodes
      ((taken_length (by rw [size]; exact fits)).trans n28) src dst protocol message.1
      (admitted.imp id IpAdmissionView.sends4_of_held) reportable.1
    exact ⟨made.1, source, admitted, made.2⟩

/-- An IGMPv2 Leave Group. -/
theorem made_igmp_leave (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {group : U32} {sent : Bool} (run : Host.emit_igmp_leave mem host group = ok (sent, after)) :
    IpAdmissionMade mem view (fun frame => ∃ source, (source = 0#u32 ∨ view.holds4 source = true) ∧
      Datagram4Of 2 source igmp.ALL_ROUTERS frame) host after := by
  unfold Host.emit_igmp_leave at run
  obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
  have admitted := igmp_source reads picked
  refine made_emitted laws reads (write := multicast.write_igmp_leave_packet source group)
    (addrOf_v4 igmp.ALL_ROUTERS).1 (fun place answer wrote => ?_) run
  obtain ⟨found, ran, post⟩ := IpLayerMulticast.write_igmp_leave_packet_rfc source group place
  obtain rfl := Library.ok_inj (ran.symm.trans wrote)
  cases some_ : found.1 with
  | none => rw [some_] at post; exact ⟨by rw [post.1], fun _ h => nomatch h⟩
  | some length =>
    rw [some_] at post
    obtain ⟨_, n28, fits, size, datagram, encodes, src, leave⟩ := post
    obtain ⟨_, dst, _, protocol, message⟩ := leave
    refine ⟨size, fun other same => ?_⟩
    obtain rfl := Option.some.inj same
    refine ⟨fits, ?_⟩
    rw [(addrOf_v4 igmp.ALL_ROUTERS).2]
    have made := recheck_igmp (view := view) (clock := host.now) encodes
      ((taken_length (by rw [size]; exact fits)).trans n28) src
      (dst.trans IpLayerMulticast.igmp_all_routers_bv.symm) protocol message.1
      (admitted.imp id IpAdmissionView.sends4_of_held) (by unfold igmp.ALL_ROUTERS; decide)
    exact ⟨made.1, source, admitted, made.2⟩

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
    IpAdmissionMade mem view (fun frame => ∃ source, (source = 0#u128 ∨ view.holds6 source = true) ∧
      Control6Of source mld.ALL_MLDV2_ROUTERS frame) host after := by
  unfold Host.emit_mld_report at run
  obtain ⟨source, picked, run⟩ := Library.bind_ok_inv run
  have admitted : source = 0#u128 ∨ view.holds6 source = true := by
    unfold Host.mld_report_source at picked
    obtain ⟨_, read, picked⟩ := Library.bind_ok_inv picked
    exact mld_source reads read _ 0#usize (Nat.le_refl _) picked
  obtain ⟨record, _, run⟩ := Library.bind_ok_inv run
  refine made_emitted laws reads (write := multicast.write_mld_report_packet source group record)
    (addrOf_v6 mld.ALL_MLDV2_ROUTERS).1 (fun place answer wrote => ?_) run
  obtain ⟨found, ran, post⟩ := IpLayerMulticast.write_mld_report_packet_rfc
    ⟨fun _ => false, fun _ => false, fun _ => 0⟩ source group record place
  obtain rfl := Library.ok_inj (ran.symm.trans wrote)
  cases some_ : found.1 with
  | none => rw [some_] at post; exact ⟨by rw [post.1], fun _ h => nomatch h⟩
  | some length =>
    rw [some_] at post
    obtain ⟨_, _, n68, fits, size, packet, encodes, src, dst, _, header, _⟩ := post
    refine ⟨size, fun other same => ?_⟩
    obtain rfl := Option.some.inj same
    refine ⟨fits, ?_⟩
    rw [(addrOf_v6 mld.ALL_MLDV2_ROUTERS).2]
    have fields := Ipv6Encodes.fields encodes
    have meaning := fields.meaning
    unfold ipv6Meaning at meaning
    split at meaning
    swap
    · cases meaning
    rename_i shape
    split at meaning
    swap
    · cases meaning
    cases meaning
    have source' : wireSource6 (wire (found.2.val.take length.val)) = source :=
      UScalar.eq_of_val_eq (congrArg BitVec.toNat src)
    have group' : wireDestination6 (wire (found.2.val.take length.val)) = mld.ALL_MLDV2_ROUTERS :=
      UScalar.eq_of_val_eq (congrArg BitVec.toNat (dst.trans IpLayerMulticast.mld_all_routers_bv.symm))
    have next : v6NextHeader (wire (found.2.val.take length.val)) = 58 := by
      have small : v6NextHeader (wire (found.2.val.take length.val)) < 2 ^ 8 :=
        FictionetSpec.Ip.Witness.byteAt_lt _ _
      rw [← Nat.mod_eq_of_lt small, ← BitVec.toNat_ofNat]
      exact header
    have whole : 40 ≤ (wire (found.2.val.take length.val)).length ∧
        v6Version (wire (found.2.val.take length.val)) = 6 := ⟨shape.1, shape.2.2⟩
    generalize wire (found.2.val.take length.val) = bytes at whole next source' group' ⊢
    have second : view.recheckBoth host.now ⟨natBytes 16 mld.ALL_MLDV2_ROUTERS.val, bytes, 0⟩ =
        view.recheck6 host.now ⟨natBytes 16 mld.ALL_MLDV2_ROUTERS.val, bytes, 0⟩ :=
      ite_eq_right (by rw [length_natBytes]; decide)
    have admits : view.admits6 bytes := by
      rcases admitted with none_ | sends
      · exact .inl ⟨source'.trans none_, group'⟩
      · exact .inr (by rw [source']; exact IpAdmissionView.sends6_of_held sends)
    have kept : view.recheck6 host.now ⟨natBytes 16 mld.ALL_MLDV2_ROUTERS.val, bytes, 0⟩ =
        (view.hop6 host.now bytes).map fun next => ⟨natBytes 16 next.val, bytes, 0⟩ :=
      ite_eq_left ⟨whole.1, whole.2, admits⟩
    have direct : view.hop6 host.now bytes = some mld.ALL_MLDV2_ROUTERS := by
      rw [IpAdmissionView.hop6, group', hop6Of]
      exact ite_eq_left (.inl (by unfold mld.ALL_MLDV2_ROUTERS; decide))
    refine ⟨?_, source, admitted, next, source', group'⟩
    rw [second, kept, direct]
    rfl

#print axioms made_igmp_report
#print axioms made_igmp_leave
#print axioms made_mld_report

end StackGlue.Poll
