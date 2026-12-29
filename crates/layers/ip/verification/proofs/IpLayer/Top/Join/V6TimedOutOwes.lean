import IpLayer.Lemmas.SettleDrops
import CoreProofs.Lemmas.CountedLength
import FictionetLayerIp.Groups.v6_timed_out
import IpLayer.Lemmas.Build
import IpLayer.Lemmas.Host.NextHop6Family
import IpLayer.Lemmas.Queue.Rehop
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Lemmas.WireMut
import IpLayer.Top.HeaderSizes
import Ipv6Write

/-! # An ended IPv6 reassembly leaves only IPv6 messages owed

`v6::timed_out` (`crates/layers/ip/src/v6.rs`) may discard oversized IPv6 heads and append an ICMPv6 message. It preserves
a prefix of non-IPv6 messages and leaves only IPv6 messages behind it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The queue `after` owes `frames` and then only packets of IP version 6. -/
def OwesThenSix (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (after : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (frames : List StackBoundary.Frame) : Prop :=
  ∃ more, Owes mem after (frames ++ more) ∧ ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {frames : List StackBoundary.Frame}

theorem OwesThenSix.same {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : Owes mem q frames) :
    OwesThenSix mem q frames :=
  ⟨[], by rwa [List.append_nil], fun _ no => nomatch no⟩

/-- Dropping only IPv6 heads preserves the non-IPv6 prefix. -/
theorem OwesThenSix.after_drop {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {more gone left : List StackBoundary.Frame} (parts : frames ++ more = gone ++ left)
    (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6) (six : ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6)
    (goneSix : ∀ f ∈ gone, byteAt f.bytes 0 / 16 = 6) (owes : Owes mem q left) :
    OwesThenSix mem q frames := by
  cases frames with
  | nil => exact ⟨_, owes,
      fun f here => six f (by rw [← List.nil_append more, parts]; exact List.mem_append_right _ here)⟩
  | cons f tail =>
    cases gone with
    | nil => exact ⟨more, by rwa [parts], six⟩
    | cons g => cases (List.cons.inj parts).1; exact absurd (goneSix f List.mem_cons_self) (four f List.mem_cons_self)

/-- A header written for an ICMPv6 message without a traffic class. -/
private theorem written_six {out after : Slice U8} {header : fictionet_proto_ip.ipv6.Outgoing}
    (plain : header.traffic_class.val = 0) (kind : header.next_header.val = 58)
    (ran : fictionet_proto_ip.ipv6.write out header = ok (true, after)) :
    40 ≤ after.length ∧ out.length ≤ 65575 ∧ v6Version (wire after.val) = 6 ∧ v6TrafficClass (wire after.val) = 0 ∧
      v6NextHeader (wire after.val) = 58 := by
  by_cases fits : 40 ≤ out.length ∧ out.length - 40 ≤ 65535 ∧ header.flow_label.val < 2 ^ 20
  · obtain ⟨_, run, _, length, whole⟩ := ok_of_spec (Ipv6Write.ipv6_write_ok out header fits.1 fits.2.1 fits.2.2)
    cases Result.ok_injective (ran.symm.trans run)
    dsimp only at length whole
    have flow := fits.2.2
    refine ⟨length ▸ fits.1, by omega, ?_, ?_, ?_⟩ <;>
      simp [whole, Wire.beBytes, Wire.byte_val, v6Version, v6TrafficClass, v6NextHeader, be16, beNat, List.range_succ,
        byteAt, wire, plain, kind] <;>
      omega
  · obtain ⟨_, run, no⟩ := ok_of_spec (Ipv6Write.ipv6_write_false out header fits)
    cases Result.ok_injective (ran.symm.trans run)
    cases no

/-- What `Icmp::slot` lends: nothing, or a place whose write-back leaves the queue as it was
until it is pushed. -/
private theorem slot_lent (laws : MemLaws mem) {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : Owes mem q frames)
    (small : q.count.val + q.count.val ≤ Usize.max) {place back} (ran : icmp.Icmp.slot mem q = ok (place, back)) :
    (place = none ∧ back none = q) ∨ ∃ lent, place = some lent ∧ SlotPushPost mem q frames lent back := by
  rcases Nat.lt_or_ge q.len.val q.count.val with room | full
  · obtain ⟨lent, _, post⟩ := slot_push mem laws q frames owes small room
    cases Result.ok_injective (ran.symm.trans post.run)
    exact .inr ⟨lent, rfl, post⟩
  · obtain ⟨_, run, same⟩ := slot_full mem q frames owes small (Nat.le_antisymm owes.len_le full)
    cases Result.ok_injective (ran.symm.trans run)
    exact .inl ⟨rfl, same none⟩

/-- A message and its next fragment are of one IP version. -/
private theorem fragment_version (m : OwedMessage) (cut : m.Fragmented) :
    v6Version m.fragment.bytes = v6Version m.toFrame.bytes := by
  rcases cut.datagram with ⟨four, whole, -⟩ | ⟨six, version, -⟩
  · simp only [OwedMessage.fragment, four, ↓reduceIte, v6Version, (OwedMessage.fragment4_octets ..).1]
    exact whole.2.1.symm
  · simp only [OwedMessage.fragment, six, Nat.reduceEqDiff, ↓reduceIte, v6Version, (OwedMessage.fragment6_octets ..).1]
    exact version.symm

/-- The message pushed after its header was written leaves in IPv6 packets. -/
private theorem push_six {q after : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {lent part out written : Slice U8} {back rest}
    {length piece : Usize} {identification : U32} {header : fictionet_proto_ip.ipv6.Outgoing}
    {octets : Array U8 16#usize}
    (post : SlotPushPost mem q frames lent back) (few : 48 + piece.val ≤ length.val)
    (short : ¬ length > lent.len) (cut : SliceToMut lent length.val part rest) (plain : header.traffic_class.val = 0)
    (kind : header.next_header.val = 58) (all : out.length = length.val) (write : fictionet_proto_ip.ipv6.write out header = ok (true, written))
    (blocks : piece.val % 8 = 0)
    (push : icmp.Icmp.push_fragmented mem (back (some (rest written))) length (.V6 octets) piece identification = ok after) :
    OwesThenSix mem after frames := by
  have long : 40 < length.val := by omega
  have whole : (rest written).length = q.size.val := by
    rw [← post.slot_length, Slice.length, cut.back_eq, List.length_setSlice!]
  have wrote := post.write_back _ whole
  have room : length.val ≤ q.size.val := by rw [← post.slot_length]; scalar_tac
  obtain ⟨start, most, version, class_, next⟩ := written_six plain kind write
  let m := IpLayerQueue.written (rest written) length (.V6 octets) piece identification
  have front (i : Nat) (inside : i < 40) : byteAt m.bytes i = byteAt (wire written.val) i := by
    have fits : 40 < lent.val.length := by scalar_tac
    simp only [m, IpLayerQueue.written, byteAt, wire, List.getElem?_map, cut.back_eq, List.setSlice!,
        Slice.length] at start ⊢
    grind
  have octets_ : m.bytes.length = length.val := by
    simp only [m, IpLayerQueue.written, wire, List.length_map, List.length_take]
    exact min_eq_left (room.trans whole.ge)
  have sixteen : m.nextHop.length = 16 := by simp [m, IpLayerQueue.written, addrOf, wire]
  have six : v6Version m.bytes = 6 := by rw [v6Version, front 0 (by omega)]; exact version
  have sound : m.Sound := by
    unfold OwedMessage.Sound
    split
    · have icmp : v6NextHeader m.toFrame.bytes = 58 := (front 6 (by omega)).trans next
      have six : byteAt m.toFrame.bytes 0 / 16 = 6 := six
      simp [Host.Whole.endsMessage, six, icmp]
    · exact {
        piece8 := blocks
        small := by show 8 + piece.val ≤ 65535; omega
        gone8 := rfl
        waiting := by simp only [OwedMessage.header, sixteen]; exact octets_ ▸ long
        most := by simp only [OwedMessage.longest, sixteen]; exact octets_.trans all.symm ▸ most
        datagram := .inr ⟨sixteen, six, by
          rw [v6TrafficClass, Witness.be16_eq, front 0 (by omega), front 1 (by omega), ← Witness.be16_eq]
          exact class_⟩ }
  obtain ⟨_, pushed⟩ := wrote.push_fragmented length _ piece identification room sound
  cases Result.ok_injective (push.symm.trans pushed.run)
  exact ⟨_, pushed.owes,
      fun f here => (OwedMessage.frames_same (read := (v6Version ·.bytes)) fragment_version sound f here).trans six⟩

local macro "pop" h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h; try simp only [Std.uncurry_apply_pair] at $h:ident))

local macro "pop" h:ident " with " fact:ident : tactic =>
  `(tactic| (obtain ⟨_, $fact, $h⟩ := Library.bind_ok_inv $h; try simp only [Std.uncurry_apply_pair] at $h:ident))

/-- The octets in whole blocks of eight are no more than all. -/
private theorem blocks_le {octets count whole : Usize} (divided : octets / 8#usize = ok count)
    (times : count * 8#usize = ok whole) : whole.val ≤ octets.val := by
  obtain ⟨_, run, value⟩ := ok_of_spec (Usize.div_spec octets (y := 8#usize) (by decide))
  cases Result.ok_injective (divided.symm.trans run)
  rw [Library.mul_val times, value]
  exact Nat.div_mul_le_self _ _

theorem v6_send_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ends : U128 × U128} {message : fictionet_proto_ip.icmp.Message} {data : Array (Slice U8) 3#usize}
    (owes : Owes mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.send mem host ends message data = ok after) :
    OwesThenSix mem after.icmp frames := by
  unfold v6.send at ran
  dsimp only at ran
  obtain ⟨_, sum₀, ran⟩ := Library.bind_ok_inv ran
  pop ran
  obtain ⟨_, sum₁, ran⟩ := Library.bind_ok_inv ran
  pop ran
  obtain ⟨_, sum₂, ran⟩ := Library.bind_ok_inv ran
  pop ran
  obtain ⟨length, sum₃, ran⟩ := Library.bind_ok_inv ran
  have long : 48 ≤ length.val := by
    rw [v6_header_eq] at sum₀
    have a := IpLayerBuild.usize_add_ok_val sum₀
    have b := IpLayerBuild.usize_add_ok_val sum₁
    have c := IpLayerBuild.usize_add_ok_val sum₂
    have d := IpLayerBuild.usize_add_ok_val sum₃
    scalar_tac
  obtain ⟨_, route, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Result.ok_injective ran; exact .same owes
  obtain ⟨⟨place, back⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rcases slot_lent laws owes small slot with ⟨rfl, same⟩ | ⟨lent, rfl, post⟩
  · cases Result.ok_injective ran; exact .same (same ▸ owes)
  dsimp only at ran
  split at ran
  · cases Result.ok_injective ran; exact .same (post.write_back _ post.slot_length).owes
  rename_i short
  obtain ⟨_, rest, window, cut⟩ := slice_to_mut_ok lent { «end» := length } (by scalar_tac)
  rw [window, bind_ok] at ran
  simp only [Std.uncurry_apply_pair] at ran
  have whole (s : Slice U8) : (rest s).length = host.icmp.size.val := by
    rw [← post.slot_length, Slice.length, cut.back_eq, List.length_setSlice!]
  have kept (s : Slice U8) : OwesThenSix mem (back (some (rest s))) frames := .same (post.write_back _ (whole s)).owes
  -- The three parts of the data, then the ICMP message; each window gives back a slice of the same length.
  pop ran; pop ran with first; pop ran
  pop ran; pop ran; pop ran with second; pop ran
  pop ran; pop ran with third; pop ran
  pop ran with fourth
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · split at ran
    · pop ran with fifth; pop ran
      obtain ⟨⟨done, written⟩, write, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      split at ran
      · rename_i yes
        subst yes
        obtain ⟨_, rfl⟩ := IpLayerHost.next_hop6_at_family _ _ _ _ _ route
        have all (s : Slice U8) := ((Counted.len_index_mut_range_from fifth).2 s).trans <|
          ((Counted.len_index_mut_range_from fourth).2 _).trans <| ((Counted.len_index_mut_range_from third).2 _).trans <|
          ((Counted.len_index_mut_range second).2.2 _).trans <| ((Counted.len_index_mut_range first).2.2 _).trans cut.length_eq
        have kind := congrArg UScalar.val IpEffect.v6_ICMP6_eq
        pop ran; pop ran; pop ran with payload
        split at ran
        · rename_i over
          pop ran with less; pop ran with count
          obtain ⟨piece, times, ran⟩ := Library.bind_ok_inv ran
          pop ran
          obtain ⟨_, push, ran⟩ := Library.bind_ok_inv ran
          cases Result.ok_injective ran
          have few : 48 + piece.val ≤ length.val := by
            have a := Library.sub_val payload
            have b := Library.sub_val less
            have c := blocks_le count times
            rw [v6_header_eq] at a
            scalar_tac
          exact push_six post few short cut rfl kind (all _) write (by rw [Library.mul_val times]; exact Nat.mul_mod_left _ _) push
        · obtain ⟨_, push, ran⟩ := Library.bind_ok_inv ran
          cases Result.ok_injective ran
          exact push_six (piece := 0#usize) (identification := 0#u32) post long short cut rfl kind (all _) write rfl push
      · cases Result.ok_injective ran; exact kept _
    · cases Result.ok_injective ran; exact kept _
  · cases Result.ok_injective ran; exact kept _

/-- Every host that `run` returns owes `frames` and then only IPv6 packets. -/
private def Leaves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (frames : List StackBoundary.Frame)
    (run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) : Prop :=
  ∀ after, run = ok after → OwesThenSix mem after.icmp frames

private theorem Leaves.returned {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (owes : OwesThenSix mem host.icmp frames) :
    Leaves mem frames (ok host) := fun _ ran => Result.ok_injective ran ▸ owes

private theorem Leaves.step {α : Type} {first : Result α} {next : α → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (each : ∀ a, Leaves mem frames (next a)) : Leaves mem frames (Std.bind first next) := fun _ ran =>
  let ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  each _ _ ran

private theorem Leaves.branch {c : Prop} [Decidable c] {a b : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (yes : Leaves mem frames a) (no : Leaves mem frames b) : Leaves mem frames (if c then a else b) := by
  split <;> assumption

private theorem Leaves.pair {α β : Type} {x : α × β} {next : α → β → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (each : ∀ a b, Leaves mem frames (next a b)) : Leaves mem frames (Std.uncurry next x) := each _ _

private theorem Leaves.of {run : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (each : ∀ after, run = ok after → OwesThenSix mem after.icmp frames) : Leaves mem frames run := each

private theorem Leaves.room (laws : MemLaws mem) {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {now : U64} {next : Bool × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (owes : OwesThenSix mem host.icmp frames)
    (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6) (payload : host.payload_max.2.val ≤ 65535)
    (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (each : ∀ room settled, OwesThenSix mem settled.icmp frames →
      settled.icmp.count.val + settled.icmp.count.val ≤ Usize.max → Leaves mem frames (next (room, settled))) :
    Leaves mem frames (Std.bind (Host.room_for_error mem host now) next) := by
  intro after ran
  obtain ⟨⟨room, settled⟩, checked, ran⟩ := Library.bind_ok_inv ran
  unfold Host.room_for_error at checked
  obtain ⟨host', settledRun, checked⟩ := Library.bind_ok_inv checked
  cases (Library.ok_pair_inj checked).2
  split at settledRun
  · obtain ⟨more, oldOwes, six⟩ := owes
    obtain ⟨gone, left, parts, goneSix, newOwes, count⟩ :=
      IpLayerFrontFitting.settle_owed_drops_six laws payload oldOwes settledRun
    exact each room settled (.after_drop parts four six goneSix newOwes) (count.symm ▸ small) after ran
  · cases Library.ok_inj settledRun
    exact each room host owes small after ran

private theorem v6_send_owes_first (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ends : U128 × U128} {message : fictionet_proto_ip.icmp.Message} {data : Array (Slice U8) 3#usize}
    (owes : OwesThenSix mem host.icmp frames) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.send mem host ends message data = ok after) :
    OwesThenSix mem after.icmp frames := by
  obtain ⟨more, oldOwes, six⟩ := owes
  obtain ⟨added, newOwes, addedSix⟩ := v6_send_owes laws oldOwes small ran
  exact ⟨more ++ added, by rwa [← List.append_assoc],
    fun f here => (List.mem_append.mp here).elim (six f) (addedSix f)⟩

local macro "each_leaves" step:tacticSeq "closing" done:term : tactic =>
  `(tactic| repeat' first
    | with_reducible exact .returned (by assumption)
    | with_reducible exact $done
    | ($step)
    | with_reducible apply Leaves.branch
    | (with_reducible apply Leaves.pair; intro _ _)
    | split)

theorem v6_report_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {invoking : Array (Slice U8) 3#usize} {report : v6.Report6}
    (owes : OwesThenSix mem host.icmp frames) (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6)
    (payload : host.payload_max.2.val ≤ 65535) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.report mem host now cast invoking report = ok after) : OwesThenSix mem after.icmp frames := by
  suffices all : Leaves mem frames (v6.report mem host now cast invoking report) from all _ ran
  clear ran
  unfold v6.report
  dsimp only
  each_leaves
    (first
     | (with_reducible apply Leaves.room laws owes four payload small
        intro _ _ _ _
        simp only [Std.uncurry_apply_pair])
     | (with_reducible apply Leaves.step; intro _))
    closing (.of fun _ => v6_send_owes_first laws (by assumption) (by assumption))

/-- **An ended IPv6 reassembly.** -/
theorem v6_timed_out_owes (laws : MemLaws mem) {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : Usize} {now : U64}
    (owes : OwesThenSix mem host.icmp frames) (four : ∀ f ∈ frames, byteAt f.bytes 0 / 16 ≠ 6)
    (payload : host.payload_max.2.val ≤ 65535) (small : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (ran : v6.timed_out mem host gathered at_ now = ok after) : OwesThenSix mem after.icmp frames := by
  suffices all : Leaves mem frames (v6.timed_out mem host gathered at_ now) from all _ ran
  clear ran
  unfold v6.timed_out
  dsimp only
  each_leaves (with_reducible apply Leaves.step; intro _) closing (.of fun _ => v6_report_owes laws owes four payload small)

#print axioms v6_timed_out_owes

end IpLayerTop
