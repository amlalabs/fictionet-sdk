import IpLayer.Lemmas.NativeReportRoom
import IpLayer.Effect.Constants
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc
import IpLayer.Lemmas.V4.Deliver.PathReport4Facts
import IpLayer.Lemmas.WireMut
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Top.Error4.TimeExceeded
import IpLayer.Top.Form.AdmissionView
import IpLayer.Top.Join.OwedSameLimit4

/-! # `v4::timed_out`, the Time Exceeded about an IPv4 reassembly

`timed_out4_run`: what it does on any host. The slot gives the first fragment, as it came, and its addresses; the host
decides whether an error is sent (`v4::may_report4`, `v4::is_icmp_error`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- The first fragment `z` of an IPv4 reassembly, from `source` to `destination`. -/
structure FirstPart4 (z : Zero) (source destination : U32) : Prop where
  trusted : V4HeaderTrusted z.invoking
  first : v4FragmentOffset z.invoking = 0
  more : v4MF z.invoking = true
  kept : destination4 z.header = destination4 z.invoking
  source_octets : source4 z.invoking = natBytes 4 source.val
  destination_octets : destination4 z.invoking = natBytes 4 destination.val
  remote : loopback4 (destination4 z.invoking) = false

private theorem word_of_octets {b : List UInt8} {at_ : Nat} {word : U32} (octets : slice b at_ 4 = natBytes 4 word.val) :
    word.val = be32 b at_ := by
  rw [← beNat_slice4, octets, beNat_natBytes]
  exact (Nat.mod_eq_of_lt (u32_lt word)).symm

theorem FirstPart4.source_val {z : Zero} {source destination : U32}
    (kept : FirstPart4 z source destination) : source.val = v4Src z.invoking := word_of_octets kept.source_octets

theorem FirstPart4.destination_val {z : Zero} {source destination : U32}
    (kept : FirstPart4 z source destination) : destination.val = v4Dst z.invoking :=
  word_of_octets kept.destination_octets

/-- The addresses as the rules read them from the fragment. -/
theorem FirstPart4.words {z : Zero} {source destination : U32}
    (kept : FirstPart4 z source destination) :
    IpLayerTop.wireSource4 z.invoking = source ∧ IpLayerTop.wireDestination4 z.invoking = destination := by
  constructor <;> apply UScalar.eq_of_val_eq
  · show (BitVec.ofNat 32 (v4Src z.invoking)).toNat = _
    rw [BitVec.toNat_ofNat, ← kept.source_val, Nat.mod_eq_of_lt (u32_lt source)]
  · show (BitVec.ofNat 32 (v4Dst z.invoking)).toNat = _
    rw [BitVec.toNat_ofNat, ← kept.destination_val, Nat.mod_eq_of_lt (u32_lt destination)]

/-- **`v4::timed_out`.** The slot `at_` holds the start of the first fragment `z`. A fragment that came by a link
multicast or broadcast gets no error. Any other one gets the Time Exceeded that quotes it, from the address
`source_for_error4` picks, when it was for an address of the host, its source is one host's, and it is no ICMP error. -/
theorem timed_out4_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (wf : ReasmWf mem r) {at_ : Usize}
    (below : at_.val < r.count.val) {slots : Slice reasm.Slot} {octets : Slice U8}
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok slots)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok octets)
    (inside : at_.val < slots.val.length) (gathering : (slots.val[at_.val]'inside).phase = .Gathering)
    (headed : 0 < (slots.val[at_.val]'inside).head.val) (four : (slots.val[at_.val]'inside).key.version = .V4)
    {k : FictionetSpec.Ip.Host.Key} {entry : FictionetSpec.Ip.Host.Reassembly}
    (same : SlotMatches cfg r.data_max.val octets at_.val (slots.val[at_.val]'inside) k entry) :
    ∃ z source destination datagram, entry.zero = some z ∧ FirstPart4 z source destination ∧
      wire datagram.val = z.invoking ∧
      ∀ (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (cast : v4.Cast4),
        v4.Host.addressed4 mem host source destination .Unicast = ok cast →
        v4.timed_out mem host r at_ now =
          if z.linkGroup = false ∧ cast = .Ours ∧ source.val / 2 ^ 24 ≠ 0 ∧ source.val / 2 ^ 28 ≠ 15 ∧
              ¬ zeroNoErrorAbout4 z then do
            let (room, settled) ← Host.room_for_error mem host now
            if room then do
              let from_ ← v4.source_for_error4 mem settled destination source
              let cut ← v4.cut_to_fit mem settled source datagram
              v4.send mem settled (from_, source) (.V4TimeExceeded 1#u8) cut
            else ok settled
          else ok host := by
  obtain ⟨_, slotRun⟩ := reasm_slot_spec mem r at_ wf below slots hss
  set sl := slots.val[at_.val]'inside with slIs
  have canonical := same.keyCanon
  unfold KeyCanonical at canonical; rw [four] at canonical
  have gathers := same.gathering gathering
  obtain ⟨z, zero⟩ : ∃ z, entry.zero = some z := by
    cases none_ : entry.zero with
    | none => have := gathers.head_zero_iff.mpr none_; omega
    | some z => exact ⟨z, rfl⟩
  obtain ⟨_, _, link, held⟩ := gathers.zero_kept z zero
  rw [four] at held
  obtain ⟨headIs, h20, h60, whole, taken, restIs, trusted, first, more, header, _, sourceIs, destinationIs, destined,
    protocolIs, _⟩ := held
  replace whole : z.invoking.length = sl.head.val + sl.zero.val := whole
  replace h20 : 20 ≤ sl.head.val := h20
  replace h60 : sl.head.val ≤ 60 := h60
  replace header : v4HeaderLen z.invoking = sl.head.val := header
  -- the fragment
  obtain ⟨_, _, slices⟩ := wf.memSlices
  cases Library.ok_inj (hss.symm.trans slices.slots_ref)
  have used : sl.phase ≠ .Free := by rw [gathering]; intro no; cases no
  obtain ⟨_, unit, unitPost⟩ := reasm_unit_spec mem r at_ wf below (by
    intro slots' again _
    obtain rfl := Library.ok_inj (hss.symm.trans again)
    exact used) slots octets hss hbs
  have unitIs := unitPost.val_append
  have unitLen := unitPost.len_eq
  rw [← slIs] at unitIs unitLen
  have reached : sl.zero.val ≤ if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val := by
    have kept := (slices.slot_wf at_.val below).zeroBound used
    split
    · exact kept
    · rename_i known
      exact Nat.le_trans kept (((slices.slot_wf at_.val below).totalBound used).resolve_left known).1
  obtain ⟨total, totalRun, totalIs⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by scalar_tac))
  obtain ⟨datagram, datagramRun, datagramIs, datagramLen⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := total } unit
      (by show total.val ≤ unit.length; omega))
  have octetsIs : wire datagram.val = z.invoking := by
    have length : (slotHeadBytes octets r.data_max.val at_.val sl.head.val).length = sl.head.val := by
      have same := congrArg List.length headIs
      rw [wire_length, ← taken, List.length_take] at same
      omega
    have first : datagram.val = slotHeadBytes octets r.data_max.val at_.val sl.head.val ++
        (octets.val.drop (slotBase r.data_max.val at_.val + 128)).take sl.zero.val := by
      rw [datagramIs, unitIs, List.slice, List.drop_zero, Nat.sub_zero, totalIs, List.take_append, length,
        List.take_of_length_le (by omega), Nat.add_sub_cancel_left, slotDataBytes, List.slice, List.take_take,
        Nat.min_eq_left (by omega)]
    rw [first, wire_append, headIs, ← taken, gathers.data_held.octets restIs, List.take_append_drop]
  -- the addresses
  have source32 : (UScalar.cast .U32 sl.key.source : U32).val = sl.key.source.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt canonical.1
  have destination32 : (UScalar.cast .U32 sl.key.destination : U32).val = sl.key.destination.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt canonical.2.1
  set source : U32 := UScalar.cast .U32 sl.key.source
  set destination : U32 := UScalar.cast .U32 sl.key.destination
  refine ⟨z, source, destination, datagram, zero, {
    trusted, first, more
    kept := by
      rw [← taken]; unfold destination4 slice
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    source_octets := by rw [sourceIs, source32, Nat.mod_eq_of_lt canonical.1]
    destination_octets := by rw [destinationIs, destination32, Nat.mod_eq_of_lt canonical.2.1]
    remote := by
      unfold destined4 at destined
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at destined
      exact destined.1 }, octetsIs, fun host now cast class_ => ?_⟩
  -- the run
  cases castIs : sl.cast with
  | Multicast | Broadcast =>
    have group : z.linkGroup = true := by rw [link, castIs]; rfl
    rw [ite_eq_right (fun no => by rw [group] at no; cases no.1)]
    unfold v4.timed_out; rw [slotRun, bind_ok, castIs]; simp
  | Unicast =>
    have alone : z.linkGroup = false := by rw [link, castIs]; rfl
    obtain ⟨s24, s24Run, s24Is⟩ := ok_of_spec (show source >>> 24#i32 ⦃ r => r.val = source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    obtain ⟨s28, s28Run, s28Is⟩ := ok_of_spec (show source >>> 28#i32 ⦃ r => r.val = source.val / 2 ^ 28 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have mayRun : v4.may_report4 source cast .Unicast =
        ok (decide (cast = .Ours) && (s24 != 0#u32) && (s28 != 15#u32)) := by
      unfold v4.may_report4
      cases cast <;> simp [s24Run, s28Run, bind_ok]
    have may : (decide (cast = .Ours) && (s24 != 0#u32) && (s28 != 15#u32)) = true ↔
        cast = .Ours ∧ source.val / 2 ^ 24 ≠ 0 ∧ source.val / 2 ^ 28 ≠ 15 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc, ← s24Is, ← s28Is]
      exact and_congr_right fun _ => and_congr
        (not_congr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩)
        (not_congr ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩)
    have fits : ((sl.head < v4.HEADER) || (sl.head > 60#usize)) = false := by
      rw [IpEffect.v4_HEADER_eq]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; constructor <;> scalar_tac
    have enough : ¬ (Slice.len unit < total) := by change ¬ (unit.length < total.val); omega
    have opened : v4.timed_out mem host r at_ now =
        if (decide (cast = .Ours) && (s24 != 0#u32) && (s28 != 15#u32)) then
          if sl.key.protocol = v4.ICMP then do
            let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) datagram
              { start := sl.head }
            let error ← v4.is_icmp_error message
            if error then ok host
            else do
              let (room, settled) ← Host.room_for_error mem host now
              if room then do
                let from_ ← v4.source_for_error4 mem settled destination source
                let cut ← v4.cut_to_fit mem settled source datagram
                v4.send mem settled (from_, source) (.V4TimeExceeded 1#u8) cut
              else ok settled
          else do
            let (room, settled) ← Host.room_for_error mem host now
            if room then do
              let from_ ← v4.source_for_error4 mem settled destination source
              let cut ← v4.cut_to_fit mem settled source datagram
              v4.send mem settled (from_, source) (.V4TimeExceeded 1#u8) cut
            else ok settled
        else ok host := by
      unfold v4.timed_out
      refine step_bind slotRun ?_
      rw [castIs]
      refine step_bind (a := (.Unicast, true)) rfl ?_
      simp only [↓reduceIte, fits, Bool.false_eq_true]
      refine step_bind unitPost.ok_eq (step_bind totalRun ?_)
      simp only [enough, ↓reduceIte]
      refine step_bind datagramRun ?_
      simp only [lift, bind_ok]
      exact step_bind class_ (step_bind mayRun rfl)
    rw [opened]
    by_cases report : cast = .Ours ∧ source.val / 2 ^ 24 ≠ 0 ∧ source.val / 2 ^ 28 ≠ 15
    swap
    · rw [ite_eq_right (mt may.mp report), ite_eq_right (fun no => report ⟨no.2.1, no.2.2.1, no.2.2.2.1⟩)]
    rw [ite_eq_left (may.mpr report)]
    have icmpIs : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    by_cases icmp : sl.key.protocol = v4.ICMP
    · obtain ⟨message, messageRun, messageIs, _⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } datagram
          (by show sl.head.val ≤ datagram.length; rw [datagramLen]; show _ ≤ total.val; omega))
      dsimp only at messageIs
      have about : zeroNoErrorAbout4 z ↔ icmp4NoErrorAbout (wire message.val) = true := by
        rw [messageIs, wire_drop, octetsIs, ← header]
        exact and_iff_right (by rw [protocolIs, icmp, icmpIs]; rfl)
      rw [ite_eq_left icmp]
      refine step_bind messageRun (step_bind (v4_is_icmp_error_spec message) ?_)
      by_cases error : icmp4NoErrorAbout (wire message.val) = true
      · rw [ite_eq_left error, ite_eq_right (fun no => no.2.2.2.2 (about.mpr error))]
      · rw [ite_eq_right error, ite_eq_left ⟨alone, report.1, report.2.1, report.2.2, mt about.mp error⟩]
    · have clear : ¬ zeroNoErrorAbout4 z := fun no =>
        icmp (UScalar.eq_of_val_eq (by rw [icmpIs, ← protocolIs, no.1]; rfl))
      rw [ite_eq_right icmp, ite_eq_left ⟨alone, report.1, report.2.1, report.2.2, clear⟩]

end IpLayerV4

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

open IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_timed_out_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (gathered : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (at_ : Usize) :
    v4.timed_out mem h gathered at_ now =
      Std.bind (v4.timed_out mem h gathered at_ now) (fun r => ok (withOwedSameLimit4 { h with now := r.now } r)) := by
  unfold v4.timed_out
  rw [room_for_error_readback (mem := mem) h now]
  frame_steps closing (owed_frame_after_clock (v4_send_same_limit4 _ _ _ _ _) (fun _ => rfl))

end IpLayerMoves
