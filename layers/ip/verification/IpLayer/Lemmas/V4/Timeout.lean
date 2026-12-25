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

`timed_out4_run`: what it does on any host. The slot gives the first fragment, its addresses and the quote; the host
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

/-- The first fragment `z` of an IPv4 reassembly, from `source` to `destination`, with the `quote` of its header and
the 64 bits after it. -/
structure Quoted4 (z : Zero) (source destination : U32) (quote : Slice U8) : Prop where
  trusted : V4HeaderTrusted z.invoking
  first : v4FragmentOffset z.invoking = 0
  more : v4MF z.invoking = true
  kept : destination4 z.header = destination4 z.invoking
  source_octets : source4 z.invoking = natBytes 4 source.val
  destination_octets : destination4 z.invoking = natBytes 4 destination.val
  remote : loopback4 (destination4 z.invoking) = false
  quoted : wire quote.val = z.invoking.take (v4HeaderLen z.invoking + 8)
  short : quote.length ≤ 68

private theorem word_of_octets {b : List UInt8} {at_ : Nat} {word : U32} (octets : slice b at_ 4 = natBytes 4 word.val) :
    word.val = be32 b at_ := by
  rw [← beNat_slice4, octets, beNat_natBytes]
  exact (Nat.mod_eq_of_lt (u32_lt word)).symm

theorem Quoted4.source_val {z : Zero} {source destination : U32} {quote : Slice U8}
    (kept : Quoted4 z source destination quote) : source.val = v4Src z.invoking := word_of_octets kept.source_octets

theorem Quoted4.destination_val {z : Zero} {source destination : U32} {quote : Slice U8}
    (kept : Quoted4 z source destination quote) : destination.val = v4Dst z.invoking :=
  word_of_octets kept.destination_octets

/-- The addresses as the rules read them from the fragment. -/
theorem Quoted4.words {z : Zero} {source destination : U32} {quote : Slice U8}
    (kept : Quoted4 z source destination quote) :
    IpLayerTop.wireSource4 z.invoking = source ∧ IpLayerTop.wireDestination4 z.invoking = destination := by
  constructor <;> apply UScalar.eq_of_val_eq
  · show (BitVec.ofNat 32 (v4Src z.invoking)).toNat = _
    rw [BitVec.toNat_ofNat, ← kept.source_val, Nat.mod_eq_of_lt (u32_lt source)]
  · show (BitVec.ofNat 32 (v4Dst z.invoking)).toNat = _
    rw [BitVec.toNat_ofNat, ← kept.destination_val, Nat.mod_eq_of_lt (u32_lt destination)]

/-- The quote starts with a whole IPv4 header. -/
theorem Quoted4.quote_ok {z : Zero} {source destination : U32} {quote : Slice U8}
    (kept : Quoted4 z source destination quote) :
    (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧ v4Ihl (wire quote.val) ≥ 5 ∧
      (wire quote.val).length ≥ v4HeaderLen (wire quote.val) := by
  obtain ⟨long, version, ihl, header, _⟩ := kept.trusted
  have first : byteAt (wire quote.val) 0 = byteAt z.invoking 0 := by
    rw [kept.quoted]; unfold byteAt; simp
  have words : v4Ihl (wire quote.val) = v4Ihl z.invoking := by unfold v4Ihl; rw [first]
  have length : (wire quote.val).length = min (v4HeaderLen z.invoking + 8) z.invoking.length := by
    rw [kept.quoted, List.length_take]
  refine ⟨?_, by unfold v4Version at version ⊢; rw [first]; exact version, by rw [words]; exact ihl, ?_⟩
  · rw [length]; unfold v4HeaderLen; omega
  · rw [length]; unfold v4HeaderLen at header ⊢; rw [words]; omega

/-- Two parts written one after the other are what the buffer starts with. -/
private theorem take_two_parts {α : Type} (buf a b : List α) (room : a.length + b.length ≤ buf.length) :
    ((buf.setSlice! 0 a).setSlice! a.length b).take (a.length + b.length) = a ++ b := by
  have one : buf.setSlice! 0 a = a ++ buf.drop a.length := by
    unfold List.setSlice!
    simp [Nat.min_eq_left (show a.length ≤ buf.length by omega)]
  have room_ : a.length + b.length ≤ (a ++ buf.drop a.length).length := by simp; omega
  rw [one]
  unfold List.setSlice!
  rw [Nat.min_eq_left (by omega)]
  dsimp only
  rw [List.take_length, List.take_left]
  exact List.take_left' (by simp)

/-- **`v4::timed_out`.** The slot `at_` holds the start of the first fragment `z`. A fragment that came by a link
multicast or broadcast gets no error. Any other one gets the Time Exceeded about `quote`, from the address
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
    ∃ z source destination quote, entry.zero = some z ∧ Quoted4 z source destination quote ∧
      ∀ (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (cast : v4.Cast4),
        v4.Host.addressed4 mem host source destination .Unicast = ok cast →
        v4.timed_out mem host r at_ now =
          if z.linkGroup = false ∧ cast = .Ours ∧ source.val / 2 ^ 24 ≠ 0 ∧ source.val / 2 ^ 28 ≠ 15 ∧
              ¬ zeroNoErrorAbout4 z then do
            let from_ ← v4.source_for_error4 mem host destination source
            let cut ← v4.cut_to_fit host.config.mtu quote
            v4.send mem host (from_, source) (.V4TimeExceeded 1#u8) cut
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
  -- the quote
  obtain ⟨_, unit, unitPost⟩ := reasm_unit_spec mem r at_ wf below (by
    intro slots' again _
    obtain rfl := Library.ok_inj (hss.symm.trans again)
    change sl.phase ≠ .Free
    rw [gathering]; intro no; cases no) slots octets hss hbs
  have unitIs := unitPost.val_append
  have unitLen := unitPost.len_eq
  rw [← slIs] at unitIs unitLen
  let few : Usize := if sl.zero < 8#usize then sl.zero else 8#usize
  have fewRun : (if sl.zero < 8#usize then ok sl.zero else ok 8#usize) = ok few := by
    dsimp only [few]; split_ifs <;> rfl
  have fewIs : few.val = min sl.zero.val 8 := by dsimp only [few]; split_ifs <;> scalar_tac
  obtain ⟨total, totalRun, totalIs⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := few) (by scalar_tac))
  let buf0 := Array.repeat 68#usize 0#u8
  obtain ⟨sa, backa, saRun, wina⟩ := array_to_mut_ok buf0 { «end» := sl.head } (by scalar_tac)
  obtain ⟨s1, s1Run, s1Is, s1Len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit
      (by show sl.head.val ≤ unit.length; omega))
  obtain ⟨s2, s2Run, s2Is⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sa s1 (by rw [wina.length_eq, s1Len]))
  obtain ⟨s3, backb, s3Run, winb⟩ := array_range_mut_ok (backa s2) { start := sl.head, «end» := total }
    (by show sl.head.val ≤ total.val; omega) (by show total.val ≤ (68#usize : Usize).val; change total.val ≤ 68; omega)
  have s3Len := winb.length_eq
  dsimp only at s3Len
  obtain ⟨s4, s4Run, s4Is, s4Len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := few } sl.zero_quote.to_slice
      (by show few.val ≤ sl.zero_quote.to_slice.length; simp [Array.to_slice, Slice.length]; omega))
  dsimp only [Array.to_slice] at s4Is s4Len
  obtain ⟨s5, s5Run, s5Is⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s4 (by rw [s3Len, s4Len, totalIs]; omega))
  obtain ⟨quote, quoteRun, quoteIs, quoteLen⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := total } (backb s5).to_slice
      (by show total.val ≤ (backb s5).to_slice.length; simp [Array.to_slice, Slice.length]; omega))
  dsimp only at quoteIs quoteLen
  have firstPart : wire s1.val = z.header ∧ s1.val.length = sl.head.val := by
    have length : (slotHeadBytes octets r.data_max.val at_.val sl.head.val).length = sl.head.val := by
      have same := congrArg List.length headIs
      rw [wire_length, ← taken, List.length_take] at same
      omega
    refine ⟨?_, s1Len⟩
    rw [s1Is, unitIs, ← headIs, List.slice]
    exact congrArg wire (List.take_left' length)
  have secondPart : wire s4.val = (z.invoking.drop sl.head.val).take (min sl.zero.val 8) ∧ s4.val.length = few.val := by
    refine ⟨?_, s4Len⟩
    rw [s4Is, List.slice, fewIs]; simpa using restIs
  have quoteW : wire quote.val = z.invoking.take (sl.head.val + min sl.zero.val 8) := by
    have parts : quote.val = s1.val ++ s4.val := by
      have buffer : (backb s5).val = (buf0.val.setSlice! 0 s1.val).setSlice! s1.val.length s4.val := by
        rw [winb.back_eq s5, s5Is, wina.back_eq s2, s2Is, firstPart.2]
      have both := take_two_parts buf0.val s1.val s4.val (by
        have : buf0.val.length = 68 := by simp [buf0]
        rw [firstPart.2, secondPart.2]; omega)
      rw [← both, ← buffer, quoteIs, firstPart.2, secondPart.2, ← totalIs]
      simp [List.slice, Array.to_slice]
    rw [parts, wire_append, firstPart.1, secondPart.1, ← taken, List.take_add]
  -- the addresses
  have source32 : (UScalar.cast .U32 sl.key.source : U32).val = sl.key.source.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt canonical.1
  have destination32 : (UScalar.cast .U32 sl.key.destination : U32).val = sl.key.destination.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt canonical.2.1
  set source : U32 := UScalar.cast .U32 sl.key.source
  set destination : U32 := UScalar.cast .U32 sl.key.destination
  refine ⟨z, source, destination, quote, zero, {
    trusted, first, more
    kept := by
      rw [← taken]; unfold destination4 slice
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    source_octets := by rw [sourceIs, source32, Nat.mod_eq_of_lt canonical.1]
    destination_octets := by rw [destinationIs, destination32, Nat.mod_eq_of_lt canonical.2.1]
    remote := by
      unfold destined4 at destined
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at destined
      exact destined.1
    quoted := by
      rw [quoteW, header]
      by_cases few_ : sl.zero.val ≤ 8
      · rw [Nat.min_eq_left few_, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      · rw [Nat.min_eq_right (by omega)]
    short := by rw [quoteLen, totalIs]; omega }, fun host now cast class_ => ?_⟩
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
    have enough : ¬ (Slice.len unit < sl.head) := by change ¬ (unit.length < sl.head.val); omega
    have opened : v4.timed_out mem host r at_ now =
        if (decide (cast = .Ours) && (s24 != 0#u32) && (s28 != 15#u32)) then
          if sl.key.protocol = v4.ICMP then do
            let message ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) quote
              { start := sl.head }
            let error ← v4.is_icmp_error message
            if error then ok host
            else do
              let from_ ← v4.source_for_error4 mem host destination source
              let cut ← v4.cut_to_fit host.config.mtu quote
              v4.send mem host (from_, source) (.V4TimeExceeded 1#u8) cut
          else do
            let from_ ← v4.source_for_error4 mem host destination source
            let cut ← v4.cut_to_fit host.config.mtu quote
            v4.send mem host (from_, source) (.V4TimeExceeded 1#u8) cut
        else ok host := by
      unfold v4.timed_out
      refine step_bind slotRun ?_
      rw [castIs]
      refine step_bind (a := (.Unicast, true)) rfl ?_
      simp only [↓reduceIte, fits, Bool.false_eq_true]
      refine step_bind unitPost.ok_eq ?_
      simp only [enough, ↓reduceIte]
      refine step_bind fewRun (step_bind totalRun (step_bind saRun (step_bind s1Run (step_bind s2Run
        (step_bind s3Run (step_bind s4Run (step_bind s5Run (step_bind quoteRun ?_))))))))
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
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := sl.head } quote
          (by show sl.head.val ≤ quote.length; rw [quoteLen, totalIs]; omega))
      dsimp only at messageIs
      have about := IpLayerTop.zeroNoErrorAbout4_iff_quote (q := wire message.val) (by rw [protocolIs, icmp, icmpIs]; rfl)
        header whole rfl (by rw [messageIs, wire_drop, quoteW, List.drop_take]; congr 1; omega)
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
      Std.bind (v4.timed_out mem h gathered at_ now) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v4.timed_out
  frame_steps closing (v4_send_same_limit4 _ _ _ _ _)

end IpLayerMoves
