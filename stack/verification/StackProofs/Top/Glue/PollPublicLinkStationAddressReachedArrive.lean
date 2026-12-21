import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Arp
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Lemmas.Receive.Octets

/-! # Which frames the Link takes is read from the address set now -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local notation "arrive" =>
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem

private theorem index_read {s : Slice U8} {i : Usize} {v : U8} (run : Slice.index_usize s i = ok v) :
    i.val < s.val.length ∧ v = s.val[i.val]! := by
  have inside : i.val < s.val.length := by
    by_contra past
    unfold Slice.index_usize at run
    rw [Slice.getElem?_Usize_eq, List.getElem?_eq_none (by omega)] at run
    simp at run
  obtain ⟨w, read, value⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s i inside)
  cases Library.ok_inj (read.symm.trans run)
  exact ⟨inside, by rw [value, getElem!_pos s.val i.val inside]⟩

private theorem slice_index_eq (sl : Slice U8) (i : Usize) (hi : i.val < sl.val.length) :
    Slice.index_usize sl i = ok sl.val[i.val]! := by
  obtain ⟨byte, read, rfl⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl i hi)
  simpa only [getElem!_pos sl.val i.val hi] using read

private theorem array_index_eq (a : Std.Array U8 6#usize) (i : Usize) (hi : i.val < 6) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have bound : i.val < a.val.length := by rw [a.property]; exact hi
  obtain ⟨byte, read, rfl⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a i (by simpa [Array.length] using hi))
  simpa only [getElem!_pos a.val i.val bound] using read

private theorem unicast4_here_spec (s : ArrayLink) (b : Slice U8) :
    Link.unicast4_here Mem s b = ok (decide
      (60 ≤ b.val.length ∧ b.val.length ≤ 1996 ∧
        b.val[12]! = 8#u8 ∧ b.val[13]! = 0#u8 ∧
        b.val[0]! &&& 1#u8 = 0#u8 ∧
        b.val[0]! = s.address.val[0]! ∧ b.val[1]! = s.address.val[1]! ∧
        b.val[2]! = s.address.val[2]! ∧ b.val[3]! = s.address.val[3]! ∧
        b.val[4]! = s.address.val[4]! ∧ b.val[5]! = s.address.val[5]!)) := by
  unfold Link.unicast4_here
  by_cases length : 60 ≤ b.val.length
  · have min : Slice.len b ≥ MIN_FRAME := by simpa [MIN_FRAME] using length
    by_cases envelope : b.val.length ≤ 1996
    · have max : Slice.len b ≤ ENVELOPE := by simpa [ENVELOPE] using envelope
      rw [ite_eq_left min, ite_eq_left max]
      have index (i : Usize) (di : i.val < 14) := slice_index_eq b i (by omega)
      simp (disch := decide) only [index, array_index_eq, Std.bind_ok, lift, length, envelope,
        true_and, ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      rfl
    · have max : ¬ Slice.len b ≤ ENVELOPE := by simpa [ENVELOPE] using envelope
      simp [min, max, length, envelope]
  · have min : ¬ Slice.len b ≥ MIN_FRAME := by simpa [MIN_FRAME] using length
    simp [min, length]

/-- The six octets read one by one are the first six of the frame. -/
private theorem six_read (l : List U8) (long : 6 ≤ l.length) :
    [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!] = l.take 6 := by
  apply List.ext_getElem (by simp; omega)
  intro i low _
  have small : i < 6 := by simpa using low
  rw [List.getElem_take]
  have at_ : l[i]'(by omega) = l[i]! := (getElem!_pos l i (by omega)).symm
  rw [at_]
  interval_cases i <;> rfl

/-- A frame the decoder takes is addressed as its first six octets say. -/
private theorem decoded_destination {bytes : Slice U8} {longest : Usize}
    {frame : fictionet_proto_link.ethernet.Frame}
    (dec : fictionet_proto_link.ethernet.decode_up_to bytes longest = ok (.Ok frame)) :
    frame.destination.val = bytes.val.take 6 := by
  by_cases least : bytes.val.length < 60
  · simp [fictionet_proto_link.ethernet.decode_up_to, show Slice.len bytes < 60#usize from least] at dec
  have value : frame.destination = (LinkEthRead.headerValue bytes.val).destination := by
    by_cases most : longest.val < bytes.val.length
    · simp [fictionet_proto_link.ethernet.decode_up_to, show ¬ Slice.len bytes < 60#usize from least,
        show Slice.len bytes > longest from most] at dec
    simp only [fictionet_proto_link.ethernet.decode_up_to, show ¬ Slice.len bytes < 60#usize from least,
      show ¬ Slice.len bytes > longest from most, ↓reduceIte, LinkEthRead.header_spec bytes (by omega),
      Std.bind_ok, Pz.u16_get, core.result.Result.Insts.CoreOpsTry.branch] at dec
    split at dec
    · obtain ⟨_, _, dec⟩ := Library.bind_ok_inv dec
      obtain ⟨tag, _, dec⟩ := Library.bind_ok_inv dec
      cases tag with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dec
      | Ok _ =>
        simp only [Std.bind_ok, lift] at dec
        split at dec
        · simp at dec
        · obtain ⟨payload, _, dec⟩ := Library.bind_ok_inv dec
          cases payload with
          | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dec
          | Ok _ =>
            simp only [Std.bind_ok, ok.injEq, core.result.Result.Ok.injEq] at dec
            rw [← dec]
    · obtain ⟨payload, _, dec⟩ := Library.bind_ok_inv dec
      cases payload with
      | Err _ => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dec
      | Ok _ =>
        simp only [Std.bind_ok, ok.injEq, core.result.Result.Ok.injEq] at dec
        rw [← dec]
  rw [value]
  exact six_read bytes.val (by omega)

/-- A clock already cut to the last call time moves the Link as the one it came from. -/
private theorem advanced_again (link : ArrayLink) (now : U64) :
    advancedLink link (Machines.callNow now) = advancedLink link now := by
  have clock : advancedNow link.now (Machines.callNow now) = advancedNow link.now now := by
    apply UScalar.eq_of_val_eq
    rw [advancedNow_val, advancedNow_val, Machines.callNow_val]
    omega
  simp only [advancedLink, clock]

/-- The fast read takes a frame only at the address set now. -/
private theorem here_address {l : ArrayLink} {bytes : Slice U8} {destination : Std.Array U8 6#usize}
    (here : Link.unicast4_here Mem l bytes = ok true) (to_ : bytes.val.take 6 = destination.val) :
    destination = l.address := by
  rw [unicast4_here_spec, ok.injEq, decide_eq_true_eq] at here
  obtain ⟨least, _, _, _, _, h0, h1, h2, h3, h4, h5⟩ := here
  apply Std.Array.ext
  have own : l.address.val.length = 6 := l.address.property
  rw [← to_, ← six_read bytes.val (by omega), h0, h1, h2, h3, h4, h5, six_read l.address.val (by omega),
    List.take_of_length_le (by omega)]

/-- A frame to one station that is not the one set now is dropped, an address set before included.
Only the clock moves. -/
theorem arrive_other_station {link after : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)} {destination : Std.Array U8 6#usize} {answer}
    (ethernet : link.medium = .Ethernet) (to_ : frame.bytes.val.take 6 = destination.val)
    (unicast : cast_of destination = ok .Unicast) (other : destination ≠ link.address)
    (ran : arrive link now frame = ok (answer, after)) :
    answer = .Done ∧ after = LinkEffect.advancedLink link now := by
  have advanced : ∀ {t : U64} {l : ArrayLink}, layer.call_time now = ok t →
      Link.advance Mem { link with medium := .Ethernet } t = ok l → l = advancedLink link now := by
    intro t l time moved
    rw [advance_eq, ok.injEq] at moved
    rw [← moved]
    rw [Machines.call_time_eq, ok.injEq] at time
    rw [← time, ← ethernet]
    exact advanced_again link now
  have differs : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 destination link.address = ok true := by
    rw [LinkStationSend.array_ne]
    exact congrArg ok (decide_eq_true fun same => other (Std.Array.ext _ _ same))
  cases arrive_to_run Mem link now frame (answer, after) ran with
  | overLimitIp _ ip _ => rw [ethernet] at ip; cases ip
  | ip _ ip _ _ => rw [ethernet] at ip; cases ip
  | overLimitEth time _ moved _ => exact ⟨rfl, advanced time moved⟩
  | fast4 time _ moved _ fast _ =>
    rw [advanced time moved] at fast
    exact (other (here_address fast to_)).elim
  | short time _ moved _ _ _ run =>
    rw [advanced time moved] at run
    unfold Link.arrive_short at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run; exact ⟨rfl, rfl⟩
      · obtain ⟨_, r0, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r1, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r2, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r3, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r4, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r5, run⟩ := Library.bind_ok_inv run
        iterate 6 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        have long : 6 ≤ frame.bytes.val.length := (index_read r5).1
        obtain rfl := (index_read r0).2
        obtain rfl := (index_read r1).2
        obtain rfl := (index_read r2).2
        obtain rfl := (index_read r3).2
        obtain rfl := (index_read r4).2
        obtain rfl := (index_read r5).2
        have dest : Std.Array.make 6#usize [frame.bytes.val[(0#usize : Usize).val]!,
            frame.bytes.val[(1#usize : Usize).val]!, frame.bytes.val[(2#usize : Usize).val]!,
            frame.bytes.val[(3#usize : Usize).val]!, frame.bytes.val[(4#usize : Usize).val]!,
            frame.bytes.val[(5#usize : Usize).val]!] = destination :=
          Std.Array.ext _ _ ((six_read frame.bytes.val long).trans to_)
        have own : (advancedLink link now).address = link.address := rfl
        rw [dest, unicast, Std.bind_ok, own, differs] at run
        simp only [Std.bind_ok, Bool.and_self, ↓reduceIte] at run
        cases Library.ok_inj run
        exact ⟨rfl, rfl⟩
    · cases Library.ok_inj run; exact ⟨rfl, rfl⟩
  | eth time _ moved _ run _ _ =>
    have same := advanced time moved
    subst same
    cases run with
    | decodeErr | tagged | otherUnicast | llc => exact ⟨rfl, rfl⟩
    | client dec _ cast neq recognized _ _ _ =>
      unfold decodeAt at dec
      obtain ⟨_, _, dec⟩ := Library.bind_ok_inv dec
      have dest := Std.Array.ext _ _ ((decoded_destination dec).trans to_)
      rw [dest, unicast] at cast
      cases Library.ok_inj cast
      rw [dest] at neq
      cases Library.ok_inj (differs.symm.trans neq)
      cases recognized

/-- A whole IPv4 frame to the address set now goes up to IP, whatever was set before. -/
theorem arrive_current_station {link : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    (ethernet : link.medium = .Ethernet) (allowed : LinkEffect.isInvalidEthAddress .Ethernet link.address = false)
    (to_ : frame.bytes.val.take 6 = link.address.val) (kind : (frame.bytes.val.drop 12).take 2 = [8#u8, 0#u8])
    (least : 60 ≤ frame.bytes.length) (most : frame.bytes.length ≤ 1996)
    (fits : frame.bytes.length ≤ link.receive_limit.val) :
    ∃ packet : Slice U8, packet.val = frame.bytes.val.drop 14 ∧
      arrive link now frame = ok (.Up (.Packet (.Ipv4 packet .Unicast)), LinkEffect.advancedLink link now) := by
  have long : 60 ≤ frame.bytes.val.length := least
  have short : frame.bytes.val.length ≤ 1996 := most
  have each : ∀ k, k < 6 → frame.bytes.val[k]! = link.address.val[k]! := fun k small => by
    have read := congrArg (fun l => l[k]?) to_
    simp only [List.getElem?_take, small, ↓reduceIte] at read
    simp only [List.getElem!_eq_getElem?_getD, read]
  have octet : ∀ k, k < 2 → frame.bytes.val[12 + k]! = [8#u8, 0#u8][k]! := fun k small => by
    have read := congrArg (fun l => l[k]?) kind
    simp only [List.getElem?_take, List.getElem?_drop, small, ↓reduceIte] at read
    simp only [List.getElem!_eq_getElem?_getD, read]
  have single : link.address.val[0]! &&& 1#u8 = 0#u8 := by
    have own : 0 < link.address.val.length := by rw [link.address.property]; decide
    have valid := allowed
    unfold isInvalidEthAddress at valid
    simp only [Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at valid
    rw [getElem!_pos link.address.val 0 own]
    exact valid.1
  have here : Link.unicast4_here Mem (advancedLink link now) frame.bytes = ok true := by
    rw [unicast4_here_spec, ok.injEq, decide_eq_true_eq]
    exact ⟨long, short, octet 0 (by omega), octet 1 (by omega), by rw [each 0 (by omega)]; exact single,
      each 0 (by omega), each 1 (by omega), each 2 (by omega), each 3 (by omega), each 4 (by omega),
      each 5 (by omega)⟩
  have data : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame.bytes
      { start := HEADER } = ok (frame.bytes.drop 14#usize) := by
    simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index, HEADER,
      show 14 ≤ frame.bytes.val.length by omega]
  refine ⟨frame.bytes.drop 14#usize, by simp, ?_⟩
  refine arrive_of_run Mem link now frame _ (.fast4 (Machines.call_time_eq now) ethernet ?_
    (Nat.not_lt_of_ge fits) here data)
  rw [advance_eq, ← ethernet]
  exact congrArg ok (advanced_again link now)

/-- ARP from the address set now teaches and answers nothing. -/
theorem arp_own_station {link : ArrayLink} {now : U64} {packet : Slice U8} {after : ArrayLink}
    (own : (packet.val.drop 8).take 6 = link.address.val) (ran : Link.arp Mem link now packet = ok after) :
    after = link := by
  have same : ∀ {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16} {sender : Std.Array U8 6#usize},
      ArpHeader link packet d hardware protocol sender → arpSenderUnusable sender link.address = false → False := by
    intro d hardware protocol sender header usable
    have read : sender.val = link.address.val := by
      have start : d.sender_hardware.start = 8#usize := by
        have dec := header.decode
        unfold fictionet_proto_link.arp.decode at dec
        obtain ⟨read, _, dec⟩ := Library.bind_ok_inv dec
        cases read with
        | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at dec
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, lift] at dec
          iterate 4 obtain ⟨_, _, dec⟩ := Library.bind_ok_inv dec
          split at dec
          · simp at dec
          · simp only [ok.injEq, core.result.Result.Ok.injEq] at dec
            rw [← dec]
      have six_ := header.link
      rw [start] at six_
      have long : 13 < packet.val.length := by
        have again := six_
        unfold six at again
        iterate 9 obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
        obtain ⟨place, sum, again⟩ := Library.bind_ok_inv again
        obtain ⟨_, last, _⟩ := Library.bind_ok_inv again
        have value := UScalar.add_equiv 8#usize 5#usize
        rw [sum] at value
        have thirteen : place.val = 8 + 5 := value.2.1
        have := (index_read last).1
        omega
      obtain ⟨_, read, value⟩ := LinkStationSend.ok_of_spec (LinkStationSend.six_spec packet 8#usize long)
      cases Library.ok_inj (read.symm.trans six_)
      rw [value]
      exact own
    unfold arpSenderUnusable at usable
    simp [read] at usable
  cases (arp_effect Mem link now packet after).mp ran with
  | undecoded | refused | unaddressed | badSender | groupSender | groupTarget => rfl
  | elsewhere header usable => exact (same header usable).elim
  | toUs header usable => exact (same header usable).elim

#print axioms arrive_other_station
#print axioms arrive_current_station
#print axioms arp_own_station

end StackGlue.Poll
