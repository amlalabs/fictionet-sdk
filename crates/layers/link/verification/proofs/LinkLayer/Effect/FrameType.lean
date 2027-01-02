import FictionetLayerLink
import LayerJoin.Contract
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Discovery.EmitRs
import LinkLayer.Lemmas.StationSend.Lookup
import Library

/-! # The frames Link makes itself

Each function that writes a frame of ARP or of Neighbor Discovery writes the header first, and after that only behind
it. So the buffer keeps its length, and the frame has the link's address as its source and the EtherType of ARP or of
IPv6 (`Framed`). The IPv6 header of a frame of Neighbor Discovery names ICMPv6,
and is all zeros where the message did not fit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
  {s s_ : Link M A N O N6 R6 D6 Ow OU} {out out_ : Slice U8} {now : U64}

/-- The buffer `out` with a frame in it: as long as before, and with an Ethernet header from `source` of this type. -/
structure Framed (out frame : Slice U8) (source : Std.Array U8 6#usize) (kind : U16) : Prop where
  length : frame.length = out.length
  header : ∃ to_ : Std.Array U8 6#usize,
    frame.val.take 14 = to_.val ++ (source.val ++ (core.num.U16.to_be_bytes kind).val)

/-- Octets 6 to 11 are the source. -/
theorem Framed.source {frame : Slice U8} {source : Std.Array U8 6#usize} {kind : U16}
    (framed : Framed out frame source kind) : (frame.val.drop 6).take 6 = source.val := by
  obtain ⟨to_, header⟩ := framed.header
  have cut : (frame.val.drop 6).take 6 = ((frame.val.take 14).drop 6).take 6 := by
    rw [List.drop_take, List.take_take]; rfl
  have six (address : Std.Array U8 6#usize) : address.val.length = 6 := address.property
  rw [cut, header, List.drop_left' (six to_), List.take_left' (six source)]

/-- Octets 12 and 13 are the EtherType. -/
theorem Framed.kind {frame : Slice U8} {source : Std.Array U8 6#usize} {kind : U16}
    (framed : Framed out frame source kind) :
    (frame.val.take 14).drop 12 = (core.num.U16.to_be_bytes kind).val := by
  obtain ⟨to_, header⟩ := framed.header
  have twelve : (to_.val ++ source.val).length = 12 := by
    rw [List.length_append]; exact congrArg₂ (· + ·) to_.property source.property
  rw [header, ← List.append_assoc, List.drop_left' twelve]

private theorem range_mut {r : core.ops.range.Range Usize} {part : Slice U8} {back : Slice U8 → Slice U8}
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out r = ok (part, back)) :
    r.end.val ≤ out.length ∧ ∀ written, (back written).val = out.val.setSlice! r.start.val written.val := by
  change core.slice.index.SliceIndexRangeUsizeSlice.index_mut r out = _ at ran
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at ran
  split at ran
  · next inside =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨inside.2, fun _ => by simp⟩
  · simp at ran

private theorem from_mut {r : core.ops.range.RangeFrom Usize} {part : Slice U8} {back : Slice U8 → Slice U8}
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out r = ok (part, back))
    (written : Slice U8) : (back written).val = out.val.setSlice! r.start.val written.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut r out = _ at ran
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at ran
  split at ran
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    simp
  · simp at ran

private theorem from_part {r : core.ops.range.RangeFrom Usize} {part : Slice U8} {back : Slice U8 → Slice U8}
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out r = ok (part, back)) :
    part.val = out.val.drop r.start.val := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut r out = _ at ran
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut at ran
  split at ran
  · obtain ⟨rfl, -⟩ := Library.ok_pair_inj ran
    simp
  · simp at ran

/-- What is written behind the header leaves the header. -/
private theorem Framed.behind {frame next : Slice U8} {source : Std.Array U8 6#usize} {kind : U16}
    (framed : Framed out frame source kind) {at_ : Nat} {written : List U8} (after : 14 ≤ at_)
    (is : next.val = frame.val.setSlice! at_ written) : Framed out next source kind := by
  obtain ⟨to_, header⟩ := framed.header
  refine ⟨Eq.trans (by simp [Slice.length, is]) framed.length, to_, Eq.trans ?_ header⟩
  rw [is]
  refine List.ext_getElem? fun i => ?_
  by_cases inside : i < 14
  · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, List.setSlice!_getElem?_prefix _ _ _ _ (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- `write_header` writes the source and the type it is given. -/
theorem write_header_framed {to_ source : Std.Array U8 6#usize} {kind : U16}
    (ran : write_header out to_ source kind = ok out_) : Framed out out_ source kind := by
  have room := write_header_fits ran
  obtain ⟨_, written, octets⟩ :=
    LinkStationSend.ok_of_spec (LinkStationSend.write_header_spec out to_ source kind room)
  obtain rfl := Library.ok_inj (written.symm.trans ran)
  have size : (to_.val ++ (source.val ++ (core.num.U16.to_be_bytes kind).val)).length = 14 := by
    rw [List.length_append, List.length_append]
    exact congrArg₂ (· + ·) to_.property (congrArg₂ (· + ·) source.property (core.num.U16.to_be_bytes kind).property)
  rw [List.append_assoc to_.val] at octets
  refine ⟨?_, to_, by rw [octets, List.take_left' size]⟩
  change 14 ≤ out.val.length at room
  change List.length _ = out.val.length
  rw [octets, List.length_append, size, List.length_drop]
  omega

/-- What is written behind the header leaves the header. -/
theorem Framed.behind_header {frame part written : Slice U8} {back : Slice U8 → Slice U8}
    {source : Std.Array U8 6#usize} {kind : U16} (framed : Framed out frame source kind)
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame
      { start := HEADER } = ok (part, back)) : Framed out (back written) source kind :=
  framed.behind (by simp [header_eq]) (from_mut ran written)

private theorem update_val {frame next : Slice U8} {at_ : Usize} {octet : U8}
    (ran : Slice.update frame at_ octet = ok next) :
    at_.val < frame.val.length ∧ next.val = frame.val.set at_.val octet := by
  unfold Slice.update at ran
  split at ran
  · simp at ran
  · next found => exact ⟨(List.getElem?_eq_some_iff.mp found).1, by simp [← Library.ok_inj ran]⟩

/-- `ndwire.write` keeps the length, and the header it writes names ICMPv6, or it writes zeros only. -/
private theorem write_next {msg : ndwire.NdOut} {data : Std.Array U8 6#usize} {packet written : Slice U8}
    (ran : ndwire.write msg data packet = ok written) :
    written.val.length = packet.val.length ∧ ∀ next ∈ written.val[6]?, next = 0#u8 ∨ next = 58#u8 := by
  unfold ndwire.write at ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨message, -, ran⟩ := Library.bind_ok_inv ran
  cases message with
  | Err _ =>
    obtain ⟨_, zeros, is⟩ := Machines.Calls.fill_zero packet
    obtain rfl := Library.ok_inj (zeros.symm.trans ran)
    rw [is]
    exact ⟨List.length_replicate, fun _ here => .inl (List.eq_of_mem_replicate (List.mem_of_getElem? here))⟩
  | Ok _ =>
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    simp only [lift, Std.bind_ok] at ran
    obtain ⟨⟨_, _⟩, first, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, second, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, next, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, hops, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, source, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, destination, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, behind, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨_, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    obtain ⟨inside, named⟩ := update_val next
    rw [from_mut behind, (range_mut destination).2, (range_mut source).2, (update_val hops).2]
    refine ⟨by simp [named, (range_mut second).2, (range_mut first).2], ?_⟩
    rw [List.setSlice!_getElem?_prefix _ _ _ _ (by simp [ipv6_header_eq]),
      List.setSlice!_getElem?_prefix _ _ _ _ (by simp), List.setSlice!_getElem?_prefix _ _ _ _ (by simp), named,
      icmp6_eq]
    simp at inside ⊢
    simp [inside]

/-- A frame of Neighbor Discovery is of IPv6, and its header names ICMPv6, or is all zeros. -/
structure Discovery (out frame : Slice U8) (source : Std.Array U8 6#usize) : Prop extends
    Framed out frame source IPV6 where
  next : ∀ next ∈ frame.val[20]?, next = 0#u8 ∨ next = 58#u8

/-- What `ndwire.write` leaves behind a header of IPv6 is a frame of Neighbor Discovery. -/
theorem discovery_of_write {frame part written : Slice U8} {back : Slice U8 → Slice U8} {msg : ndwire.NdOut}
    {data source : Std.Array U8 6#usize} (framed : Framed out frame source IPV6)
    (ran : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame
      { start := HEADER } = ok (part, back)) (wrote : ndwire.write msg data part = ok written) :
    Discovery out (back written) source where
  toFramed := framed.behind_header ran
  next := by
    obtain ⟨length, next⟩ := write_next wrote
    have room : part.val.length = frame.val.length - 14 := by rw [from_part ran]; simp [header_eq]
    rw [from_mut ran, header_eq]
    by_cases inside : 20 < frame.val.length
    · rwa [List.setSlice!_getElem?_middle _ _ _ _ ⟨by simp, by simp; omega, inside⟩]
    · rw [List.getElem?_eq_none (by simp; omega)]; nofun

/-- `write_arp` writes a frame of ARP. -/
theorem write_arp_framed {arp : ArpOut} (ran : Link.write_arp mem s arp out = ok out_) : Framed out out_ s.address ARP := by
  unfold Link.write_arp at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, header, ran⟩ := Library.bind_ok_inv ran
  simp only [lift, Std.bind_ok] at ran
  obtain ⟨message, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨filled, body, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨past, sum, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, last, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain rfl := Library.ok_inj ran
  have far : 14 ≤ past.val := by
    rw [Library.add_val sum, header_eq]
    exact Nat.le_add_right 14 _
  refine Framed.behind ?_ far (from_mut last _)
  cases message with
  | none => exact Library.ok_inj body ▸ write_header_framed header
  | some _ =>
    obtain ⟨_, -, body⟩ := Library.bind_ok_inv body
    obtain ⟨⟨_, back⟩, middle, body⟩ := Library.bind_ok_inv body
    simp only [Std.uncurry_apply_pair] at body
    obtain ⟨⟨_, _, _⟩, -, body⟩ := Library.bind_ok_inv body
    obtain rfl := Library.ok_inj body
    exact (write_header_framed header).behind (by simp [header_eq]) ((range_mut middle).2 _)

/-- A request goes for the row that is wanted. -/
theorem write_request_found (ran : Link.write_request mem s out = ok (true, s_, out_)) :
    ∃ place count, Link.wanted mem s s.now = ok place ∧ Link.neighbours_len mem s = ok count ∧ place ≠ count := by
  unfold Link.write_request at ran
  obtain ⟨_, wanted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, len, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Library.ok_inj ran
  · next found => exact ⟨_, _, wanted, len, found⟩

/-- `write_request` writes a frame of ARP where it says so, and changes nothing where no request goes. -/
theorem write_request_framed {wrote : Bool} (ran : Link.write_request mem s out = ok (wrote, s_, out_)) :
    (wrote = true ∧ Framed out out_ s.address ARP) ∨
      (wrote = false ∧ s_ = s ∧ out_ = out ∧
        ∃ place, Link.wanted mem s s.now = ok place ∧ Link.neighbours_len mem s = ok place) := by
  unfold Link.write_request at ran
  obtain ⟨place, wanted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨count, len, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · next none_ => cases Library.ok_inj ran; exact .inr ⟨rfl, rfl, rfl, place, wanted, none_ ▸ len⟩
  · obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inl ⟨rfl, write_arp_framed (mem := mem) wrote⟩

/-- `emit_dad` writes a frame of Neighbor Discovery. -/
theorem emit_dad_discovery {place : Usize} (ran : discovery.Link.emit_dad mem s now place out = ok (s_, out_)) :
    Discovery out out_ s.address := by
  unfold discovery.Link.emit_dad at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, header, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, body, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at ran
  obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  exact (Library.ok_pair_inj ran).2 ▸ discovery_of_write (write_header_framed header) body wrote

/-- `emit_ns` writes a frame of Neighbor Discovery. -/
theorem emit_ns_discovery {place : Usize} (ran : discovery.Link.emit_ns mem s now place out = ok (s_, out_)) :
    Discovery out out_ s.address := by
  unfold discovery.Link.emit_ns at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, header, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, body, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at ran
  obtain ⟨written, wrote, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨filled, _⟩, last, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨⟨_, _⟩, -, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  have same : back written = filled := by
    split at last
    all_goals first
      | exact (Library.ok_pair_inj last).1
      | obtain ⟨_, -, last⟩ := Library.bind_ok_inv last
        exact (Library.ok_pair_inj last).1
  exact (Library.ok_pair_inj ran).2 ▸ same ▸ discovery_of_write (write_header_framed header) body wrote

/-- `emit_rs` writes a frame of Neighbor Discovery. -/
theorem emit_rs_discovery (ran : discovery.Link.emit_rs mem s now out = ok (s_, out_)) : Discovery out out_ s.address := by
  unfold discovery.Link.emit_rs at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, header, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, body, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at ran
  obtain ⟨written, wrote, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨filled, _⟩, last, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  have same : back written = filled := by
    split at last
    · obtain ⟨_, -, last⟩ := Library.bind_ok_inv last
      exact (Library.ok_pair_inj last).1
    · exact (Library.ok_pair_inj last).1
  exact (Library.ok_pair_inj ran).2 ▸ same ▸ discovery_of_write (write_header_framed header) body wrote

/-- `write_nd_ready` writes a frame of Neighbor Discovery where it says so, and changes nothing where it does not. -/
theorem write_nd_ready_discovery {wrote : Bool}
    (ran : discovery.Link.write_nd_ready mem s now out = ok (wrote, s_, out_)) :
    (wrote = true ∧ Discovery out out_ s.address) ∨
      (wrote = false ∧ s_ = s ∧ out_ = out ∧ discovery.Link.nd_ready_len mem s now = ok 0#usize) := by
  unfold discovery.Link.write_nd_ready at ran
  unfold discovery.Link.nd_ready_len
  obtain ⟨dad, readyDad, ran⟩ := Library.bind_ok_inv ran
  rw [readyDad, Std.bind_ok]
  split at ran
  · obtain ⟨⟨_, _⟩, emitted, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact .inl ⟨rfl, emit_dad_discovery emitted⟩
  · next noDad =>
    rw [ite_eq_right noDad]
    obtain ⟨ns, readyNs, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨count, len, ran⟩ := Library.bind_ok_inv ran
    rw [readyNs, Std.bind_ok, len, Std.bind_ok]
    split at ran
    · obtain ⟨⟨_, _⟩, emitted, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact .inl ⟨rfl, emit_ns_discovery emitted⟩
    · next noNs =>
      rw [ite_eq_right noNs]
      obtain ⟨rs, readyRs, ran⟩ := Library.bind_ok_inv ran
      rw [readyRs, Std.bind_ok]
      cases rs with
      | true =>
        obtain ⟨⟨_, _⟩, emitted, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact .inl ⟨rfl, emit_rs_discovery emitted⟩
      | false =>
        cases Library.ok_inj ran
        exact .inr ⟨rfl, rfl, rfl, rfl⟩

end LinkEffect
