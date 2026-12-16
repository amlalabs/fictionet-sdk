import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedKeeps
import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedOctets
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Receive.Octets

/-! # The frames the Link writes have the address set now

Every writer reads the address at the time of the write. What was owed before a setting is written
after it with the new address. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState StackGlue.Poll.StationKeeps StackGlue.Poll.StationOctets

set_option autoImplicit false

namespace StackGlue.Poll

local notation "emit" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem
local notation "wrap" => Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem

private theorem write_arp_head {link : ArrayLink} {arp : ArpOut} {out out' : Slice U8}
    (h : Link.write_arp Mem link arp out = ok out') : frameSource out' = link.address.val := by
  unfold Link.write_arp at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨out1, hw, h⟩ := Library.bind_ok_inv h
  have long := (header_octets hw)
  iterate 6 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨out2, ho, h⟩ := Library.bind_ok_inv h
  have second : out2.length = out1.length ∧ out2.val.take 14 = out1.val.take 14 := by
    cases o with
    | none => rw [← Library.ok_inj ho]; exact ⟨rfl, rfl⟩
    | some _ =>
      obtain ⟨_, _, ho⟩ := Library.bind_ok_inv ho
      obtain ⟨⟨_, _⟩, h0, ho⟩ := Library.bind_ok_inv ho
      obtain ⟨⟨_, _, s6⟩, _, ho⟩ := Library.bind_ok_inv ho
      rw [← Library.ok_inj ho]
      obtain ⟨_, _, _, put⟩ := range_back h0
      rw [header_value] at put
      refine ⟨(Counted.len_index_mut_range h0).2.2 s6, ?_⟩
      rw [put, take_setSlice (Nat.le_refl _) (by change 14 ≤ out1.length; omega)]
  obtain ⟨i, at_, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h1, h⟩ := Library.bind_ok_inv h
  obtain ⟨s5, _, h⟩ := Library.bind_ok_inv h
  rw [← Library.ok_inj h]
  obtain ⟨_, _, put⟩ := from_back h1
  have past : 14 ≤ i.val := by
    have sum := UScalar.add_equiv HEADER ARP_LEN
    rw [at_] at sum
    have := sum.2.1
    rw [header_value] at this
    omega
  refine header_then hw (Eq.trans ?_ second.2)
  rw [put, take_setSlice past (by change 14 ≤ out2.length; omega)]

private theorem emit_dad_head {l l' : ArrayLink} {now : U64} {idx : Usize} {out out' : Slice U8}
    (h : discovery.Link.emit_dad Mem l now idx out = ok (l', out')) : frameSource out' = l.address.val := by
  unfold discovery.Link.emit_dad at h
  iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  iterate 6 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  rw [← (Library.ok_pair_inj h).2]
  exact header_then hw (from_header_keeps h0 s2)

private theorem emit_rs_head {l l' : ArrayLink} {now : U64} {out out' : Slice U8}
    (h : discovery.Link.emit_rs Mem l now out = ok (l', out')) : frameSource out' = l.address.val := by
  unfold discovery.Link.emit_rs at h
  iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, b0⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨s1, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨out2, _⟩, hBr, h⟩ := Library.bind_ok_inv h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  have hEq : out2 = out' := (Library.ok_pair_inj h).2
  have hOut2 : out2 = b0 s1 := by
    split at hBr
    · obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      exact (Library.ok_pair_inj hBr).1.symm
    · exact (Library.ok_pair_inj hBr).1.symm
  rw [← hEq, hOut2]
  exact header_then hw (from_header_keeps h0 s1)

private theorem emit_ns_head {l l' : ArrayLink} {now : U64} {place : Usize} {out out' : Slice U8}
    (h : discovery.Link.emit_ns Mem l now place out = ok (l', out')) : frameSource out' = l.address.val := by
  unfold discovery.Link.emit_ns at h
  iterate 3 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨e, _, _⟩, _, h⟩ := Library.bind_ok_inv h
  dsimp only at h
  obtain ⟨_, hw, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, b0⟩, h0, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨out2, _⟩, hBr, h⟩ := Library.bind_ok_inv h
  iterate 4 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  have hEq : out2 = out' := (Library.ok_pair_inj h).2
  have hOut2 : out2 = b0 s2 := by
    cases hReach : e.reach with
    | Incomplete | Reachable | Delay | Probe =>
      simp only [hReach] at hBr
      obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      obtain ⟨_, _, hBr⟩ := Library.bind_ok_inv hBr
      exact (Library.ok_pair_inj hBr).1.symm
    | Stale =>
      simp only [hReach] at hBr
      exact (Library.ok_pair_inj hBr).1.symm
  rw [← hEq, hOut2]
  exact header_then hw (from_header_keeps h0 s2)

private theorem write_nd_ready_head {l l' : ArrayLink} {now : U64} {out out' : Slice U8} {wrote : Bool}
    (h : discovery.Link.write_nd_ready Mem l now out = ok (wrote, l', out')) :
    (wrote = true ∧ frameSource out' = l.address.val) ∨ (wrote = false ∧ out' = out ∧ l' = l) := by
  unfold discovery.Link.write_nd_ready at h
  obtain ⟨dad, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨_, _⟩, sent, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .inl ⟨rfl, emit_dad_head sent⟩
  · obtain ⟨ns, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨⟨_, _⟩, sent, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      exact .inl ⟨rfl, emit_ns_head sent⟩
    · obtain ⟨rs, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨⟨_, _⟩, sent, h⟩ := Library.bind_ok_inv h
        cases Library.ok_inj h
        exact .inl ⟨rfl, emit_rs_head sent⟩
      · cases Library.ok_inj h
        exact .inr ⟨rfl, rfl, rfl⟩

private theorem write_request_head {l l' : ArrayLink} {out out' : Slice U8}
    (h : Link.write_request Mem l out = ok (l', out')) : out' = out ∨ frameSource out' = l.address.val := by
  unfold Link.write_request at h
  obtain ⟨at', _, h⟩ := Library.bind_ok_inv h
  obtain ⟨count, _, h⟩ := Library.bind_ok_inv h
  split at h
  · exact .inl (Library.ok_pair_inj h).2.symm
  · iterate 7 obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, hArp, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    rw [← (Library.ok_pair_inj h).2]
    exact .inr (write_arp_head hArp)

/-- What `emit` does while a record is owed: it takes the first and writes it. -/
private theorem emit_owed {link after : ArrayLink} {now : U64} {before octets : Slice U8}
    (owes : link.owed_len ≠ 0#usize) (ran : emit link now before = ok (after, octets)) :
    ∃ owed, Link.pop_owed Mem (advancedLink link now) 0#usize = ok (owed, after) ∧
      (∀ packet, owed = .Arp packet → Link.write_arp Mem after packet before = ok octets) ∧
      ∀ message, owed = .Nd message → ∃ mid body part back,
        write_header before message.to after.address IPV6 = ok mid ∧
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) mid
          { start := HEADER } = ok (body, back) ∧
        ndwire.write message after.address body = ok part ∧ octets = back part := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at ran
  rw [advance_eq, Std.bind_ok, ite_eq_right (show ¬ (advancedLink link now).owed_len = 0#usize from owes)] at ran
  obtain ⟨⟨owed, popped⟩, first, ran⟩ := Library.bind_ok_inv ran
  cases owed with
  | Arp packet =>
    obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨_, first, fun _ same => (by cases same; exact wrote), fun _ same => by cases same⟩
  | Nd message =>
    obtain ⟨mid, hw, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨body, back⟩, h0, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨part, wrote, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨_, first, (fun _ same => by cases same), fun _ same => by
      cases same; exact ⟨mid, body, part, back, hw, h0, wrote, rfl⟩⟩

private theorem popped_address {link after : ArrayLink} {now : U64} {owed : Owed}
    (first : Link.pop_owed Mem (advancedLink link now) 0#usize = ok (owed, after)) :
    after.address = link.address := (pop_owed_station_same first).1

/-- What the Link owes is written with the address set now, whenever it was queued. -/
theorem emit_owed_station {link after : ArrayLink} {now : U64} {before octets : Slice U8}
    (owes : link.owed_len ≠ 0#usize) (ran : emit link now before = ok (after, octets)) :
    frameSource octets = link.address.val := by
  obtain ⟨owed, first, arp, nd⟩ := emit_owed owes ran
  rw [← popped_address first]
  cases owed with
  | Arp packet => exact write_arp_head (arp packet rfl)
  | Nd message =>
    obtain ⟨mid, body, part, back, hw, h0, _, rfl⟩ := nd message rfl
    exact header_then hw (from_header_keeps h0 part)

/-- `emit` writes a frame with the address set now, or leaves the buffer as it was. -/
theorem emit_station {link after : ArrayLink} {now : U64} {before octets : Slice U8}
    (ran : emit link now before = ok (after, octets)) :
    octets = before ∨ frameSource octets = link.address.val := by
  by_cases owes : link.owed_len = 0#usize
  · unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at ran
    rw [advance_eq, Std.bind_ok, ite_eq_left (show (advancedLink link now).owed_len = 0#usize from owes)] at ran
    obtain ⟨⟨wrote, mid, out1⟩, ready, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    rcases write_nd_ready_head ready with ⟨rfl, source⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at ran
      rw [← (Library.ok_pair_inj ran).2]
      exact .inr source
    · simp only [Bool.false_eq_true, ↓reduceIte] at ran
      exact write_request_head (l := advancedLink link now) ran
  · exact .inr (emit_owed_station owes ran)

/-- An ARP packet owed goes out with the address set now as its sender, too. -/
theorem emit_owed_arp_station {link popped after : ArrayLink} {now : U64} {before octets : Slice U8}
    {packet : ArpOut} (owes : link.owed_len ≠ 0#usize)
    (first : Link.pop_owed Mem (LinkEffect.advancedLink link now) 0#usize = ok (.Arp packet, popped))
    (minimum : before.val.length = 60) (ran : emit link now before = ok (after, octets)) :
    frameSource octets = link.address.val ∧ (octets.val.drop 22).take 6 = link.address.val := by
  refine ⟨emit_owed_station owes ran, ?_⟩
  obtain ⟨owed, again, arp, _⟩ := emit_owed owes ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (first.symm.trans again)
  obtain ⟨out', wrote, _, octetsEq⟩ := LinkLayerArp.write_arp_spec popped packet before minimum
  cases Library.ok_inj (wrote.symm.trans (arp packet rfl))
  rw [← popped_address first]
  apply LinkLayerReceive.map_ofWire_inj
  have cut := congrArg (fun l => (l.drop 22).take 6) octetsEq
  simp only [← List.map_drop, ← List.map_take] at cut
  rw [cut, LinkLayerArp.arp_header_bytes, macOf_toList, macOf_toList]
  have d : (if packet.operation = 1#u16 then BROADCAST else packet.target_link).val.length = 6 :=
    (if packet.operation = 1#u16 then BROADCAST else packet.target_link).property
  have a : popped.address.val.length = 6 := popped.address.property
  have k : (core.num.U16.to_be_bytes ARP).val.length = 2 := (core.num.U16.to_be_bytes ARP).property
  simp [_root_.Link.Arp.bytes, _root_.Link.u16, List.drop_append, d, a, k]

/-- A Neighbor Discovery message owed is encoded with the address set now. -/
theorem emit_owed_nd_station {link popped after : ArrayLink} {now : U64} {before octets : Slice U8}
    {message : ndwire.NdOut} (owes : link.owed_len ≠ 0#usize)
    (first : Link.pop_owed Mem (LinkEffect.advancedLink link now) 0#usize = ok (.Nd message, popped))
    (ran : emit link now before = ok (after, octets)) :
    ∃ body packet : Slice U8, ndwire.write message link.address body = ok packet ∧
      octets.val = message.to.val ++ link.address.val ++ (core.num.U16.to_be_bytes IPV6).val ++ packet.val := by
  obtain ⟨owed, again, _, nd⟩ := emit_owed owes ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (first.symm.trans again)
  obtain ⟨mid, body, part, back, hw, h0, wrote, rfl⟩ := nd message rfl
  rw [popped_address first] at hw wrote
  refine ⟨body, part, wrote, ?_⟩
  have to_ : message.to.val.length = 6 := message.to.property
  have own : link.address.val.length = 6 := link.address.property
  have kind : (core.num.U16.to_be_bytes IPV6).val.length = 2 := (core.num.U16.to_be_bytes IPV6).property
  rw [body_octets h0 (nd_body_length wrote), (header_octets hw).2.2, List.take_append_of_le_length (by simp [to_, own, kind]),
    List.take_of_length_le (by simp [to_, own, kind])]

/-- IP's packet gets a header with the address set now. -/
theorem wrap_resolved_station {link after : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {neighbour : Std.Array U8 6#usize}
    {before octets : Slice U8} (ethernet : link.medium = .Ethernet)
    (ran : Link.wrap_resolved Mem link now request neighbour before = ok (after, octets)) :
    frameSource octets = link.address.val := by
  cases wrap_resolved_to_run Mem ran with
  | bare ip => rw [ethernet] at ip; cases ip
  | v4 _ _ _ write => exact header_source write
  | v6 _ _ wrapped _ write =>
    rw [header_source write]
    unfold Link.wrapping6 at wrapped
    obtain ⟨_, moved, wrapped⟩ := Library.bind_ok_inv wrapped
    obtain ⟨_, -, wrapped⟩ := Library.bind_ok_inv wrapped
    rw [(sending6_station_same wrapped).1, (advance_later moved).address]

/-- On bare IP the packet goes as it is. -/
theorem wrap_resolved_frame {link after : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {neighbour : Std.Array U8 6#usize}
    {before octets : Slice U8}
    (ran : Link.wrap_resolved Mem link now request neighbour before = ok (after, octets)) :
    octets = before ∨ frameSource octets = link.address.val := by
  cases medium : link.medium with
  | Ethernet => exact .inr (wrap_resolved_station medium ran)
  | Ip =>
    cases wrap_resolved_to_run Mem ran with
    | bare _ => exact .inl rfl
    | v4 eth _ _ _ => rw [medium] at eth; cases eth
    | v6 eth _ _ _ _ => rw [medium] at eth; cases eth

/-- A packet wrapped has the address set now, or was left as it was: bare IP, or no neighbour. -/
theorem wrap_station {link after : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {before octets : Slice U8}
    (ran : wrap link now request before = ok (after, octets)) :
    octets = before ∨ frameSource octets = link.address.val := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at ran
  obtain ⟨⟨medium, bare⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · exact .inl (Library.ok_pair_inj ran).2.symm
  · obtain ⟨⟨found, mid⟩, asked, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases found with
    | none => exact .inl (Library.ok_pair_inj ran).2.symm
    | some neighbour =>
      have same : mid.address = link.address := (destination_for_send_later asked).address
      rw [← same]
      exact wrap_resolved_frame ran

#print axioms emit_owed_station
#print axioms emit_station
#print axioms emit_owed_arp_station
#print axioms emit_owed_nd_station
#print axioms wrap_resolved_station
#print axioms wrap_station

end StackGlue.Poll
