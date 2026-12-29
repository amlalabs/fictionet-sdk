import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Step.Told

/-! # The destination of an IPv4 next hop is its station -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLearn LinkEffect LinkStationSend

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem hop_value (hop : Std.Array U8 4#usize) {x0 x1 x2 x3 : U8} (octets : hop.val = [x0, x1, x2, x3]) :
    (core.num.U32.from_be_bytes hop).val = x0.val * 2 ^ 24 + x1.val * 2 ^ 16 + x2.val * 2 ^ 8 + x3.val := by
  rw [CodecMeaning.u32_from_be_bytes, octets]
  simp only [Wire.beNat, List.foldl_cons, List.foldl_nil]
  omega

/-- What `Link::destination_for_send` answers for an IPv4 next hop. -/
theorem LinkTold.station {told : List (Nat × List U8)} {s s_ : lm.State} (h : LinkTold told s)
    {hop : Std.Array U8 4#usize} {mac : Std.Array U8 6#usize}
    (ran : Link.destination_for_send lm.mem s (.V4 hop) = ok (some mac, s_)) :
    Station told s (core.num.U32.from_be_bytes hop) mac.val := by
  have rows := h.rows
  have coherent := h.called.choose_spec.ready.2.1.1
  have hint := coherent.hint_ok
  obtain ⟨slot, slotted⟩ : ∃ slot, Link.destination_slot lm.mem s (.V4 hop) = ok (some mac, slot) := by
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept slotted _ => exact ⟨_, slotted⟩
    | remembered slotted _ _ => exact ⟨_, slotted⟩
  obtain ⟨x0, x1, x2, x3, octets⟩ : ∃ x0 x1 x2 x3, hop.val = [x0, x1, x2, x3] := by
    match eq : hop.val, hop.property with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  have value := hop_value hop octets
  have b0 : x0.val < 256 := by scalar_tac
  have b1 : x1.val < 256 := by scalar_tac
  have b2 : x2.val < 256 := by scalar_tac
  have b3 : x3.val < 256 := by scalar_tac
  unfold Station
  by_cases group : (core.num.U32.from_be_bytes hop).val / 2 ^ 28 = 14
  · rw [ite_eq_left group]
    have cold : Link.cached_link lm.mem s (core.num.U32.from_be_bytes hop) s.now = ok none := by
      obtain ⟨found, run, held⟩ := ok_of_spec
        (cached_link_spec lm.mem s s.neighbours.to_slice hint (core.num.U32.from_be_bytes hop) s.now)
      cases found with
      | none => exact run
      | some link =>
        obtain ⟨n, member, resolved, is, live, _⟩ := held link rfl
        exact absurd (.inl (is ▸ group)) (rows n (by simpa using member) ⟨resolved, live⟩).1
    have limited : core.num.U32.from_be_bytes hop ≠ core.num.U32.MAX := fun eq => by
      rw [eq] at group
      exact absurd group (by decide)
    have answer := destination_slot_v4_group lm.mem s hop (by simp only [octets, List.getElem_cons_zero]; omega)
      limited cold
    rw [slotted, ok.injEq, Prod.mk.injEq, Option.some.injEq] at answer
    rw [answer.1]
    have low : (x1 &&& 127#u8).val = x1.val % 128 := by
      rw [UScalar.val_and]
      exact Nat.and_two_pow_sub_one_eq_mod x1.val 7
    change List.map _ [_, _, _, _, _, _] = _
    simp only [octets, List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.map_nil,
      low, List.cons.injEq, and_true, value]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> omega
  · rw [ite_eq_right group]
    by_cases linkLocal : core.num.U32.from_be_bytes hop = LINK_LOCAL_BROADCAST
    · rw [destination_slot_link_local lm.mem s hop linkLocal, ok.injEq, Prod.mk.injEq, Option.some.injEq] at slotted
      rw [ite_eq_left (.inr (.inr (by rw [linkLocal, link_local_broadcast_eq]; rfl))), ← slotted.1,
        LinkEffect.broadcast_eq]
      rfl
    obtain ⟨_, run, _, arms⟩ := ok_of_spec (destination_slot_v4_spec lm.mem s s.neighbours.to_slice (mem_nb_ref _)
      s.ipv4_broadcasts.to_slice rfl coherent.used_le hint hop)
    obtain rfl := Library.ok_inj (run.symm.trans slotted)
    have arm := arms mac rfl
    have all_ (is : IsIpv4Broadcast s.ipv4_broadcasts.to_slice s.broadcasts_len (hop.val.map _root_.Link.ofWire)) :
        ToAll s (core.num.U32.from_be_bytes hop) := by
      rcases is with ones | ⟨other, same, broadcast⟩
      · have ones : hop.val = [255#u8, 255#u8, 255#u8, 255#u8] := LinkLayerReceive.map_ofWire_inj ones
        exact .inl (by rw [hop_value hop ones]; rfl)
      · obtain rfl : hop = other := Std.Array.ext _ _ (LinkLayerReceive.map_ofWire_inj same)
        rcases broadcast with ones | directed | is
        · exact (broadcast_iff.mp (.inl ones)).imp_right .inl
        · exact (broadcast_iff.mp (.inr (by simpa only [Array.val_to_slice] using directed))).imp_right .inl
        · exact absurd is linkLocal
    have single : ¬ (hop.val.getD 0 0#u8).val / 16 = 14 := by
      simp only [octets, List.getD_cons_zero]
      omega
    by_cases all : ToAll s (core.num.U32.from_be_bytes hop)
    · rw [ite_eq_left all]
      rcases arm with ⟨_, rfl⟩ | ⟨multicast, _⟩ | ⟨n, member, is, resolved, live, _⟩
      · rw [LinkEffect.broadcast_eq]
        rfl
      · exact absurd multicast single
      · have listed := all.imp_right fun rest => rest.resolve_right fun eq =>
          linkLocal (UScalar.eq_of_val_eq (by rw [eq, link_local_broadcast_eq]; rfl))
        exact absurd (.inr (is ▸ listed)) (rows n (by simpa using member) ⟨resolved, live⟩).1
    · rw [ite_eq_right all]
      rcases arm with ⟨broadcast, _⟩ | ⟨multicast, _⟩ | ⟨n, member, is, resolved, live, link⟩
      · exact absurd (all_ broadcast) all
      · exact absurd multicast single
      · have member : n ∈ s.neighbours.val := by simpa using member
        have pair := (rows n member ⟨resolved, live⟩).2
        rw [is, link] at pair
        exact ⟨n, member, is, ⟨resolved, live⟩, by rw [link], pair⟩

/-- A change of the hint alone changes no station. -/
theorem station_of_frame {told : List (Nat × List U8)} {s s_ : lm.State} {hop : U32} {station : List U8}
    (frame : s_ = { s with neighbour_hint := s_.neighbour_hint }) (h : Station told s_ hop station) :
    Station told s hop station := by
  rw [frame] at h
  exact h

end LinkLayerTop
