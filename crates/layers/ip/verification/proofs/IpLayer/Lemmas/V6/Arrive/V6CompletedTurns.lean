import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Lemmas.V6.Arrive.V6FragmentHeaderRead
import IpLayer.Lemmas.V6.Arrive.V6GatherMoves
import IpLayer.Lemmas.V6.Arrive.V6JoinFresh
import IpLayer.Lemmas.V6.Field.DecodeFragmentProps

/-! # How often a packet made from fragments can be a fragment itself

Each turn of `v6.completed` ends one datagram and finishes another that was there before: one fragment finishes
no new one (`v6_join_fresh`). So it takes at most as many turns as the table has slots. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {now : U64} {i j : Usize}

theorem reasm_mark_count {start stop : Usize} (ran : reasm.Reassembly.mark mem r i start stop = ok r') :
    r'.count = r.count := by
  walk ran r'
  unfold reasm.Reassembly.mark
  answer_steps
  all_goals rfl

theorem reasm_place_count {start : Usize} {data : Slice U8} {overlaps : reasm.Overlaps} {b : reasm.Placed}
    (ran : reasm.Reassembly.place mem r i start data overlaps = ok (b, r')) : r'.count = r.count := by
  suffices all : ∀ out, reasm.Reassembly.place mem r i start data overlaps = ok out → out.2.count = r.count from all _ ran
  unfold reasm.Reassembly.place
  answer_steps
  all_goals first
    | rfl
    | (have marked := reasm_mark_count ‹reasm.Reassembly.mark mem _ i _ _ = ok _›; exact marked)

theorem reasm_bring_count {start from_ len : Usize} {b : reasm.Placed}
    (ran : reasm.Reassembly.bring mem r i start from_ len = ok (b, r')) : r'.count = r.count := by
  suffices all : ∀ out, reasm.Reassembly.bring mem r i start from_ len = ok out → out.2.count = r.count from all _ ran
  unfold reasm.Reassembly.bring
  answer_steps
  · rfl
  · have marked := reasm_mark_count ‹reasm.Reassembly.mark mem _ i _ _ = ok _›; exact marked

theorem reasm_ends_count {last : Usize} {more b : Bool}
    (ran : reasm.Reassembly.ends mem r i last more = ok (b, r')) : r'.count = r.count := by
  suffices all : ∀ out, reasm.Reassembly.ends mem r i last more = ok out → out.2.count = r.count from all _ ran
  unfold reasm.Reassembly.ends
  answer_steps
  all_goals rfl

theorem reasm_mark_ecn_count {code : U8} {b : Bool}
    (ran : reasm.Reassembly.mark_ecn mem r i code = ok (b, r')) : r'.count = r.count := by
  suffices all : ∀ out, reasm.Reassembly.mark_ecn mem r i code = ok out → out.2.count = r.count from all _ ran
  unfold reasm.Reassembly.mark_ecn
  answer_steps
  all_goals rfl

theorem reasm_keep_headers_count {headers : Slice U8} (ran : reasm.Reassembly.keep_headers mem r i headers = ok r') : r'.count = r.count := by
  walk ran r'
  unfold reasm.Reassembly.keep_headers
  answer_steps
  all_goals rfl

theorem reasm_abandon_count (ran : reasm.Reassembly.abandon mem r i = ok r') : r'.count = r.count := by
  walk ran r'
  unfold reasm.Reassembly.abandon
  answer_steps
  all_goals rfl

theorem v6_join_count (laws : MemLaws mem) {placed : reasm.Placed} {f : fictionet_proto_ip.ipv6.Fragment}
    {hd : fictionet_proto_ip.ipv6.Packet} {cast : fictionet_interface_packets.LinkCast} {head : Slice U8} {out}
    (ran : v6.join mem r i placed f hd cast head = ok out) : out.2.count = r.count := by
  suffices all : ∀ out, v6.join mem r i placed f hd cast head = ok out → out.2.count = r.count from all _ ran
  clear ran out
  unfold v6.join
  answer_steps
  all_goals
    repeat first
      | exact rfl
      | dsimp only
      | refine (reasm_free_slots laws (by assumption)).2.trans ?_
      | refine (reasm_ends_count (by assumption)).trans ?_
      | refine (reasm_mark_ecn_count (by assumption)).trans ?_
      | refine (reasm_keep_headers_count (by assumption)).trans ?_
      | refine (reasm_abandon_count (by assumption)).trans ?_

/-- An IPv6 datagram has the time of its own version. -/
theorem v6_fragment_slot_time {p : Slice U8} {hd : fictionet_proto_ip.ipv6.Packet} {at_f room : Usize}
    {f : fictionet_proto_ip.ipv6.Fragment} {key : reasm.Key} (read : v6.fragment_of p hd at_f room = ok (some (f, key))) :
    v6.REASSEMBLY_MS = slotTimeout 0#u64 key.version := by
  rw [v6_fragment_of_version read]; simp [slotTimeout, v6.REASSEMBLY_MS]

/-- The slot `v6.keep` names is one of the table. -/
theorem v6_keep_inside (laws : MemLaws mem) {cast : fictionet_interface_packets.LinkCast} {p : Slice U8}
    {hd : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} (ran : v6.keep mem ip now cast p hd at_f = ok (some i, ip')) :
    i.val < ip'.reasm.count.val := by
  unfold v6.keep at ran
  obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Library.ok_inj ran
  dsimp only at ran
  obtain ⟨eff, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ip1, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran
  obtain ⟨⟨to_, r1⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨some_, ran⟩
  · cases Library.ok_inj ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, r2⟩, place, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨b, r3⟩, join, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩ <;> cases Library.ok_inj ran
  rw [v6_fragment_slot_time read] at slot
  have found := v4_slot_for_slots laws slot
  have le := found.within
  rw [← found.count] at le
  dsimp only
  rw [v6_join_count laws join, reasm_place_count place]
  exact Nat.lt_of_le_of_ne le fun same => some_ (UScalar.eq_of_val_eq same)

/-- A Fragment header that the header check hands over is no atomic one. -/
theorem decoded_fragment_part {made : Slice U8} {hd : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
    {f : fictionet_proto_ip.ipv6.Fragment}
    (decoded : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made =
      ok (.Ok hd)) (tail : hd.tail = .Fragment at_f)
    (read : fictionet_proto_ip.ipv6.fragment_at made at_f = ok (some f)) : f.more = true ∨ f.offset.val ≠ 0 := by
  obtain ⟨-, -, offset, more, -, -⟩ := IpLayerV6.v6_fragment_header_read made at_f f read
  rw [offset, more]
  by_cases first : FictionetSpec.Ip.Host.fragOffset (wire made.val) at_f.val = 0
  · exact .inl ((IpLayerV6.decode_fragment_props
      { gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 0#u8, mtu := 0#usize, path_mtu_expiry_ms := (0#u64, 0#u64),
        reassembly_timeout_ms := 0#u64, any_ip := false, loopback := false,
        ipv4_id_key := Array.repeat 32#usize 0#u8 } [] ⟨[], [], []⟩ [] [] made hd at_f decoded tail).first_fragment first).1
  · exact .inr first

theorem v6_fragment_of_read {p : Slice U8} {hd : fictionet_proto_ip.ipv6.Packet} {at_f room : Usize}
    {f : fictionet_proto_ip.ipv6.Fragment} {key : reasm.Key} (ran : v6.fragment_of p hd at_f room = ok (some (f, key))) :
    fictionet_proto_ip.ipv6.fragment_at p at_f = ok (some f) := by
  suffices all : ∀ out, v6.fragment_of p hd at_f room = ok out → ∀ f key, out = some (f, key) →
      fictionet_proto_ip.ipv6.fragment_at p at_f = ok (some f) from all _ ran _ _ rfl
  unfold v6.fragment_of
  answer_steps
  all_goals (intro _ _ same; cases same; try assumption)

/-- A datagram that `v6.nested` finishes leaves fewer slots in use than there were, its own among them. -/
theorem v6_nested_fewer (laws : MemLaws mem) {made : Slice U8} {cast : fictionet_interface_packets.LinkCast}
    {hd : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
    (unit : reasm.Reassembly.unit mem ip.reasm i = ok made)
    (decoded : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made =
      ok (.Ok hd)) (tail : hd.tail = .Fragment at_f)
    (inside : i.val < ip.reasm.count.val) (used : SlotUsed mem ip.reasm.slots i.val)
    (ran : v6.nested mem ip now i cast hd at_f = ok (some j, ip')) :
    usedSlots mem ip'.reasm < usedSlots mem ip.reasm ∧ j.val < ip'.reasm.count.val := by
  unfold v6.nested at ran
  obtain ⟨_, read, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj (unit.symm.trans read)
  obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
  rename_i pair
  obtain ⟨f, key⟩ := pair
  have part := decoded_fragment_part decoded tail (v6_fragment_of_read read)
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨table, free, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ip1, expire, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran
  obtain ⟨⟨to_, r1⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have freed := reasm_free_lt laws inside used free
  have expired := (ip_expire_key_fewer laws expire).le
  dsimp only at expired
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨some_, ran⟩
  · cases Library.ok_inj ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, r2⟩, bring, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨b, r3⟩, join, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  rcases ite_inv ran with ⟨yes, ran⟩ | ⟨_, ran⟩ <;> cases Library.ok_inj ran
  rw [v6_fragment_slot_time read] at slot
  have found := v4_slot_for_slots laws slot
  have within : j.val < r1.count.val := by
    have le := found.within
    rw [← found.count] at le
    exact Nat.lt_of_le_of_ne le fun same => some_ (UScalar.eq_of_val_eq same)
  have edits := reasm_bring_slots laws bring
  have brought := reasm_bring_count bring
  have joined := v6_join_count laws join
  have live := edits.slotOf (found.used (found.count ▸ within))
  have fewer : SlotsFewer mem r1 r3 :=
    ⟨joined.trans brought, edits.kept.trans (v6_join_slots laws live join).1⟩
  have less := fewer.le
  refine ⟨?_, by dsimp only; rw [fewer.count]; exact within⟩
  dsimp only at freed ⊢
  rcases slot_for_used laws slot with found | none_
  · have := found.le
    omega
  · have no := v6_join_fresh laws part (reasm_bring_says laws none_ bring) join
    rw [yes] at no; cases no

/-- A turn of `v6.completed` that goes on leaves fewer slots in use than there were. -/
theorem v6_reassembled_fewer (laws : MemLaws mem) {a} (inside : i.val < ip.reasm.count.val)
    (used : SlotUsed mem ip.reasm.slots i.val) (ran : v6.reassembled mem ip now i = ok ((a, some j), ip')) :
    usedSlots mem ip'.reasm < usedSlots mem ip.reasm ∧ j.val < ip'.reasm.count.val := by
  unfold v6.reassembled at ran
  obtain ⟨slot, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, unit, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have same := reasm_unit_mut_slots unit
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, new⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨made, whole, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
    · obtain ⟨_, decoded, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · split at ran
        · split at ran
          · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
          · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
          · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
          · rename_i tail
            obtain ⟨⟨_, _⟩, nested, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
            obtain ⟨slots, count⟩ := same new
            have next := v6_nested_fewer laws whole decoded tail (by dsimp only; rw [count]; exact inside)
              (by dsimp only; rw [slots]; exact used) nested
            have alike : usedSlots mem (back new) = usedSlots mem ip.reasm := by
              unfold usedSlots usedAt; rw [slots, count]
            rwa [alike] at next
        · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran
      · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran

end IpLayerMoves
