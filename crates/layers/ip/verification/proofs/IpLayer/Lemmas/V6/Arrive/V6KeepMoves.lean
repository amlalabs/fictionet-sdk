import IpLayer.Lemmas.Arrive.FragmentSlot
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Lemmas.Reassemble.SlotCalls
import IpLayer.Lemmas.Reassemble.ReasmPlaceExc

/-! # What keeping an IPv6 fragment may do to IP

`v6.join`, `v6.keep` and `v6.nested`: the slot they name for a finished datagram is in use. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {now : U64} {cast : fictionet_interface_packets.LinkCast} {hd : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}

theorem reasm_bring_slots (laws : MemLaws mem) {i start from_ len : Usize} {b : reasm.Placed}
    (ran : reasm.Reassembly.bring mem r i start from_ len = ok (b, r')) : SlotsEdited mem r.slots r'.slots := by
  suffices all : ∀ out, reasm.Reassembly.bring mem r i start from_ len = ok out →
      SlotsEdited mem r.slots out.2.slots from all _ ran
  unfold reasm.Reassembly.bring
  answer_steps
  · exact .refl _
  · have edited := reasm_mark_slots laws ‹reasm.Reassembly.mark mem _ i _ _ = ok _›; exact edited

/-- A joined fragment changes the slot's record, or ends the slot; a datagram it finishes stays in its slot. -/
theorem v6_join_slots (laws : MemLaws mem) {i : Usize} {placed : reasm.Placed}
    {f : fictionet_proto_ip.ipv6.Fragment} {head : Slice U8} {version : reasm.Version} {out}
    (used : SlotOf mem r.slots i.val version)
    (ran : v6.join mem r i placed f hd cast head = ok out) :
    SlotsKept mem r.slots out.2.slots ∧ (out.1 = true → SlotOf mem out.2.slots i.val version) := by
  have zero_quote : ∀ {slots : Sl} {table : Slice reasm.Slot} {back : Slice reasm.Slot → Sl}
      {old : reasm.Slot} {put : reasm.Slot → Slice reasm.Slot} {zero : Usize} {next : U8} {quote : Array U8 8#usize},
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst.as_mut slots = ok (table, back) →
      Slice.index_mut_usize table i = ok (old, put) →
      SlotsEdited mem slots (back (put { old with zero, cast := cast, next, field := hd.field, zero_quote := quote })) :=
    fun taken index => slot_edited laws taken index ⟨rfl, rfl, rfl, rfl⟩ rfl
  have edited : ∀ {slots : Sl}, SlotsEdited mem r.slots slots →
      SlotsKept mem r.slots slots ∧ ∀ b : Bool, (b = true → SlotOf mem slots i.val version) :=
    fun edits => ⟨edits.kept, fun _ _ => edits.slotOf used⟩
  have ended : ∀ {slots : Sl} {b : Bool}, SlotsKept mem r.slots slots → b = false →
      SlotsKept mem r.slots slots ∧ (b = true → SlotOf mem slots i.val version) :=
    fun kept no => ⟨kept, fun yes => by rw [no] at yes; cases yes⟩
  refine (?_ : ∀ out, _ = Result.ok out → SlotsKept mem r.slots out.2.slots ∧
    (out.1 = true → SlotOf mem out.2.slots i.val version)) _ ran
  clear ran out
  unfold v6.join
  answer_steps
  all_goals first
    | exact ended (reasm_abandon_slots laws used.used (by assumption)) rfl
    | (refine ⟨(edited ?_).1, (edited ?_).2 _⟩ <;>
       (moves_back [reasm_ends_slots laws (by assumption), reasm_mark_ecn_slots laws (by assumption),
          reasm_keep_headers_slots laws (by assumption), zero_quote (by assumption) (by assumption)]
        done))
    | (refine ended (SlotsKept.trans (SlotsEdited.kept ?_) (reasm_free_slots laws (by assumption)).1) rfl
       moves_back [reasm_ends_slots laws (by assumption), reasm_mark_ecn_slots laws (by assumption)])

/-- The key of an IPv6 fragment is an IPv6 one. -/
theorem v6_fragment_of_version {p : Slice U8} {room : Usize} {f : fictionet_proto_ip.ipv6.Fragment} {key : reasm.Key}
    (ran : v6.fragment_of p hd at_f room = ok (some (f, key))) : key.version = .V6 := by
  suffices all : ∀ out, v6.fragment_of p hd at_f room = ok out → ∀ f key, out = some (f, key) → key.version = .V6 from
    all _ ran _ _ rfl
  unfold v6.fragment_of
  answer_steps
  all_goals (intro _ _ same; cases same; try rfl)

/-- What `v6.keep` and `v6.nested` leave: IP moved, at the time of the call, and a slot in use for a finished
IPv6 datagram. -/
structure KeptMoves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (out : Option Usize × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  moves : IpMoves mem now ip out.2
  used : ∀ i, out.1 = some i → SlotOf mem out.2.reasm.slots i.val .V6

theorem v6_keep_moves (laws : MemLaws mem) {p : Slice U8} {out}
    (ran : v6.keep mem ip now cast p hd at_f = ok out) : KeptMoves mem now ip out := by
  unfold v6.keep at ran
  obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · cases Library.ok_inj ran; exact ⟨.refl _, fun _ no => by cases no⟩
  rename_i pair
  obtain ⟨f, key⟩ := pair
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨eff, pick, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ip1, expire, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran
    exact ⟨(fragment_kept laws pick expire).1, fun _ no => by cases no⟩
  obtain ⟨⟨i, r⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨-, -, -, used, moved⟩ := fragment_slot laws pick expire (timeout := v6.REASSEMBLY_MS) (key := key)
    (by rw [v6_fragment_of_version read]; simp [slotTimeout, v6.REASSEMBLY_MS]) slot fun four => by cases (v6_fragment_of_version read).symm.trans four
  rcases ite_inv ran with ⟨none_, ran⟩ | ⟨some_, ran⟩
  · cases Library.ok_inj ran
    exact ⟨moved (.refl _), fun _ no => by cases no⟩
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, place, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨b, _⟩, join, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have edits := reasm_place_slots laws place
  obtain ⟨kept, live⟩ := v6_join_slots laws (edits.slotOf (used some_)) join
  rcases ite_inv ran with ⟨yes, ran⟩ | ⟨_, ran⟩ <;> cases Library.ok_inj ran
  · exact ⟨moved (edits.kept.trans kept), fun _ same => by cases same; exact v6_fragment_of_version read ▸ live yes⟩
  · exact ⟨moved (edits.kept.trans kept), fun _ no => by cases no⟩

theorem v6_nested_moves (laws : MemLaws mem) {i : Usize} {out}
    (ran : v6.nested mem ip now i cast hd at_f = ok out) (clock : ip.host.now.val = now.val) :
    KeptMoves mem now ip out := by
  unfold v6.nested at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨o, read, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨.of_kept (.refl _) (reasm_free_slots laws free).1, fun _ no => by cases no⟩
  rename_i pair
  obtain ⟨f, key⟩ := pair
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨table, free, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ip1, expire, ran⟩ := Library.bind_ok_inv ran
  have same : now = ip.host.now := UScalar.eq_of_val_eq clock.symm
  have pick : (if now > ip.host.now then ok now else ok ip.host.now) = ok now := by rw [← same]; exact ite_self _
  have freed : IpMoves mem now ip { ip with reasm := table } := .of_kept (.refl _) (reasm_free_slots laws free).1
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  rcases ite_inv ran with ⟨_, ran⟩ | ⟨_, ran⟩
  · cases Library.ok_inj ran
    exact ⟨freed.trans (fragment_kept (now := now) (ip := { ip with reasm := table }) laws pick expire).1, fun _ no => by cases no⟩
  obtain ⟨⟨to_, r⟩, slot, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨-, -, -, used, moved⟩ := fragment_slot (now := now) (ip := { ip with reasm := table }) laws pick expire
    (timeout := v6.REASSEMBLY_MS) (key := key)
    (by rw [v6_fragment_of_version read]; simp [slotTimeout, v6.REASSEMBLY_MS]) slot fun four => by cases (v6_fragment_of_version read).symm.trans four
  have at_now : ({ ip1.host with now := now } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) = ip1.host := by
    have first := (ip_expire_key_moves laws expire).host
    have low := first.clock
    have high := first.late
    dsimp only at low high
    have : ip1.host.now = now := UScalar.eq_of_val_eq (by omega)
    rw [← this]
  rw [at_now] at moved
  rcases ite_inv ran with ⟨none_, ran⟩ | ⟨some_, ran⟩
  · cases Library.ok_inj ran
    exact ⟨freed.trans (moved (.refl _)), fun _ no => by cases no⟩
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, bring, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨b, _⟩, join, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have edits := reasm_bring_slots laws bring
  obtain ⟨kept, live⟩ := v6_join_slots laws (edits.slotOf (used some_)) join
  rcases ite_inv ran with ⟨yes, ran⟩ | ⟨_, ran⟩ <;> cases Library.ok_inj ran
  · exact ⟨freed.trans (moved (edits.kept.trans kept)), fun _ same => by cases same; exact v6_fragment_of_version read ▸ live yes⟩
  · exact ⟨freed.trans (moved (edits.kept.trans kept)), fun _ no => by cases no⟩

end IpLayerMoves
