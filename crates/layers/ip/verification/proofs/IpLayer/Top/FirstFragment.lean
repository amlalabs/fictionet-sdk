import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V4.Reasm.PlaceIpv4
import IpLayer.Lemmas.V4.SlotFor4
import IpLayer.Top.Idle

/-! # The first fragment an idle IP takes

An idle IP with a free slot keeps the first fragment of a datagram, and then has a timer: the
datagram is given up when its rest does not come (RFC 791 3.2, RFC 1122 3.3.2). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire IpLayerReassemble IpLayerV4
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `v4.fragment` reads of an IPv4 fragment with data that is not the first and not the last of
its datagram: `start` is where its octets belong. -/
structure MiddleFragment (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header) (start : Usize) (data : Slice U8) : Prop where
  taken : v4.taken_ingress p = ok (some h)
  more : h.more_fragments = true
  offset : (do let i ← lift (UScalar.cast .Usize h.fragment_offset); i * 8#usize) = ok start
  octets : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
    { start := h.header_len, «end» := h.total_len } = ok data
  aligned : data.length % 8 = 0
  carries : data.length ≠ 0
  later : start ≠ 0#usize

private theorem active_wake {slots : List reasm.Slot} {sl : reasm.Slot} (here : sl ∈ slots)
    (active : sl.phase.isActive = true) : minWake slots U64.max ≠ U64.max := fun never => by
  rw [(minWake_eq_max_iff slots).mp never sl here] at active
  cases active

private theorem one_code (code : Nat) : ((0 ||| 2 ^ (code % 4)) &&& 9) ≠ 9 := by
  have small : code % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize code % 4 = c at small ⊢
  interval_cases c <;> decide

theorem takes_fragment {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {cfg : HostConfig} (inv : ReasmInv mem cfg s.reasm []) (unheld : s.reasm.holding = s.reasm.count)
    (settled : s.host.icmp.len.val ≤ s.host.icmp.most.val) (free : 0 < s.reasm.count.val) (half : s.host.config.reassembly_timeout_ms.val ≤ U64.max / 2)
    {p data : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {start : Usize} (fragment : MiddleFragment p h start data)
    (fits : start.val + data.length ≤ s.reasm.data_max.val) (now : U64) (link : fictionet_interface_packets.LinkCast) :
    ∃ r, v4.fragment mem s now link p =
        ok (.Done, { s with host := { s.host with now := if now > s.host.now then now else s.host.now }, reasm := r }) ∧
      r.earliest ≠ core.num.U64.MAX := by
  let eff : U64 := if now > s.host.now then now else s.host.now
  have clock : (if now > s.host.now then ok now else ok s.host.now) = ok eff := by dsimp only [eff]; split <;> rfl
  let key : reasm.Key :=
    { source := core.convert.num.FromU128U32.from h.source, destination := core.convert.num.FromU128U32.from h.destination,
      id := core.convert.num.FromU32U16.from h.identification, version := .V4, protocol := h.protocol }
  have canon : KeyCanonical key := by
    refine ⟨?_, ?_, ?_⟩
    · change (h.source.bv.setWidth 128).toNat < 2 ^ 32
      rw [BitVec.toNat_setWidth]; exact lt_of_le_of_lt (Nat.mod_le _ _) h.source.bv.isLt
    · change (h.destination.bv.setWidth 128).toNat < 2 ^ 32
      rw [BitVec.toNat_setWidth]; exact lt_of_le_of_lt (Nat.mod_le _ _) h.destination.bv.isLt
    · change (h.identification.bv.setWidth 32).toNat < 2 ^ 16
      rw [BitVec.toNat_setWidth]; exact lt_of_le_of_lt (Nat.mod_le _ _) h.identification.bv.isLt
  have startLe : data.length ≤ s.reasm.data_max.val := by omega
  have big := inv.wf.dataMaxBound
  have whole := inv.wf.dataMaxAligned
  have startPos : 0 < start.val := Nat.pos_of_ne_zero fun zero => fragment.later (UScalar.eq_of_val_eq zero)
  obtain ⟨multiple, multipleRun, multipleIff⟩ := Library.ok_of_spec (core.num.Usize.is_multiple_of.spec (Slice.len data) 8#usize)
  have multipleTrue : multiple = true := multipleIff.mpr (by simpa [Slice.len_val] using fragment.aligned)
  obtain ⟨room, roomRun, roomEq, _⟩ := Library.ok_of_spec (UScalar.sub_spec (x := s.reasm.data_max) (y := Slice.len data) startLe)
  obtain ⟨stop, stopRun, stopEq⟩ := Library.ok_of_spec (UScalar.add_spec (x := start) (y := Slice.len data)
    (by rw [UScalar.max_USize_eq]; change start.val + data.length ≤ _; scalar_tac))
  have stopEq : stop.val = start.val + data.length := stopEq
  -- nothing of this datagram is held, so nothing expires
  obtain ⟨_, _, found, find⟩ := reasm_find_spec mem cfg s.reasm [] key inv canon
  have absent : found = s.reasm.count := UScalar.eq_of_val_eq (Nat.le_antisymm find.le_count (Nat.le_of_not_lt fun lt => by
    obtain ⟨_, _, slot⟩ := find.found lt
    exact absurd slot.mem (List.not_mem_nil)))
  have expire : Ip.expire_key mem s key eff = ok s := by
    rw [IpLayerExpire.expire_key_run mem s key eff found find.ok_eq, ite_eq_left absent]
    exact IpLayerExpire.ip_expire_empty inv eff
  -- a slot opens
  obtain ⟨idx, r0, slot⟩ := v4_slot_for_spec mem cfg s.reasm [] key eff s.host.config.reassembly_timeout_ms inv canon unheld
    (by omega) half
  have ne : idx ≠ s.reasm.count := fun same => by
    obtain ⟨_, here, _⟩ := (slot.no_slot same).2
    cases here
  have lt : idx.val < s.reasm.count.val :=
    lt_of_le_of_ne slot.idx_le fun same => ne (UScalar.eq_of_val_eq same)
  have lt0 : idx.val < r0.count.val := by rw [slot.count]; exact lt
  obtain ⟨qr0, inv0, opened, gathered⟩ := slot.slot lt
  let begun : FictionetSpec.Ip.Host.Reassembly :=
    { first := eff.val, deadline := eff.val + s.host.config.reassembly_timeout_ms.val, fragments := []
      last := none, zero := none, abandoned := false }
  have fresh : qr0 = [(keyOf key, begun)] := by
    rcases opened with ⟨_, _, no, _⟩ | ⟨_, is⟩
    · cases no
    · simp only [List.length_nil, Nat.not_le.mpr free, ↓reduceIte, List.nil_append] at is
      exact is
  obtain ⟨ss0, bs0, slices0⟩ := inv0.wf.memSlices
  obtain ⟨len0, q, at0⟩ := gathered ss0 bs0 slices0.slots_ref slices0.memory_ref
  have emptyQ : q.fragments = [] ∧ q.last = none := by
    have here := at0.mem
    rw [fresh, List.mem_singleton] at here
    rw [(Prod.mk.inj here).2]
    exact ⟨rfl, rfl⟩
  have content := at0.slot_matches.gathering at0.phase_gathering
  have unknown : (ss0.val[idx.val]'len0).total = reasm.UNKNOWN := by
    rcases content.total_last with ⟨is, _⟩ | ⟨_, no⟩
    · exact is
    · rw [emptyQ.2] at no; cases no
  have unmarked : (ss0.val[idx.val]'len0).ecn.val = 0 := by rw [content.ecn_eq, emptyQ.1]; rfl
  have timed : r0.earliest ≠ core.num.U64.MAX := fun never => by
    have least := (inv0.matchSlices ss0 bs0 slices0.slots_ref slices0.memory_ref).1
    refine active_wake (List.mem_take_iff_getElem.mpr ⟨idx.val, by omega, rfl⟩) (by rw [at0.phase_gathering]; rfl)
      (least.symm.trans ?_)
    rw [never]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  -- it takes the fragment
  obtain ⟨b1, r1, ends⟩ := reasm_ends_spec mem r0 idx stop true inv0.wf lt0 (by rw [slot.data_max]; omega)
    (fun ss read len => by rw [slices0.slots_ref, Result.ok.injEq] at read; subst read; exact at0.phase_gathering)
  obtain ⟨ss1, _, slices1⟩ := ends.wf.memSlices
  obtain ⟨okay1, same1⟩ := ((ends.slots_after ss0 ss1 slices0.slots_ref slices1.slots_ref).2 len0).1 rfl
  obtain rfl : b1 = true := okay1.mpr (.inl unknown)
  obtain ⟨b2, r2, mark⟩ := reasm_mark_ecn_spec mem r1 idx (h.tos &&& 3#u8) ends.wf (by rw [ends.count_eq]; exact lt0)
  obtain ⟨ss2, _, slices2⟩ := mark.wf.memSlices
  have len1 : idx.val < ss1.val.length := by rw [same1]; exact len0
  obtain ⟨ecn, ecnEq, same2, okay2⟩ := (mark.slots_after ss1 ss2 slices1.slots_ref slices2.slots_ref).2 len1
  have at1 : ss1.val[idx.val]'len1 = ss0.val[idx.val]'len0 := by simp only [same1]
  obtain rfl : b2 = true := okay2.mpr (by rw [ecnEq, at1, unmarked]; exact one_code _)
  have len2 : idx.val < ss2.val.length := by rw [same2, List.length_set]; exact len1
  have at2 : ss2.val[idx.val]'len2 = { ss0.val[idx.val]'len0 with ecn } := by
    simp only [same2, List.getElem_set_self, at1]
  have memory2 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r2.memory = ok bs0 := by
    rw [mark.memory_eq, ends.memory_eq]; exact slices0.memory_ref
  have lt2 : idx.val < r2.count.val := by rw [mark.count_eq, ends.count_eq]; exact lt0
  have max2 : r2.data_max = s.reasm.data_max := by rw [mark.data_max_eq, ends.data_max_eq, slot.data_max]
  obtain ⟨placed, r3, place⟩ := place_ipv4_spec mem r2 idx start stop data bs0 mark.wf lt2 stopEq (by rw [max2]; omega) memory2
    (fun ss read len => by rw [slices2.slots_ref, Result.ok.injEq] at read; subst read; rw [at2]; exact at0.phase_gathering)
    (fun ss read len => by rw [slices2.slots_ref, Result.ok.injEq] at read; subst read; rw [at2]; exact .inl unknown)
  have clear : ∀ b, b < ceilDiv8 (start.val + data.length) → bs0.val[slotBlocksOff r2.data_max.val idx.val + b]? ≠ some 1#u8 := by
    intro b below marked
    have inside : b < r0.data_max.val / 8 := by
      rw [slot.data_max]; unfold ceilDiv8 at below; omega
    rw [show r2.data_max = r0.data_max by rw [max2, slot.data_max]] at marked
    obtain ⟨_, here, _⟩ := (content.blocks_marked b inside).mp marked
    rw [emptyQ.1] at here; cases here
  obtain ⟨rfl, wf3, count3, wake3, open3⟩ : placed = .In ∧ ReasmWf mem r3 ∧ r3.count = r2.count ∧ r3.earliest = r2.earliest ∧
      ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss → ∀ (len : idx.val < ss.val.length),
        (ss.val[idx.val]'len).phase = .Gathering ∧ (ss.val[idx.val]'len).total = reasm.UNKNOWN := by
    cases place.branch with
    | repeated _ _ =>
      refine ⟨rfl, mark.wf, rfl, rfl, fun ss read len => ?_⟩
      rw [slices2.slots_ref, Result.ok.injEq] at read; subst read; rw [at2]
      exact ⟨at0.phase_gathering, unknown⟩
    | tried _ placement =>
      obtain ⟨ss3, bs3, slices3⟩ := placement.wf.memSlices
      have at3 {reach : Usize} (is : ss3.val = ss2.val.set idx.val { ss2.val[idx.val]'len2 with reach }) :
          ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok ss → ∀ (len : idx.val < ss.val.length),
            (ss.val[idx.val]'len).phase = .Gathering ∧ (ss.val[idx.val]'len).total = reasm.UNKNOWN := by
        intro ss read len
        rw [slices3.slots_ref, Result.ok.injEq] at read; subst read
        simp only [is, List.getElem_set_self, at2]
        exact ⟨at0.phase_gathering, unknown⟩
      obtain ⟨overlap, _, written⟩ := placement.on_data (Nat.pos_of_ne_zero fragment.carries) ss2 bs0 ss3 bs3
        slices2.slots_ref memory2 slices3.slots_ref slices3.memory_ref
      have in_ : placed = .In := by
        cases placed with
        | In => rfl
        | Overlap => obtain ⟨_, b, _, below, marked⟩ := overlap.mp rfl; exact absurd marked (clear b below)
      obtain ⟨_, _, slots, _⟩ := written in_
      obtain ⟨_, _, is⟩ := slots len2
      exact ⟨in_, placement.wf, placement.count_eq, placement.earliest_eq, at3 is⟩
  obtain ⟨ss3, bs3, slices3⟩ := wf3.memSlices
  obtain ⟨len3, b3, complete, whole3⟩ := reasm_complete_spec mem r3 idx wf3 (by rw [count3]; exact lt2)
    (fun ss read len no => by rw [(open3 ss read len).1] at no; cases no) ss3 bs3 slices3.slots_ref slices3.memory_ref
  obtain rfl : b3 = false := by
    cases b3 with
    | false => rfl
    | true => exact absurd (open3 ss3 slices3.slots_ref len3).2 (whole3.mp rfl).2.1
  refine ⟨r3, ?_, by rw [wake3, mark.earliest_eq, ends.earliest_eq]; exact timed⟩
  obtain ⟨offset, offsetRun, startRun⟩ := Library.bind_ok_inv fragment.offset
  have within : ¬ Slice.len data > s.reasm.data_max := not_lt.mpr startLe
  have below : ¬ start > room := not_lt.mpr (by change start.val ≤ room.val; rw [roomEq]; change _ ≤ _ - data.length; omega)
  unfold v4.fragment
  rw [fragment.taken, Std.bind_ok]
  dsimp only
  rw [offsetRun, Std.bind_ok, startRun, Std.bind_ok, fragment.octets, Std.bind_ok, multipleRun, Std.bind_ok, multipleTrue]
  simp only [not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, within, roomRun, Std.bind_ok, below, clock,
    stopRun, lift]
  have expireRun : Ip.expire_key mem s key eff = ok s := expire
  have opened : idx ≠ r0.count := by rw [slot.count]; exact ne
  have slotRun : v4.slot_for mem s.reasm key eff s.host.config.reassembly_timeout_ms = ok (idx, r0) := slot.run
  have placed : Ip.unplaced mem s key = ok false := by
    obtain ⟨kept, waits, kept_val⟩ := IpEffect.waiting_eq mem s.host.icmp
    have none_ : ¬ kept > 0#usize := not_lt.mpr (by change kept.val ≤ 0; omega)
    unfold Ip.unplaced
    rw [waits, Std.bind_ok, ite_eq_right none_]
  rw [expireRun, Std.bind_ok]
  simp only [core.slice.Slice.is_empty, fragment.carries, decide_false, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [placed]
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [slotRun]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, opened, fragment.more, ends.ok_eq, mark.ok_eq, place.run, Bool.false_eq_true,
    ↓reduceIte, fragment.later, complete]
  rfl

#print axioms takes_fragment

end IpLayerTop
