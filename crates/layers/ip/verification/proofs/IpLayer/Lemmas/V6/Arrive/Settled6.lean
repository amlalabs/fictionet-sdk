import IpLayer.Lemmas.V6.Arrive.Joins6

/-! # An IPv6 fragment that fits its datagram

`Joining6.filled`: the slot matches the reassembly with the fragment, so the datagram waits or is whole. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables host : HostConfig} {q : Whole.State} {t : Nat}
  {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
  {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data head : Slice U8} {group : Bool}
  {r r0 r1 r2 r3 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {before : List (Key × Reassembly)}
  {slots slots2 slots3 : Slice reasm.Slot} {octets octets2 octets3 : Slice U8} {k : Key} {base : Reassembly}

/-- A datagram that is whole had a reassembly before: a last fragment is not the first, and the first has more behind it. -/
theorem Joining6.had
    (j : Joining6 mem tables host q t group p h at_f (gatherKey h f) r r0 i before slots octets k base)
    (a : Arrived6 host p h at_f f start from_ data)
    (whole : ∃ n z, Finished (joined6 host (wire p.val) at_f.val h.field.val group base) n z) :
    ∃ old, (k, old) ∈ q.reasm := by
  rcases j.old with old | ⟨-, open_, none_⟩
  · exact ⟨base, old⟩
  obtain ⟨n, z, last, -, zero⟩ := whole
  have first : fragOffset (wire p.val) at_f.val = 0 := by
    by_contra later
    simp [joined6, none_, zeroIf6, piece6, later] at zero
  simp [joined6, open_, piece6, (a.first first).1] at last

/-- The fragments of the joined reassembly have data. -/
theorem Joining6.nonempty
    (j : Joining6 mem tables host q t group p h at_f (gatherKey h f) r r0 i before slots octets k base)
    (a : Arrived6 host p h at_f f start from_ data) :
    ∀ x ∈ (joined6 host (wire p.val) at_f.val h.field.val group base).fragments, x.start < x.finish := fun x member => by
  rcases List.mem_append.mp member with old | new
  · exact j.stored.2.1 x old
  · rw [List.mem_singleton.mp new, a.piece.start_eq, a.piece.finish]; have := a.some_; omega

/-- A table whose slot `i` matches the joined reassembly: the datagram waits, or it is whole. -/
theorem Joining6.settled
    (j : Joining6 mem tables host q t group p h at_f (gatherKey h f) r r0 i before slots octets k base)
    (a : Arrived6 host p h at_f f start from_ data)
    (apart : ¬ ∃ g ∈ base.fragments, Overlap (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) g)
    (stored : ∀ z, (joined6 host (wire p.val) at_f.val h.field.val group base).zero = some z →
      V6ZeroStored (protocolConfig6 tables) z ∧ destination6 z.header = destination6 (wire p.val))
    (within : i.val < slots.val.length) (wf : ReasmWf mem r3) (count : r3.count = r0.count)
    (data_max : r3.data_max = r0.data_max) (holding : r3.holding = r0.holding) (earliest : r3.earliest = r0.earliest)
    (slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r3.slots = ok slots3)
    (memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r3.memory = ok octets3)
    (long_s : slots3.length = slots.length) (long_o : octets3.length = octets.length)
    (slots_other : ∀ n (inn : n < slots3.val.length), n ≠ i.val →
      slots3.val[n]'inn = slots.val[n]'(by simp only [Slice.length] at long_s; omega))
    (octets_other : ∀ n, n ≠ i.val → ∀ pos, slotBase r0.data_max.val n ≤ pos → pos < slotBase r0.data_max.val (n + 1) →
      octets3.val[pos]? = octets.val[pos]?)
    (within3 : i.val < slots3.val.length) (gathers : (slots3.val[i.val]'within3).phase = .Gathering)
    (deadline : (slots3.val[i.val]'within3).deadline = (slots.val[i.val]'within).deadline)
    (keyed : (slots3.val[i.val]'within3).key = gatherKey h f)
    (turn : (slots3.val[i.val]'within3).turn = (slots.val[i.val]'within).turn)
    (matches_ : SlotMatches tables r0.data_max.val octets3 i.val (slots3.val[i.val]'within3) k
      (joined6 host (wire p.val) at_f.val h.field.val group base)) :
    ∃ whole, reasm.Reassembly.complete mem r3 i = ok whole ∧
      Keeps6 mem tables host q t (wire p.val) group at_f.val h.field.val r (if whole then some i else none) r3 :=
  (j.joins apart).settles j.table j.unfinished
    (j.keep_eq _ ▸ j.gathering.written _ r3 slots3 octets3 wf count data_max earliest slots_ref memory_ref long_s long_o
      slots_other (fun _ _ => ⟨by rw [gathers]; rfl, deadline, keyed, turn, matches_⟩) octets_other)
    (count.trans j.count) (data_max.trans j.data_max) (holding.trans j.holding) j.key_eq
    ⟨fun z zero => (stored z zero).1, j.nonempty a, fun z zero source destination ident same => by
      rw [(stored z zero).2]; exact (Key.v6.inj (j.key_eq.symm.trans same)).2.1⟩
    (j.had a) (count ▸ j.gathering.inside) slots_ref memory_ref within3 gathers (by rw [keyed])
    (by rw [data_max]; exact matches_)

/-- The end and the ECN code fit: `v6.join` keeps the headers of a first fragment, and looks whether the datagram is whole. -/
theorem Joining6.filled {end_ total : Usize} {ecn : U8} {reach : Usize}
    (j : Joining6 mem tables host q t (cast != .Unicast) p h at_f (gatherKey h f) r r0 i before slots octets k base)
    (a : Arrived6 host p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (apart : ¬ ∃ g ∈ base.fragments, Overlap (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) g)
    (within : i.val < slots.val.length) (end_val : end_.val = start.val + data.length)
    (room : start.val + data.length ≤ r0.data_max.val) (fits : JoinFits mem p f start data i r1 r2)
    (filled : Filled6 mem r0 r2 i start end_ data slots slots2 octets octets2 within
      (joined6 host (wire p.val) at_f.val h.field.val (cast != .Unicast) base) total ecn reach) :
    ∃ whole r3, v6.join mem r1 i .In f h cast head = ok (whole, r3) ∧
      Keeps6 mem tables host q t (wire p.val) (cast != .Unicast) at_f.val h.field.val r (if whole then some i else none) r3 := by
  obtain ⟨gathers, keyed⟩ := j.gathering.gathers within
  have old := j.matches_ within
  have held := old.gathering gathers
  have piece := a.piece
  have aligned := j.gathering.inv.wf.dataMaxAligned
  have long_s : slots2.length = slots.length := by simp only [Slice.length, filled.wrote, List.length_set]
  have within2 : i.val < slots2.val.length := by simp only [Slice.length] at long_s; omega
  have own : slots2.val[i.val]'within2 =
      { slots.val[i.val]'within with total := total, ecn := ecn, reach := reach } := by
    simp only [filled.wrote, List.getElem_set_self]
  by_cases first : start = 0#usize ∧ (slots.val[i.val]'within).head = 0#usize
  · obtain ⟨first, unheaded⟩ := first
    have start_zero : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).start = 0 := by rw [piece.start_eq, first]; rfl
    have offset : fragOffset (wire p.val) at_f.val = 0 := by
      have : 8 * fragOffset (wire p.val) at_f.val = 0 := start_zero
      omega
    obtain ⟨more, inspect, headed, shift⟩ := a.first offset
    have none_ : base.zero = none := held.head_zero_iff.mp (by rw [unheaded]; rfl)
    obtain ⟨-, -, data_val, data_len⟩ := a.reads.within
    rw [piece.from_eq] at data_val data_len
    have zero_val : (0#usize : Usize).val = 0 := rfl
    obtain ⟨r3, slots3, octets3, post⟩ := v6_gather_keep_zero_spec mem tables host cast p h at_f from_ f a.position a.near
      piece.from_eq a.headed a.within a.end_eq a.field a.well.2.1 a.addressed piece.next inspect headed shift data head
      first a.reads heads data_val data_len i r0 r1 r2 fits (by omega) (gatherKey h f) rfl k j.gathering.key_eq
      (joined6 host (wire p.val) at_f.val h.field.val (cast != .Unicast) base)
      (by simp only [joined6, none_, zeroIf6, start_zero, ↓reduceIte])
      (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) start_zero
      (by rw [piece.finish, first, zero_val, Nat.zero_add]) more rfl (List.mem_append_right _ List.mem_cons_self)
      slots octets slots2 octets2 aligned within gathers keyed unheaded filled.wf
      (by rw [filled.count]; exact j.gathering.inside) filled.count filled.data_max filled.earliest filled.holding
      filled.slots_ref filled.memory_ref long_s filled.long total ecn reach
      (by have := filled.reaches; omega) filled.wrote
      (fun pos below => by
        rw [filled.data pos below, end_val, first]
        simp only [zero_val, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero])
      filled.others filled.total_last filled.reach_eq filled.fragments_ok filled.last_held filled.blocks filled.data_held
      filled.ecn_eq filled.unmixed base (by rw [j.gathering.key_eq]; exact old)
      (fun part member => by cases part <;> first | exact rfl | (exfalso; revert member; decide))
    have within3 : i.val < slots3.val.length := by have := post.slots_len; simp only [Slice.length] at this; omega
    obtain ⟨gathers3, deadline3, keyed3, turn3⟩ := post.slot_at within3
    obtain ⟨whole, complete, keeps⟩ := j.settled a apart
      (fun z zero => ⟨j.native ▸ post.zero_stored z zero, post.zero_destination z zero⟩) within post.wf post.count
      post.data_max post.holding post.earliest post.slots_ok post.memory_ok post.slots_len post.memory_len
      (post.slots_other post.slots_len) post.memory_other within3 gathers3 deadline3 keyed3 turn3 (post.slot_matches within3)
    exact ⟨whole, r3, post.run complete, keeps⟩
  · have later (zero : base.zero = none) : (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val).start ≠ 0 := fun at_zero =>
      first ⟨UScalar.eq_of_val_eq (piece.start_eq.symm.trans at_zero),
        UScalar.eq_of_val_eq (held.head_zero_iff.mpr zero)⟩
    have same : (joined6 host (wire p.val) at_f.val h.field.val (cast != .Unicast) base).zero = base.zero := by
      cases zero : base.zero with
      | some z => simp only [joined6, zero]
      | none => simp only [joined6, zero, zeroIf6, later zero, ↓reduceIte]
    obtain ⟨whole, complete, keeps⟩ := j.settled a apart
      (fun z zero => by
        rw [same] at zero
        exact ⟨j.stored.1 z zero, j.stored.2.2 z zero _ _ _ j.key_eq⟩)
      within filled.wf filled.count filled.data_max filled.holding filled.earliest filled.slots_ref filled.memory_ref long_s
      filled.long (fun n _ other => by simp only [filled.wrote, List.getElem_set_ne (Ne.symm other)]) filled.others within2
      (by rw [own]; exact gathers) (by rw [own]) (by rw [own]; exact keyed) (by rw [own])
      (v6_gather_nonfirst_slot_match tables r0 i start end_ total reach ecn (gatherKey h f) k base
        (joined6 host (wire p.val) at_f.val h.field.val (cast != .Unicast) base)
        (piece6 (wire p.val) (limit6 (wire p.val)) at_f.val) slots slots2 octets octets2 j.gathering.inside within within2
        j.gathering.slices.memory_fit filled.long aligned rfl gathers keyed old j.stored.2.1 apart piece.start_eq
        (piece.finish.trans end_val.symm) (by have := a.some_; omega) rfl rfl rfl rfl same later own filled.headers
        (fun pos below => by
          split_ifs with inn
          · rfl
          · rw [filled.data pos below, ite_eq_right inn])
        filled.total_last filled.reach_eq filled.fragments_ok filled.last_held filled.blocks filled.data_held filled.ecn_eq
        filled.unmixed)
    refine ⟨whole, r2, v6_join_later a.reads heads fits (fun zero => ?_) complete, keeps⟩
    obtain ⟨x, run, value⟩ := ok_of_spec (Slice.index_usize_spec slots2 i within2)
    exact ⟨slots2, x, filled.slots_ref, run, by
      rw [value, own]; exact fun no => first ⟨zero, no⟩⟩

end IpLayerV6
