import IpLayer.Lemmas.Reassemble.PlaceWriteStep
import IpLayer.Lemmas.V6.Arrive.Joining6
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero
import IpLayer.Lemmas.V6.Arrive.V6GatherPiece

/-! # The end and the ECN code of an IPv6 fragment

Once the data of a fragment is in its slot, `v6.join` looks at its end and its ECN code. `Joining6.fits`: they do not fit
the other fragments and the slot is freed, or they do and the slot is `Filled6`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The table `r'` is `r0` with the fragment in the slot `i`, whose end, ECN codes and reach are those of `entry`. Only the
headers of a first fragment are not kept yet. -/
structure Filled6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r0 r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i start end_ : Usize) (data : Slice U8)
    (slots slots' : Slice reasm.Slot) (octets octets' : Slice U8) (within : i.val < slots.val.length) (entry : Reassembly)
    (total : Usize) (ecn : U8) (reach : Usize) : Prop where
  wf : ReasmWf mem r'
  count : r'.count = r0.count
  data_max : r'.data_max = r0.data_max
  holding : r'.holding = r0.holding
  earliest : r'.earliest = r0.earliest
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r'.slots = ok slots'
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r'.memory = ok octets'
  wrote : slots'.val = slots.val.set i.val { slots.val[i.val]'within with total := total, ecn := ecn, reach := reach }
  long : octets'.length = octets.length
  headers : ∀ pos, slotBase r0.data_max.val i.val ≤ pos → pos < slotBase r0.data_max.val i.val + 128 →
    octets'.val[pos]? = octets.val[pos]?
  data : ∀ pos < r0.data_max.val, octets'.val[slotBase r0.data_max.val i.val + 128 + pos]? =
    if start.val ≤ pos ∧ pos < end_.val then data.val[pos - start.val]?
    else octets.val[slotBase r0.data_max.val i.val + 128 + pos]?
  others : ∀ j, j ≠ i.val → ∀ pos, slotBase r0.data_max.val j ≤ pos → pos < slotBase r0.data_max.val (j + 1) →
    octets'.val[pos]? = octets.val[pos]?
  reaches : end_.val ≤ reach.val
  total_last : (total = reasm.UNKNOWN ∧ entry.last = none) ∨ (total ≠ reasm.UNKNOWN ∧ entry.last = some total.val)
  reach_eq : reach.val = entry.reach
  fragments_ok : ∀ f ∈ entry.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ r0.data_max.val ∧ f.ecn < 4 ∧
    (f.more = false → entry.last = some f.finish)
  last_held : ∀ n, entry.last = some n → ∃ f ∈ entry.fragments, f.more = false ∧ f.finish = n
  blocks : ∀ b < r0.data_max.val / 8, octets'.val[slotBlocksOff r0.data_max.val i.val + b]? = some 1#u8 ↔
    ∃ f ∈ entry.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish
  data_held : ∀ pos, (∃ f ∈ entry.fragments, f.start ≤ pos ∧ pos < f.finish) → ∃ f ∈ entry.fragments, ∃ u : U8,
    octets'.val[slotBase r0.data_max.val i.val + 128 + pos]? = some u ∧ f.byteAt pos = some (UInt8.ofBitVec u.bv)
  ecn_eq : ecn.val = (entry.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0
  unmixed : ecn.val &&& 9 ≠ 9

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tables host : HostConfig} {q : Whole.State} {t : Nat}
  {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
  {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data head : Slice U8} {group : Bool}
  {r r0 r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {i : Usize} {before : List (Key × Reassembly)}
  {slots : Slice reasm.Slot} {octets : Slice U8} {k : Key} {base : Reassembly}

/-- A fragment that ends past a final one, whichever of the two came last, makes the datagram unfit. -/
private theorem unfit_past {entry : Reassembly} {last extra : Fragment} (final_mem : last ∈ entry.fragments)
    (final : last.more = false) (mem : extra ∈ entry.fragments) (past : last.finish < extra.finish) : Unfit6 entry :=
  .inr ⟨last, extra, ⟨final_mem, final, mem, past⟩⟩

/-- ECN codes 0 and 3 in one datagram make it unfit. -/
private theorem unfit_mixed {entry : Reassembly} {ecn : Nat}
    (codes : ecn = (entry.fragments.map Fragment.ecn).foldl (fun acc x => acc ||| 2 ^ x) 0) (mixed : ecn &&& 9 = 9) :
    Unfit6 entry := by
  have bits : ecn.testBit 0 = true ∧ ecn.testBit 3 = true := by
    by_contra apart; exact (mark_ecn_bit_iff ecn).mpr apart mixed
  rw [codes, testBit_fold, testBit_fold] at bits
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at bits
  exact .inl fun ⟨_, _, ce, _⟩ => (ce bits.2).1 bits.1

theorem Joining6.fits (j : Joining6 mem tables host q t group p h at_f (gatherKey h f) r r0 i before slots octets k base)
    (a : Arrived6 host p h at_f f start from_ data) (heads : HeadReads p h at_f from_ data head)
    (room : start.val + data.length ≤ r0.data_max.val) (within : i.val < slots.val.length)
    (placed : PlaceExcPost mem r0 i start data .Refused .In r1) :
    (∃ r2, v6.join mem r1 i .In f h cast head = ok (false, r2) ∧
      Next6 mem tables r q.reasm r2 (q.reasm.filter fun e => decide (e.1 ≠ k)) ∧
      Unfit6 (joined6 host (wire p.val) at_f.val h.field.val group base)) ∨
    ∃ r2 slots2 octets2 end_ total ecn reach, end_.val = start.val + data.length ∧ JoinFits mem p f start data i r1 r2 ∧
      Filled6 mem r0 r2 i start end_ data slots slots2 octets octets2 within
        (joined6 host (wire p.val) at_f.val h.field.val group base) total ecn reach := by
  obtain ⟨gathers, keyed⟩ := j.gathering.gathers within
  have slices := j.gathering.slices
  have inside := j.gathering.inside
  have held := (j.matches_ within).gathering gathers
  have piece := a.piece
  have wf0 := j.gathering.inv.wf
  set g := piece6 (wire p.val) (limit6 (wire p.val)) at_f.val with g_def
  have new_mem : g ∈ (joined6 host (wire p.val) at_f.val h.field.val group base).fragments :=
    List.mem_append_right _ List.mem_cons_self
  have old_mem : ∀ x ∈ base.fragments, x ∈ (joined6 host (wire p.val) at_f.val h.field.val group base).fragments :=
    fun _ => List.mem_append_left _
  obtain ⟨end_, end_run, end_val⟩ := ok_of_spec (UScalar.add_spec (x := start) (y := Slice.len data) (by
    have := r0.data_max.hBounds; have := Slice.len_val data; scalar_tac))
  have end_val : end_.val = start.val + data.length := end_val
  obtain ⟨slots1, octets1, slices1⟩ := placed.wf.memSlices
  obtain ⟨-, -, filled⟩ := placed.on_data a.some_ slots octets slots1 octets1 slices.slots_ref slices.memory_ref
    slices1.slots_ref slices1.memory_ref
  obtain ⟨long_s, long_o, wrote, headers, written, marked, others⟩ := filled rfl
  obtain ⟨reach, reach_val, wrote⟩ := wrote within
  have within1 : i.val < slots1.val.length := by simp only [Slice.length] at long_s; omega
  have own1 : slots1.val[i.val]'within1 = { slots.val[i.val]'within with reach := reach } := by
    simp only [wrote, List.getElem_set_self]
  have own1_of : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss →
      ∀ inn : i.val < ss.val.length, ss.val[i.val]'inn = { slots.val[i.val]'within with reach := reach } := fun ss read inn => by
    obtain rfl := Library.ok_inj (slices1.slots_ref.symm.trans read); exact own1
  have inside1 : i.val < r1.count.val := by rw [placed.count_eq]; exact inside
  by_cases below : (slots.val[i.val]'within).total = reasm.UNKNOWN ∨ end_.val ≤ (slots.val[i.val]'within).total.val
  case neg =>
    -- The end lies below the known end.
    obtain ⟨known, past⟩ := not_or.mp below
    have past := Nat.lt_of_not_le past
    obtain ⟨r2, ends⟩ := reasm_ends_bad_spec mem r1 i end_ f.more placed.wf inside1 fun ss read inn => by
      rw [own1_of ss read inn]; exact ⟨known, past⟩
    obtain ⟨slots2, octets2, slices2⟩ := ends.wf.memSlices
    obtain rfl := Library.ok_inj (slices1.memory_ref.symm.trans (ends.memory_eq ▸ slices2.memory_ref))
    obtain ⟨r3, freed, next⟩ := j.freed ends.wf (ends.count_eq.trans placed.count_eq)
      (ends.data_max_eq.trans placed.data_max_eq) (ends.holding_eq.trans placed.holding_eq) slices2.slots_ref slices2.memory_ref
      ((ends.slots_same _ _ slices1.slots_ref slices2.slots_ref).trans wrote) long_o others
    obtain ⟨old, old_in, final, finish⟩ := (j.matches_ within).lastWitness gathers _
      ((held.total_last.resolve_left fun no => known no.1).2)
    exact .inl ⟨r3, v6_join_past a.reads heads end_run ends.ok_eq freed, next,
      unfit_past (old_mem _ old_in) final new_mem (by rw [finish, piece.finish, ← end_val]; exact past)⟩
  have wf1 : ReasmWf mem r1 := placed.wf.toWf fun ss read inn => by
    rw [placed.data_max_eq, own1_of ss read inn]
    exact slotTotalOk_reach (slices.slot_wf i.val inside).totalBound (reach_val.trans (by rw [end_val])) below
  obtain ⟨fit, r2, ends⟩ := reasm_ends_spec mem r1 i end_ f.more wf1 inside1
    (by rw [placed.data_max_eq, end_val]; exact room) fun ss read inn => by rw [own1_of ss read inn]; exact gathers
  obtain ⟨slots2, octets2, slices2⟩ := ends.wf.memSlices
  obtain rfl := Library.ok_inj (slices1.memory_ref.symm.trans (ends.memory_eq ▸ slices2.memory_ref))
  obtain ⟨long_s2, after⟩ := ends.slots_after slots1 slots2 slices1.slots_ref slices2.slots_ref
  obtain ⟨on_more, on_last⟩ := after within1
  rw [own1] at on_more on_last
  dsimp only at on_more on_last
  cases fit with
  | false =>
    -- A final fragment ends before data that is held, or elsewhere than the known end.
    have last_ : f.more = false := by
      by_contra more
      exact Bool.false_ne_true ((on_more (by simpa using more)).1.mpr below)
    obtain ⟨iff_, same, -⟩ := on_last last_
    obtain ⟨r3, freed, next⟩ := j.freed (ends.wf.toExc _) (ends.count_eq.trans placed.count_eq)
      (ends.data_max_eq.trans placed.data_max_eq) (ends.holding_eq.trans placed.holding_eq) slices2.slots_ref slices2.memory_ref
      ((same rfl).trans wrote) long_o others
    refine .inl ⟨r3, v6_join_past a.reads heads end_run ends.ok_eq freed, next, ?_⟩
    have final : g.more = false := piece.more.trans last_
    have finish : g.finish = end_.val := piece.finish.trans end_val.symm
    by_cases behind : end_.val < (slots.val[i.val]'within).reach.val
    · rw [held.reach_eq] at behind
      obtain ⟨old, old_in, past⟩ := reach_gt_exists base.fragments end_.val behind
      exact unfit_past new_mem final (old_mem _ old_in) (by rw [finish]; exact past)
    have elsewhere : ¬ ((slots.val[i.val]'within).total = reasm.UNKNOWN ∨ (slots.val[i.val]'within).total = end_) :=
      fun same => Bool.false_ne_true (iff_.mpr ⟨same, by omega⟩)
    obtain ⟨known, other⟩ := not_or.mp elsewhere
    obtain ⟨old, old_in, old_final, old_finish⟩ := (j.matches_ within).lastWitness gathers _
      ((held.total_last.resolve_left fun no => known no.1).2)
    have apart : (slots.val[i.val]'within).total.val ≠ end_.val := fun same => other (UScalar.eq_of_val_eq same)
    exact unfit_past new_mem final (old_mem _ old_in) (by
      have := below.resolve_left known; rw [finish, old_finish]; omega)
  | true =>
    obtain ⟨total, wrote2, total_last⟩ : ∃ total : Usize,
        slots2.val = slots.val.set i.val { slots.val[i.val]'within with total := total, reach := reach } ∧
        ((total = reasm.UNKNOWN ∧ (joined6 host (wire p.val) at_f.val h.field.val group base).last = none) ∨
          (total ≠ reasm.UNKNOWN ∧ (joined6 host (wire p.val) at_f.val h.field.val group base).last = some total.val)) := by
      cases more : f.more with
      | true =>
        exact ⟨_, (on_more more).2.trans wrote, by simpa only [joined6, piece.more, more, ↓reduceIte] using held.total_last⟩
      | false =>
        obtain ⟨set_, known⟩ := (on_last more).2.2 rfl
        exact ⟨end_, by rw [set_, wrote, List.set_set], .inr ⟨known, by
          simp only [joined6, piece.more, more, Bool.false_eq_true, ↓reduceIte, piece.finish, end_val]⟩⟩
    have within2 : i.val < slots2.val.length := by simp only [Slice.length] at long_s2; omega
    obtain ⟨code, code_run, code_val, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read p (by
      have := a.position; have := a.headed; have := a.within; omega))
    obtain ⟨clean, r3, mark⟩ := reasm_mark_ecn_spec mem r2 i code ends.wf (by rw [ends.count_eq]; exact inside1)
    obtain ⟨slots3, octets3, slices3⟩ := mark.wf.memSlices
    obtain rfl := Library.ok_inj (slices2.memory_ref.symm.trans (mark.memory_eq ▸ slices3.memory_ref))
    obtain ⟨-, after3⟩ := mark.slots_after slots2 slots3 slices2.slots_ref slices3.slots_ref
    obtain ⟨ecn, ecn_val, wrote3, clean_iff⟩ := after3 within2
    have wrote3 : slots3.val =
        slots.val.set i.val { slots.val[i.val]'within with total := total, ecn := ecn, reach := reach } := by
      simp only [wrote3, wrote2, List.getElem_set_self, List.set_set]
    have code_eq : g.ecn = code.val := by
      rw [code_val, g_def]; unfold ecnField; simp [piece6, wire]
    have code_small : code.val < 4 :=
      code_eq ▸ (Nat.mod_lt _ (by decide) : byteAt (wire p.val) 1 / 16 % 4 < 4)
    have codes : ecn.val =
        ((joined6 host (wire p.val) at_f.val h.field.val group base).fragments.map Fragment.ecn).foldl
          (fun acc x => acc ||| 2 ^ x) 0 := by
      simp only [wrote2, List.getElem_set_self] at ecn_val
      rw [ecn_val, held.ecn_eq, Nat.mod_eq_of_lt code_small, ← code_eq]
      simp only [joined6, List.map_append, List.map_singleton, foldl_or_append_singleton, g_def]
    have count := mark.count_eq.trans (ends.count_eq.trans placed.count_eq)
    have data_max := mark.data_max_eq.trans (ends.data_max_eq.trans placed.data_max_eq)
    have holding := mark.holding_eq.trans (ends.holding_eq.trans placed.holding_eq)
    cases clean with
    | false =>
      obtain ⟨r4, freed, next⟩ := j.freed (mark.wf.toExc _) count data_max holding slices3.slots_ref slices3.memory_ref wrote3
        long_o others
      refine .inl ⟨r4, v6_join_mixed a.reads heads end_run ends.ok_eq code_run mark.ok_eq freed, next, unfit_mixed codes ?_⟩
      by_contra apart
      exact Bool.false_ne_true (clean_iff.mpr apart)
    | true =>
      have nonempty : start.val < end_.val := by have := a.some_; omega
      have octets_in : ∀ pos < r0.data_max.val, octets1.val[slotBase r0.data_max.val i.val + 128 + pos]? =
          if start.val ≤ pos ∧ pos < end_.val then data.val[pos - start.val]?
          else octets.val[slotBase r0.data_max.val i.val + 128 + pos]? := fun pos below => by
        rw [end_val]; exact written pos below
      obtain ⟨fragments_ok, reach_eq, last_held, blocks, data_held⟩ :=
        v6_gather_piece held ((j.matches_ within).lastWitness gathers)
          (r := joined6 host (wire p.val) at_f.val h.field.val group base) rfl rfl a.aligned piece.aligned piece.start_eq
          (piece.finish.trans end_val.symm) piece.bytes (code_eq ▸ code_small) end_val (end_val ▸ room)
          (fun final => ((on_last (piece.more.symm.trans final)).1.mp rfl).1) (reach_val.trans (by rw [end_val]))
          (fun b below => by rw [marked b below, end_val]; simp only [← end_val, nonempty, true_and]) octets_in
      exact .inr ⟨r3, slots3, octets1, end_, total, ecn, reach, end_val,
        ⟨end_, code, r2, end_run, ends.ok_eq, code_run, mark.ok_eq⟩,
        { wf := mark.wf, count, data_max, holding
          earliest := mark.earliest_eq.trans (ends.earliest_eq.trans placed.earliest_eq)
          slots_ref := slices3.slots_ref, memory_ref := slices3.memory_ref, wrote := wrote3, long := long_o, headers
          data := octets_in, others, reaches := by rw [reach_val, end_val]; exact Nat.le_max_right _ _
          total_last, reach_eq, fragments_ok, last_held, blocks, data_held, ecn_eq := codes, unmixed := clean_iff.mp rfl }⟩

end IpLayerV6
