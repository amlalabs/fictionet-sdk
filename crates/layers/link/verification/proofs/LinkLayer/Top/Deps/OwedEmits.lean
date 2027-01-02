import LinkLayer.Effect.EmitSteps
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Step.Driven.Plan.Rest
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.EmitRun

/-! # The first frame owed goes

What `emit` writes when the host asks nothing at the link's clock: the ARP reply or the Neighbor Advertisement at the head of
the owed ring, as one event of the reading. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
  {now : U64}

/-- The frame `as_ref` and `index_usize` read at the start of the owed ring is the ring's first. -/
theorem owed_head (inv : StateInv c s q) (some_ : s.owed_len ≠ 0#usize) {places : Slice Owed} {item : Owed}
    (whole : lm.mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places)
    (read : Slice.index_usize places s.owed_start = ok item) :
    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[0]? = some item := by
  obtain rfl := Library.ok_inj ((mem_owed_ref s.owed).symm.trans whole)
  have size : s.owed.val.length = 8 := s.owed.property
  obtain ⟨_, again, value⟩ := Library.ok_of_spec (Slice.index_usize_spec s.owed.to_slice s.owed_start
    (by simpa [Slice.length, Array.val_to_slice, size] using inv.owed_start_lt))
  obtain rfl := Library.ok_inj (again.symm.trans read)
  have pos : 0 < s.owed_len.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
  unfold ringElems
  rw [List.getElem?_map, List.getElem?_range pos, Option.map_some, Nat.add_zero, Nat.mod_eq_of_lt inv.owed_start_lt,
    LinkStationSend.getD_eq _ _ _ (by rw [size]; exact inv.owed_start_lt)]
  simpa [Array.val_to_slice] using value.symm

variable {out : Slice U8}

private theorem reply_emits (inv : StateInv c s q) (timed : SolicitAtInv s) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (nd : NdIdle lm.mem s out) (arp : ArpIdle lm.mem s out) (some_ : s.owed_len ≠ 0#usize) {reply : ArpOut}
    (head : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[0]? = some (.Arp reply))
    (size : out.val.length = 60) :
    ∃ s' out' es q', EmitRun c s now q out s' out' es q' ∧ FramesNotDad c es := by
  have pos : 0 < s.owed_len.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
  obtain ⟨_, s', popped⟩ := pop_owed_spec s 0#usize inv.owed_start_lt inv.owed_len_le pos
  have split := popped.split
  have rest := popped.ring
  simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append, Nat.zero_add] at split rest
  rw [split] at head
  obtain rfl := Option.some.inj head
  have replies : owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
      reply :: owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) := by
    rw [rest]; conv_lhs => rw [split]
    simp [owedArps]
  have others : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [rest]; conv_rhs => rw [split]
    simp [owedNds]
  have owed := inv.owed_arp_rel
  rw [replies] at owed
  obtain ⟨o, after, is, after_, queue⟩ := List.forall₂_cons_left_iff.mp owed
  obtain ⟨out', request, written⟩ := arp_reply_step inv reply o is out size
  let q' : _root_.Link.Calls.State := { q with arp := { q.arp with owed := after } }
  have step : _root_.Link.Calls.Step c q (.station (.reply request (out'.val.map _root_.Link.ofWire))) q' :=
    LinkStep.station_iff.mpr ⟨{ q.arp with owed := after }, q.nd.missedDeadline,
      { station := LinkStationStep.reply_iff.mpr ⟨o, after, { owed_eq := queue, encodes := written.encodes, next := rfl }⟩,
        missed := rfl, next := rfl, ip_not_nd := nofun, medium := .inr inv.bareIp_false }⟩
  have address : s'.address = s.address := by rw [popped.frame]
  have inv' : StateInv c s' q' := by
    rw [popped.frame]
    exact LinkStateFrame.inv_frame inv [.owed, .owedStart, .owedLen] [.arpOwed] (by frame_same) (by frame_same) (by
      state_frame_rest
      case owedStartLt => exact popped.owed_start_lt
      case owedLenLe =>
        have := popped.owed_len_dec
        have := inv.owed_len_le
        change s'.owed_len.val ≤ 8
        omega
      case deferredNowFresh =>
        exact deferredNowFresh_of_sublist inv.deferred_now_fresh rfl rfl rfl fun _ there => others ▸ there
      case owedArpRel => exact after_
      case owedNdRel =>
        have held := inv.owed_nd_rel
        rw [← others] at held
        exact held)
  refine ⟨s', out', [_], q',
    { run := emit_of_steps lm.mem (by
        rw [advancedLink_at held]
        refine .owed nd arp some_ popped.run ?_
        change Link.write_arp lm.mem s' reply out = ok out'
        unfold Link.write_arp
        rw [address]
        exact written.run)
      out_len := written.out_len.trans size.symm
      runs := runs_single step
      below_nil := rfl, above_nil := rfl, up_nil := rfl, down_eq := rfl
      time_ok := by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
      plain := by simp [PlainFrame]
      inv := inv'
      solicit_at := solicitAtInv_of_rsFields (by rw [popped.frame]) timed
      clean := fun clean =>
        cleanAt_of_nd_eq clean le_rfl (nd_with_missed_false clean.1) clean.1 address others },
    fun e member _ _ _ _ _ _ _ _ is => by cases List.mem_singleton.mp member; cases is⟩

private theorem advertisement_emits (inv : StateInv c s q) (timed : SolicitAtInv s)
    (held : min now.val (U64.max - 1) ≤ s.now.val) (fresh : LinkDriven.AnycastOwedKept s)
    (nd : NdIdle lm.mem s out) (arp : ArpIdle lm.mem s out) (some_ : s.owed_len ≠ 0#usize) {message : ndwire.NdOut}
    (head : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[0]? = some (.Nd message))
    (size : ∃ packet, ndwire.packet_len message = ok packet ∧ out.val.length = 14 + packet.val) :
    ∃ s' out' es q', EmitRun c s now q out s' out' es q' ∧ FramesNotDad c es := by
  have pos : 0 < s.owed_len.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
  obtain ⟨s', out', _, _, _, _, _, _, q', went⟩ := LinkLayerNdWire.owed_na_emit_spec inv 0#usize out pos message head
    (fun t at_ => (fresh message (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? head, rfl⟩) t at_).imp_left
      Nat.le_of_lt_succ) size
  obtain ⟨_, _, popped⟩ := pop_owed_spec s 0#usize inv.owed_start_lt inv.owed_len_le pos
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (went.pop.symm.trans popped.run)
  obtain ⟨headed, header, run⟩ := Library.bind_ok_inv went.write
  obtain ⟨⟨body, back⟩, part, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨written, write, run⟩ := Library.bind_ok_inv run
  refine ⟨_, out', [_], q',
    { run := emit_of_steps lm.mem (by
        rw [advancedLink_at held]
        refine .owed nd arp some_ went.pop ⟨headed, body, back, written, ?_, part, ?_, (Library.ok_inj run).symm⟩
        · rw [popped.frame]; exact header
        · rw [popped.frame]; exact write)
      out_len := went.out_len
      runs := runs_single went.step
      below_nil := rfl, above_nil := rfl, up_nil := rfl, down_eq := rfl
      time_ok := by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
      plain := by simp [PlainFrame]
      inv := went.inv
      solicit_at := solicitAtInv_of_rsFields (by rw [popped.frame]) timed
      clean := emit_frame_step_preserves_cleanAt went.step rfl rfl rfl rfl rfl went.inv },
    fun e member _ _ _ _ _ _ _ _ is => by cases List.mem_singleton.mp member; cases is⟩

/-- **The first frame owed goes** when neither Neighbor Discovery nor ARP asks at the link's clock. -/
theorem owed_emits (inv : StateInv c s q) (timed : SolicitAtInv s) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (fresh : LinkDriven.AnycastOwedKept s) (nd : NdIdle lm.mem s out) (arp : ArpIdle lm.mem s out) (some_ : s.owed_len ≠ 0#usize)
    {item : Owed} {len : Usize} (head : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[0]? = some item)
    (measured : Link.owed_len_of lm.mem item = ok len) (size : out.length = len.val) :
    ∃ s' out' es q', EmitRun c s now q out s' out' es q' ∧ FramesNotDad c es := by
  obtain ⟨_, lengths⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) item
  obtain rfl := Library.ok_inj (measured.symm.trans lengths.run)
  cases item with
  | Arp _ =>
    exact reply_emits inv timed held nd arp some_ head
      (size.trans (by rw [lengths.arp_len _ rfl, min_frame_eq]; rfl))
  | Nd message =>
    obtain ⟨packet, run, is⟩ := lengths.nd_len message rfl
    exact advertisement_emits inv timed held fresh nd arp some_ head ⟨packet, run, size.trans is⟩

/-- A frame owed is at most 96 octets long. -/
theorem owed_short (inv : StateInv c s q) {item : Owed} {len : Usize}
    (head : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[0]? = some item)
    (measured : Link.owed_len_of lm.mem item = ok len) : len.val ≤ 96 := by
  cases item with
  | Arp _ =>
    obtain ⟨_, lengths⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) (.Arp _)
    obtain rfl := Library.ok_inj (measured.symm.trans lengths.run)
    rw [lengths.arp_len _ rfl, min_frame_eq]
    decide
  | Nd message =>
    obtain ⟨_, _, -, -, live⟩ := inv.owed_nd_rel
    obtain ⟨_, -, is⟩ := LinkLayerNdCore.list_forall2_mem_left live
      (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? head, rfl⟩)
    obtain ⟨target, -, header, -⟩ := is.header_source
    exact nd_na_len_le_96 message len ⟨_, _, _, target, header⟩ measured

end LinkLayerTop
