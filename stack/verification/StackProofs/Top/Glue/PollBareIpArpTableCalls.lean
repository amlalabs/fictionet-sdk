import LinkLayer.Top.Address4
import StackProofs.Top.Glue.PollBareIpArpTableRequest
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.BareIp.Call
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Refused
import LinkLayer.Effect.Unblocked
import LinkLayer.Top.Form.BareIp.Request
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Driven.Call

/-! # On bare IP no call reads the ARP table

The user can teach the stack an IPv4 neighbour on bare IP too, and the Link writes the row. Two bare IP
Links that differ in the ARP table alone answer each call alike, write the same octets, and differ
in the table alone afterwards. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerBareIp LinkMarkFree
open StackGlue.Poll.ArpTable (withTable tableSnd tableRow)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

local instance : Inhabited (Std.Array Neighbour 8#usize) := ⟨Array.repeat 8#usize NO_NEIGHBOUR⟩

/-- Two bare IP Links that differ in the ARP table alone. -/
structure BareTwins (a b : ArrayLink) : Prop where
  bare : a.medium = .Ip
  same : SameButNeighbours a b
  idleA : RowsIdle a
  idleB : RowsIdle b

namespace BareTwins

variable {a b : ArrayLink}

theorem table (twins : BareTwins a b) :
    b = ArpTable.withTable b.neighbours b.neighbours_used b.neighbour_hint a := twins.same

/-- The invariant of bare IP reads of the table only that no row is an open lookup. -/
theorem inv {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} (twins : BareTwins a b)
    (inv : BareIpInv c a q) : BareIpInv c b q := by
  rw [twins.table]
  exact { inv with nb_idle := twins.idleB }

/-- Twins again after a step that gives both the same fields and leaves each its table. -/
private theorem next {a' : ArrayLink} (twins : BareTwins a b) (medium : a'.medium = .Ip)
    (rows : a'.neighbours = a.neighbours) :
    BareTwins a' (ArpTable.withTable b.neighbours b.neighbours_used b.neighbour_hint a') where
  bare := medium
  same := rfl
  idleA := by unfold RowsIdle; rw [rows]; exact twins.idleA
  idleB := twins.idleB

private theorem of_free {call callN : ArrayLink → Result ArrayLink}
    (free : ∀ (s : ArrayLink) rows used hint, call (ArpTable.withTable rows used hint s) =
      (callN (ArpTable.withTable default 0#usize NeighbourHint.EMPTY s) >>= fun r =>
        ok (ArpTable.withTable rows used hint r)))
    {a' : ArrayLink} (twins : BareTwins a b) (ran : call a = ok a') (medium : a'.medium = .Ip) :
    ∃ b', call b = ok b' ∧ BareTwins a' b' := by
  have own := free a a.neighbours a.neighbours_used a.neighbour_hint
  rw [show ArpTable.withTable a.neighbours a.neighbours_used a.neighbour_hint a = a from rfl, ran] at own
  obtain ⟨plain, plainRan, whole⟩ := Library.bind_ok_inv own.symm
  have whole := Library.ok_inj whole
  have other := free a b.neighbours b.neighbours_used b.neighbour_hint
  rw [← twins.table, plainRan, bind_tc_eq, Std.bind_ok] at other
  refine ⟨_, other, ?_⟩
  have again := twins.next medium (by rw [← whole]; rfl)
  rw [← whole] at again ⊢
  exact again

theorem advance {a' : ArrayLink} {now : U64} (twins : BareTwins a b) (ran : Link.advance Mem a now = ok a') :
    ∃ b', Link.advance Mem b now = ok b' ∧ BareTwins a' b' := by
  rw [advance_eq] at ran
  cases Library.ok_inj ran
  refine ⟨_, ?_, twins.next twins.bare rfl⟩
  rw [advance_eq, twins.table]
  rfl

theorem refused {a' : ArrayLink} {now : U64} {why} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused Mem a now why = ok a') :
    ∃ b', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.refused Mem b now why = ok b' ∧ BareTwins a' b' := by
  rw [refused_eq] at ran
  cases Library.ok_inj ran
  exact ⟨b, refused_eq .., twins⟩

theorem deferred {a' : ArrayLink} {now : U64} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem a now = ok a') :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Mem b now = ok b' ∧ BareTwins a' b' := by
  rw [deferred_eq] at ran
  cases Library.ok_inj ran
  refine ⟨_, ?_, twins.next twins.bare rfl⟩
  rw [deferred_eq, twins.table]
  rfl

theorem unblocked {a' : ArrayLink} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Mem a = ok a') :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Mem b = ok b' ∧ BareTwins a' b' := by
  rw [unblocked_eq] at ran
  cases Library.ok_inj ran
  refine ⟨_, ?_, twins.next twins.bare rfl⟩
  rw [unblocked_eq, twins.table]
  rfl

theorem wake (twins : BareTwins a b) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem b =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem a := by
  rw [twins.table]; rfl

theorem arrive {a' : ArrayLink} {now : U64} {frame : fictionet_interface_frames.Wire (Slice U8)} {answer}
    (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem a now frame = ok (answer, a')) :
    ∃ b', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem b now frame = ok (answer, b') ∧ BareTwins a' b' := by
  have bare := twins.bare
  cases arrive_to_run Mem a now frame (answer, a') ran with
  | overLimitIp time _ over =>
    refine ⟨_, ?_, twins.next rfl rfl⟩
    rw [twins.table]
    exact arrive_of_run Mem _ now frame _ (.overLimitIp time bare over)
  | ip time _ fits read =>
    refine ⟨_, ?_, twins.next rfl rfl⟩
    rw [twins.table]
    exact arrive_of_run Mem _ now frame _ (.ip time bare fits read)
  | overLimitEth _ ethernet => rw [bare] at ethernet; cases ethernet
  | fast4 _ ethernet => rw [bare] at ethernet; cases ethernet
  | short _ ethernet => rw [bare] at ethernet; cases ethernet
  | eth _ ethernet => rw [bare] at ethernet; cases ethernet

theorem want {a' : ArrayLink} {now : U64} {request} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem a now request = ok a') :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem b now request = ok b' ∧ BareTwins a' b' := by
  have bare := twins.bare
  have other : b.medium = .Ip := by rw [twins.table]; exact bare
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at ran ⊢
  simp only [bare, other, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at ran ⊢
  cases Library.ok_inj ran
  refine ⟨_, ?_, twins.next rfl rfl⟩
  rw [twins.table]
  rfl

theorem prepare_header {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.prepare_header Mem a request = ok (answer, a')) :
    ∃ b', Link.prepare_header Mem b request = ok (answer, b') ∧ BareTwins a' b' := by
  have bare := twins.bare
  have decided : Link.decide Mem b request = Link.decide Mem a request := by
    rw [twins.table]
    unfold Link.decide
    simp only [ArpTable.withTable, bare, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    rfl
  have slot : ∀ {header}, Link.decide Mem a request = ok (.Now header) → header.requested.2 = core.num.Usize.MAX := by
    intro header planned
    unfold Link.decide at planned
    simp only [bare, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at planned
    obtain ⟨_, _, planned⟩ := Library.bind_ok_inv planned
    split at planned
    · obtain ⟨_, _, planned⟩ := Library.bind_ok_inv planned
      split at planned
      · cases Library.ok_inj planned; rfl
      · obtain ⟨_, _, planned⟩ := Library.bind_ok_inv planned
        simp at planned
    · simp at planned
  unfold Link.prepare_header at ran ⊢
  rw [decided]
  obtain ⟨plan, planned, ran⟩ := Library.bind_ok_inv ran
  rw [planned, Std.bind_ok]
  cases plan with
  | Now header =>
    obtain ⟨len, ⟨mac, place⟩, least⟩ := header
    have none_ : place = core.num.Usize.MAX := slot planned
    subst none_
    have keep : (core.num.Usize.MAX != core.num.Usize.MAX) = false := bne_self_eq_false _
    simp only [Std.uncurry_apply_pair, keep, Bool.false_eq_true, ↓reduceIte] at ran ⊢
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b, rfl, twins⟩
  | Later =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b, rfl, twins⟩
  | Never why =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b, rfl, twins⟩

theorem send_to {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.send_to Mem a request = ok (answer, a')) :
    ∃ b', Link.send_to Mem b request = ok (answer, b') ∧ BareTwins a' b' := by
  unfold Link.send_to at ran ⊢
  obtain ⟨⟨plan, a1⟩, planned, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨b1, again, next⟩ := twins.prepare_header planned
  rw [again, Std.bind_ok]
  cases plan <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨b1, rfl, next⟩)

theorem header {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem a request = ok (answer, a')) :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem b request = ok (answer, b') ∧ BareTwins a' b' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at ran ⊢
  obtain ⟨⟨plan, a1⟩, planned, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨b1, again, next⟩ := twins.prepare_header planned
  rw [again, Std.bind_ok]
  cases plan <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨b1, rfl, next⟩)

/-- IP's packet goes as it is, with no header. -/
theorem wrap {a' : ArrayLink} {now : U64} {request} {before octets : Slice U8} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem a now request before = ok (a', octets)) :
    octets = before ∧ ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem b now request before = ok (b', octets) ∧ BareTwins a' b' := by
  have bare := twins.bare
  have other : b.medium = .Ip := by rw [twins.table]; exact bare
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at ran ⊢
  simp only [bare, other, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at ran ⊢
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  refine ⟨rfl, _, ?_, twins.next rfl rfl⟩
  rw [twins.table]
  rfl

/-- A bare IP Link has no frame of its own to send. -/
theorem prepare {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a' : ArrayLink} {now : U64} {answer}
    (twins : BareTwins a b) (inv : BareIpInv c a q)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem a now = ok (answer, a')) :
    answer = none ∧ ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem b now = ok (none, b') ∧ BareTwins a' b' := by
  have first := bare_prepare_none inv now
  have second := bare_prepare_none (twins.inv inv) now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (Eq.trans (Eq.symm first) ran)
  refine ⟨rfl, _, second, ?_⟩
  have next := twins.next (a' := { a with now := if Machines.callNow now > a.now then Machines.callNow now else a.now })
    twins.bare rfl
  have clock : b.now = a.now := by rw [twins.table]; rfl
  rw [clock]
  have whole : ({ b with now := if Machines.callNow now > a.now then Machines.callNow now else a.now } : ArrayLink) =
      ArpTable.withTable b.neighbours b.neighbours_used b.neighbour_hint
        { a with now := if Machines.callNow now > a.now then Machines.callNow now else a.now } := by
    conv_lhs => rw [twins.table]
    rfl
  rw [whole]
  exact next

theorem request {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a' : ArrayLink} {now : U64} {rq}
    (twins : BareTwins a b) (inv : BareIpInv c a q) (ran : discovery.Link.request Mem a now rq = ok a') :
    ∃ b', discovery.Link.request Mem b now rq = ok b' ∧ BareTwins a' b' :=
  twins.of_free (call := fun s => discovery.Link.request Mem s now rq)
    (callN := fun s => ArpTable.requestN Mem s now rq)
    (by rintro ⟨⟩ rows used hint; exact ArpTable.request_table ..) ran (by
      obtain ⟨_, _, _, _, again, _, after, _⟩ := bareIp_request_spec_unused inv now rq
      cases Library.ok_inj (again.symm.trans ran)
      exact after.medium)

theorem address4 {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a' : ArrayLink} {rq}
    (twins : BareTwins a b) (inv : BareIpInv c a q) (ran : Link.address4 Mem a rq = ok a') :
    ∃ b', Link.address4 Mem b rq = ok b' ∧ BareTwins a' b' := by
  obtain ⟨_, _, after⟩ := bare_address4_spec inv rq
  cases Library.ok_inj (after.run.symm.trans ran)
  obtain ⟨_, _, after'⟩ := bare_address4_spec (twins.inv inv) rq
  have frame := LinkAddress4.address4_frame Mem ran
  obtain ⟨due, again, -⟩ := LinkAddress4.address4_reads (s := a) (t := b) (by rw [twins.table]; rfl) (by rw [twins.table]; rfl)
    (by rw [twins.table]; rfl) (by rw [twins.table]; rfl) (by rw [twins.table]; rfl) ran
  have off : due = a'.arp_due := by
    have never := after'.inv.arp_due_max
    rw [Library.ok_inj (after'.run.symm.trans again)] at never
    exact never.trans after.inv.arp_due_max.symm
  subst off
  refine ⟨_, again, ?_⟩
  have next := twins.next (a' := a') after.inv.medium (by rw [frame])
  have whole : ArpTable.withTable b.neighbours b.neighbours_used b.neighbour_hint a' =
      { b with addresses := a'.addresses, addresses_len := a'.addresses_len, arp_due := a'.arp_due,
               owed := a'.owed, owed_start := a'.owed_start, owed_len := a'.owed_len } := by
    conv_lhs => rw [frame]
    conv_rhs => rw [twins.table]
    rfl
  rw [← whole]
  exact next

theorem confirm6 {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a' : ArrayLink} {now : U64} {confirm}
    (twins : BareTwins a b) (inv : BareIpInv c a q) (ran : discovery.Link.confirm6 Mem a now confirm = ok a') :
    a' = a ∧ discovery.Link.confirm6 Mem b now confirm = ok b :=
  ⟨Library.ok_inj (ran.symm.trans (bare_confirm6_noop inv)), bare_confirm6_noop (twins.inv inv)⟩

theorem call {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {a' : ArrayLink} {now : U64} {rq answer}
    (twins : BareTwins a b) (inv : BareIpInv c a q) (ran : Link.call Mem a now rq = ok (answer, a')) :
    ∃ b', Link.call Mem b now rq = ok (answer, b') ∧ BareTwins a' b' := by
  unfold Link.call at ran ⊢
  obtain ⟨a1, moved, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ticked, _, _, inv⟩ := bare_tick inv now
  rw [Library.ok_inj (ticked.symm.trans moved)] at inv
  obtain ⟨b1, again, twins⟩ := twins.advance moved
  rw [again, Std.bind_ok]
  have clock : b1.now = a1.now := by rw [twins.table]; rfl
  cases rq with
  | Address4 _ =>
    obtain ⟨a2, step, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    obtain ⟨b2, other, next⟩ := twins.address4 inv step
    dsimp only
    rw [other, Std.bind_ok]
    exact ⟨b2, rfl, next⟩
  | Address _ =>
    obtain ⟨a2, step, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    obtain ⟨b2, other, next⟩ := twins.request inv step
    dsimp only
    rw [clock, other, Std.bind_ok]
    exact ⟨b2, rfl, next⟩
  | Confirm _ =>
    obtain ⟨a2, step, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    obtain ⟨rfl, other⟩ := twins.confirm6 inv step
    dsimp only
    rw [clock, other, Std.bind_ok]
    exact ⟨b1, rfl, twins⟩
  | Report address =>
    obtain ⟨found, read, ran⟩ := Library.bind_ok_inv ran
    have same : discovery.Link.report Mem b1 address = ok found := by rw [twins.table]; exact read
    dsimp only
    rw [same, Std.bind_ok]
    cases found <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran; exact ⟨b1, rfl, twins⟩)
  | Parameters =>
    obtain ⟨found, read, ran⟩ := Library.bind_ok_inv ran
    have same : discovery.Link.parameters Mem b1 = ok found := by rw [twins.table]; exact read
    dsimp only
    rw [same, Std.bind_ok]
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨b1, rfl, twins⟩

end BareTwins

end StackGlue.Poll
