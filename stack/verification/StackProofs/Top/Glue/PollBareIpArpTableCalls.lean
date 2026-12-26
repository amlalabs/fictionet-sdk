import LinkLayer.Top.Address4
import StackProofs.Top.Glue.PollBareIpArpTableRequest
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.BareIp.Call
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.Decide
import LinkLayer.Effect.Deferred
import LinkLayer.Effect.Header
import LinkLayer.Effect.Refused
import LinkLayer.Effect.Unblocked
import LinkLayer.Effect.Wrap
import LinkLayer.Top.Form.BareIp.Request
import LinkLayer.Top.SameButNeighbours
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
theorem inv {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {ahead : Prop} (twins : BareTwins a b)
    (inv : BareIpInv (ahead := ahead) c a q) : BareIpInv (ahead := ahead) c b q := by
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
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem a :=
  wake_same_but_neighbours twins.same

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

private theorem headerRun_other {request answer} (twins : BareTwins a b)
    (run : HeaderRun Mem a request answer) : HeaderRun Mem b request answer := by
  have bare := twins.bare
  have other : b.medium = .Ip := by rw [twins.table]; exact bare
  have mtu : b.device_mtu = a.device_mtu := by rw [twins.table]; rfl
  have nd : b.nd = a.nd := by rw [twins.table]; rfl
  have disEq : v6DisabledHop b request.next_hop ↔ v6DisabledHop a request.next_hop := by
    simp [v6DisabledHop, mtu]
  have sendMtuEq : sendMtu b request.next_hop = sendMtu a request.next_hop := by
    cases request.next_hop <;> simp [sendMtu, mtu, nd]
  cases run with
  | disabledV6 dis => exact .disabledV6 (disEq.mpr dis)
  | tooLarge enabled big =>
    rw [← sendMtuEq]
    exact .tooLarge (mt disEq.mp enabled) (by rw [sendMtuEq]; exact big)
  | bare enabled fits _ => exact .bare (mt disEq.mp enabled) (by rw [sendMtuEq]; exact fits) other
  | v4 _ eth _ _ | v6 _ _ eth _ _ => rw [bare] at eth; cases eth

theorem prepare_header {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.prepare_header Mem a request = ok (answer, a')) :
    ∃ b', Link.prepare_header Mem b request = ok (answer, b') ∧ BareTwins a' b' := by
  have other : b.medium = .Ip := by rw [twins.table]; exact twins.bare
  unfold Link.prepare_header at ran ⊢
  obtain ⟨plan, planned, ran⟩ := Library.bind_ok_inv ran
  cases decide_to_run Mem planned with
  | now _ eth _ => rw [twins.bare] at eth; cases eth
  | @answer o runA _ =>
    have decidedB : Link.decide Mem b request = ok (placed o noMac core.num.Usize.MAX) :=
      decide_of_run Mem (.answer (twins.headerRun_other runA) fun _ _ => other)
    rw [decidedB, Std.bind_ok]
    cases o with
    | Now hd =>
      have keep : (core.num.Usize.MAX != core.num.Usize.MAX) = false := bne_self_eq_false _
      simp only [placed, Std.uncurry_apply_pair, keep, Bool.false_eq_true, ↓reduceIte] at ran ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨b, rfl, twins⟩
    | Later | Never _ =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact ⟨b, rfl, twins⟩

theorem send_to {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.send_to Mem a request = ok (answer, a')) :
    ∃ b', Link.send_to Mem b request = ok (answer, b') ∧ BareTwins a' b' := by
  have other : b.medium = .Ip := by rw [twins.table]; exact twins.bare
  obtain ⟨sent, hA⟩ := header_of_send_to Mem a a' request answer ran
  have runA := (header_effect Mem a request sent).mp (header_answer_of_ok Mem a a' request sent hA)
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (hA.symm.trans (LinkLayerArp.header_bare_state a request twins.bare sent runA))
  have hB := LinkLayerArp.header_bare_state b request other sent (twins.headerRun_other runA)
  cases sent with
  | Now hd =>
    obtain ⟨mac, prepA, sentA⟩ := send_to_of_header Mem hA
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (ran.symm.trans sentA)
    obtain ⟨b', prepB, next⟩ := twins.prepare_header prepA
    exact ⟨b', (send_to_header_now Mem b b' request hd.len hd.least mac prepB).1, next⟩
  | Later =>
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (ran.symm.trans (send_to_of_header Mem hA))
    exact ⟨b, send_to_of_header Mem hB, twins⟩
  | Never why =>
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (ran.symm.trans (send_to_of_header Mem hA))
    exact ⟨b, send_to_of_header Mem hB, twins⟩

theorem header {a' : ArrayLink} {request answer} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem a request = ok (answer, a')) :
    ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem b request = ok (answer, b') ∧ BareTwins a' b' := by
  have other : b.medium = .Ip := by rw [twins.table]; exact twins.bare
  have runA := (header_effect Mem a request answer).mp (header_answer_of_ok Mem a a' request answer ran)
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans (LinkLayerArp.header_bare_state a request twins.bare answer runA))
  exact ⟨b, LinkLayerArp.header_bare_state b request other answer (twins.headerRun_other runA), twins⟩

/-- IP's packet goes as it is, with no header. -/
theorem wrap {a' : ArrayLink} {now : U64} {request} {before octets : Slice U8} (twins : BareTwins a b)
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem a now request before = ok (a', octets)) :
    octets = before ∧ ∃ b', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem b now request before = ok (b', octets) ∧ BareTwins a' b' := by
  have other : b.medium = .Ip := by rw [twins.table]; exact twins.bare
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans (wrap_bare Mem twins.bare now request before))
  exact ⟨rfl, b, wrap_bare Mem other now request octets, twins⟩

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
  have frame := LinkAddress4.address4_frame Mem ran
  obtain ⟨due, again, -⟩ := LinkAddress4.address4_reads (s := a) (t := b) (by rw [twins.table]; rfl) (by rw [twins.table]; rfl)
    (by rw [twins.table]; rfl) (by rw [twins.table]; rfl) (by rw [twins.table]; rfl) ran
  obtain rfl : due = a'.arp_due :=
    (LinkAddress4.bare_address4_due (twins.inv inv) again).trans (LinkAddress4.bare_address4_due inv ran).symm
  refine ⟨_, again, ?_⟩
  have next := twins.next (a' := a') (by rw [frame]; exact inv.medium) (by rw [frame])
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
