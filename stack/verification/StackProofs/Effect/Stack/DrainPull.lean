import FictionetStack.Groups.Upper
import FictionetStack
import LinkLayer.Effect.DeferredNow
import LinkLayer.Effect.WakeDeferred
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.U64
import IpLayer.Effect.Ip.Wake
import IpLayer.Step.DropTo
import IpLayer.Step.Send
import StackProofs.Lemmas.EffectSupport
import StackProofs.Effect.Ingress.DeliverLinkUpNotice
import StackProofs.Effect.Stack.DrainLinkUpLoop
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Stack.LowerWake
import StackProofs.Effect.Stack.NextPollMs
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.DrainNotice
import IpLayer.Top.Rfc.IpRelCore

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

/-! # The link pulls of `drain_link_up`: steps of its loop, the ARP scan, and the
measure that falls with each notice handed up -/

namespace StackDifftest

variable {R MB : Usize}

theorem drain_link_up_loop_true {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64) :
    Stack.drain_link_up_loop UpperInst l ip upper now true = ok (l, ip, upper) := by
  rw [StackEffect.drain_link_up_loop_eq]
  simp

theorem drain_link_up_loop_step_nothing {U : Type} (UpperInst : Upper U)
    (l l1 : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Nothing, l1)) :
    Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l1, ip, upper) := by
  rw [StackEffect.drain_link_up_loop_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, hpull, Std.bind_ok]
  exact drain_link_up_loop_true UpperInst l1 ip upper now

/-- With nothing owed up and neither the discovery timer nor the ARP timer
due, the drain pulls nothing and leaves the link and IP as they are. 
The ARP premise is needed: with the ARP timer due, the pull advances the
link's clock and runs the ARP failure scan, so the link comes back changed
(native run 2026-12-13 on the current code: nothing owed up, `due` far off,
`arp_due = 0`, `last_now = 5`; after `drain_link_up` the link clock went from
0 to 5). -/
theorem drain_link_up_empty_before_due {U : Type} (UpperInst : Upper U)
    (l : LinkLayerState.ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64)
    (hzero : l.owed_up_len = 0#usize) (hnow : now.val < l.due.val) (harp : now.val < l.arp_due.val) :
    Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l, ip, upper) := by
  have hlt : now < l.due := hnow
  have hlt2 : now < l.arp_due := harp
  have hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Nothing, l) := by
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hzero, hlt, hlt2, decide_true, Bool.and_self, ↓reduceIte]
  exact drain_link_up_loop_step_nothing UpperInst l l ip upper now hpull

/-- A pull that hands a notice up, which IP takes, and the upper layer told
that the lower one moved, is one step of the drain. -/
theorem drain_link_up_loop_step_up_to {U : Type} (UpperInst : Upper U)
    (l l1 : LinkLayerState.ArrayLink) (ip ip1 : StackIp R MB) (upper upper1 : U)
    (now : U64) (rec : fictionet_interface_packets.ToIp (Slice U8))
    (hpull : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      LinkLayerState.Mem l now = ok (.Up rec, l1))
    (receipt : deliver_link_up_notice ip now rec = ok (true, ip1))
    (told : UpperInst.unblocked upper = ok upper1) :
    Stack.drain_link_up_loop UpperInst l ip upper now false =
      Stack.drain_link_up_loop UpperInst l1 ip1 upper1 now false := by
  conv_lhs => rw [StackEffect.drain_link_up_loop_eq]
  simp [hpull, receipt, told, massert]

/-- A pull before both deadlines advances the physical FIFO by one entry,
retaining the outbound queue, timers, and ND state. -/
theorem pull_owed_up_before_due_with_order (l : LinkLayerState.ArrayLink) (now : U64) (n : Nat)
    (hlen : l.owed_up_len.val = n + 1) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val)
    (harp : max now.val l.now.val < l.arp_due.val) :
    ∃ (item : fictionet_layer_link.OwedUp) (l2 : LinkLayerState.ArrayLink),
      Std.Array.index_usize l.owed_up l.owed_up_start = ok item ∧
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        LinkLayerState.Mem l now = ok (.Up (LinkLayerState.queuedNotice item), l2) ∧
      l2.owed_up = l.owed_up ∧ l2.owed_up_start.val < 32 ∧ l2.owed_up_len.val = n ∧
      l2.now.val < l2.due.val ∧ l2.now.val < l2.arp_due.val ∧
      l2.owed_len = l.owed_len ∧ l2.owed = l.owed ∧ l2.owed_start = l.owed_start ∧
      l2.due = l.due ∧ l2.arp_due = l.arp_due ∧ l2.nd = l.nd ∧
      LinkLayerState.ringElems l.owed_up.val l.owed_up_start.val (n + 1) 32 =
        item :: LinkLayerState.ringElems l2.owed_up.val l2.owed_up_start.val n 32 := by
  have hlength : l.owed_up.val.length = 32 := l.owed_up.property
  have hindex : l.owed_up_start.val < l.owed_up.val.length := by simpa only [hlength] using hstart
  obtain ⟨item, head, value⟩ := ok_of_spec
    (Std.Array.index_usize_spec l.owed_up l.owed_up_start hindex)
  have ndQuiet : max now.val l.now.val < l.due.val := by omega
  obtain ⟨nextStart, nextLength, run, next, shorter⟩ :=
    LinkLayerState.pull_queued_notice_before_due l now item head (by omega) hstart
      (callTime_max_lt ndQuiet) (callTime_max_lt harp)
  let t : U64 := if LinkLayerState.callNow now > l.now then LinkLayerState.callNow now else l.now
  let l2 := { l with now := t, owed_up_start := nextStart, owed_up_len := nextLength }
  have clock : t.val = max (min now.val (U64.max - 1)) l.now.val := by
    dsimp only [t]; rw [LinkLayerState.advance_now_val]; omega
  refine ⟨item, l2, head, run, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · change nextStart.val < 32
    rw [next]
    omega
  · change nextLength.val = n
    omega
  · change t.val < l.due.val
    rw [clock]
    exact callTime_max_lt ndQuiet
  · change t.val < l.arp_due.val
    rw [clock]
    exact callTime_max_lt harp
  · rw [LinkLayerState.ringElems_pop _ _ n 32 (by decide)]
    congr 1
    · rw [Nat.mod_eq_of_lt hstart]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hindex,
        Option.getD_some] using value.symm
    · change _ = LinkLayerState.ringElems l.owed_up.val nextStart.val n 32
      rw [next]

def pendingLinkDrain (s : LinkLayerState.ArrayLink) : Nat :=
  s.owed_up_len.val + LinkLayerState.pendingArpCount s

open fictionet_layer_link LinkLayerState in
theorem fail_due_arp_at_capacity (s : ArrayLink) (now : U64)
    (full : 32 ≤ s.owed_up_len.val) :
    Link.fail_due_arp Mem s now = ok s := by
  have count : Link.neighbours_len Mem s = ok 8#usize := by
    unfold Link.neighbours_len
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, s.neighbours.property]
  have refuse (row : Neighbour) : Link.queue_up Mem s (.Unreachable4 row.address) 32#usize = ok (false, s) := by
    unfold Link.queue_up
    have noRoom : ¬ s.owed_up_len < 32#usize := by scalar_tac
    rw [ite_eq_right noRoom]
  have scan : ∀ fuel (index : Usize), 8 - index.val = fuel →
      Link.fail_due_arp_loop Mem s now index = ok s := by
    intro fuel
    induction fuel with
    | zero =>
      intro index remaining
      have out : ¬ index < 8#usize := by scalar_tac
      rw [Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_right out]
    | succ fuel ih =>
      intro index remaining
      have inArena : index < 8#usize := by scalar_tac
      obtain ⟨row, read, _⟩ := ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice index (by
        simp [Slice.length, Array.val_to_slice, s.neighbours.property, Nat.lt_of_sub_pos (by omega : 0 < 8 - index.val)]))
      obtain ⟨next, add, value⟩ := ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      rw [Link.fail_due_arp_loop.eq_1, count, Std.bind_ok, ite_eq_left inArena]
      simp only [array_as_ref_eq, read, Std.bind_ok]
      have nextVal : next.val = index.val + 1 := value
      have tail := ih next (by omega)
      cases row.kept with
      | Empty | Resolved => simp [add, tail, Std.bind_ok]
      | Unresolved =>
        have elapsed : spaced row.asked now = ok (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ now.val)) := by
          unfold spaced
          exact when_elapsed_spec _ _ _
        by_cases attempts : row.sent = ARP_ATTEMPTS
        · cases due : (match row.asked with
            | .Never => true
            | .At since => decide (since.val + RETRY_MS.val ≤ now.val)) <;>
            simp [attempts, elapsed, due, LinkLayerState.up_capacity_spec, refuse, add, tail, Std.bind_ok]
        · simp [attempts, add, tail, Std.bind_ok]
  exact scan 8 0#usize rfl

open fictionet_layer_link LinkLayerState in
theorem arp_scan_drain_frame {now : U64} {start : Nat} {s final : ArrayLink} {failed : List U32}
    (scan : ArpFailureScan now start s final failed) :
    final = { s with neighbours := final.neighbours, owed_up := final.owed_up, owed_up_len := final.owed_up_len } ∧
      s.owed_up_len.val ≤ final.owed_up_len.val ∧ pendingLinkDrain final = pendingLinkDrain s := by
  induction scan with
  | done => exact ⟨rfl, Nat.le_refl _, rfl⟩
  | skip _ _ _ ih => exact ih
  | @expire _ before after final row _ step _ ih =>
    obtain ⟨frame, length, balance⟩ := ih
    have stepBalance : pendingLinkDrain after = pendingLinkDrain before := by
      obtain ⟨bound, read⟩ := List.getElem?_eq_some_iff.mp step.entry
      let cooled := { row with kept := .Empty, «until» := core.num.U64.saturating_add now before.unreachable_ms, want := .No }
      have count := LinkLayerNdCore.countP_set isPendingArp before.neighbours.val _ cooled bound
      rw [read] at count
      have rowPending := step.due.1
      have rows := step.neighbours
      change after.neighbours.val = before.neighbours.val.set _ cooled at rows
      rw [← rows] at count
      simp [isPendingArp, rowPending, cooled] at count
      unfold pendingLinkDrain pendingArpCount
      have added := step.length
      omega
    refine ⟨?_, by have increase := step.length; omega, balance.trans stepBalance⟩
    conv_lhs => rw [frame, step.fields]

open fictionet_layer_link LinkLayerState in
theorem read_arp_before_drain (s : ArrayLink) (start : s.owed_up_start.val < 32) :
    ∃ next,
      (if s.now ≥ s.arp_due then Link.fail_due_arp Mem s s.now else ok s) = ok next ∧
      next = { s with neighbours := next.neighbours, owed_up := next.owed_up, owed_up_len := next.owed_up_len } ∧
      s.owed_up_len.val ≤ next.owed_up_len.val ∧ pendingLinkDrain next = pendingLinkDrain s := by
  by_cases due : s.now ≥ s.arp_due
  · rw [ite_eq_left due]
    by_cases full : 32 ≤ s.owed_up_len.val
    · exact ⟨s, fail_due_arp_at_capacity s s.now full, rfl, Nat.le_refl _, rfl⟩
    · obtain ⟨next, failed, run, scan⟩ := fail_due_arp_read s s.now start (by omega)
      exact ⟨next, run, arp_scan_drain_frame scan⟩
  · rw [ite_eq_right due]
    exact ⟨s, rfl, rfl, Nat.le_refl _, rfl⟩

open fictionet_layer_link LinkLayerState in
theorem pull_for_drain_before_nd (l : ArrayLink) (now : U64)
    (nonempty : 0 < l.owed_up_len.val) (hstart : l.owed_up_start.val < 32)
    (hlnow : l.now.val < l.due.val) (hnow : now.val < l.due.val) :
    ∃ item next,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem l now = ok (.Up (queuedNotice item), next) ∧
      pendingLinkDrain next < pendingLinkDrain l ∧ next.owed_up_start.val < 32 ∧
      next.now.val < next.due.val ∧ next.due = l.due ∧ next.arp_due = l.arp_due ∧
      next.owed_len = l.owed_len ∧ next.owed = l.owed ∧ next.owed_start = l.owed_start ∧ next.nd = l.nd := by
  let advanced := { l with now := if LinkLayerState.callNow now > l.now then LinkLayerState.callNow now else l.now }
  have ndQuiet : advanced.now.val < advanced.due.val := by
    dsimp only [advanced]; rw [LinkLayerState.advance_now_val]; omega
  have notNdDue : ¬ advanced.now ≥ advanced.due := by scalar_tac
  obtain ⟨after, arpRun, frame, length, balance⟩ := read_arp_before_drain advanced hstart
  have afterStart : after.owed_up_start.val < 32 := by rw [frame]; exact hstart
  have afterNonempty : 0 < after.owed_up_len.val := by
    change l.owed_up_len.val ≤ after.owed_up_len.val at length
    omega
  have firstNotZero : l.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at nonempty; scalar_tac
  have laterNotZero : after.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at afterNonempty; scalar_tac
  have entries : after.owed_up.val.length = 32 := after.owed_up.property
  obtain ⟨item, head, _⟩ := ok_of_spec (Slice.index_usize_spec after.owed_up.to_slice after.owed_up_start
    (by simpa only [Slice.length, Array.val_to_slice, entries] using afterStart))
  have capacityPositive : 0 < (32#usize : Usize).val := by decide
  have capacityBound : (32#usize : Usize).val ≤ Usize.max := by
    have bound := (32#usize : Usize).hBounds
    rw [Usize.max_def, Usize.numBits_def]
    omega
  obtain ⟨nextStart, advance, advanceVal⟩ := after_spec after.owed_up_start 32#usize afterStart capacityBound
  obtain ⟨nextLength, shorten, shortenVal⟩ := ok_of_spec
    (Usize.sub_spec (x := after.owed_up_len) (y := 1#usize) afterNonempty)
  let next := { after with owed_up_start := nextStart, owed_up_len := nextLength }
  have run : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Mem l now = ok (.Up (queuedNotice item), next) := by
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [firstNotZero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only
    rw [ite_eq_right notNdDue, Std.bind_ok]
    dsimp only
    rw [arpRun, Std.bind_ok]
    have empty : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
    cases item <;> simp [laterNotZero, head, LinkLayerState.up_capacity_spec, advance, shorten, empty,
      queuedNotice, next, lift, Std.bind_ok]
  have smaller : pendingLinkDrain next < pendingLinkDrain l := by
    change after.owed_up_len.val + pendingArpCount after = l.owed_up_len.val + pendingArpCount l at balance
    change nextLength.val + pendingArpCount after < l.owed_up_len.val + pendingArpCount l
    have nextLengthVal : nextLength.val = after.owed_up_len.val - 1 := shortenVal.1
    omega
  have start : next.owed_up_start.val < 32 := by
    change nextStart.val < 32
    rw [advanceVal]
    exact Nat.mod_lt _ capacityPositive
  refine ⟨item, next, run, smaller, start, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change after.now.val < after.due.val
    rw [frame]
    exact ndQuiet
  all_goals dsimp only [next]; rw [frame]

open fictionet_layer_link LinkLayerState in
/-- An accepted native notice leaves the IP clock's wake inputs intact when
its transmit queue starts empty and it has at most eight IPv6 addresses. -/
theorem deliver_notice_quiet (ip : StackIp R MB) (now : U64) (item : OwedUp)
    (empty : ip.host.icmp.len = 0#usize) (six : ip.host.six.len.val ≤ 8) :
    ∃ next, deliver_link_up_notice ip now (queuedNotice item) = ok (true, next) ∧
      next.reasm = ip.reasm ∧ next.host.icmp.len = 0#usize ∧
      next.host.want_wake = ip.host.want_wake ∧ next.host.ident4_wake = ip.host.ident4_wake ∧
      next.host.six.len = ip.host.six.len := by
  obtain ⟨next, run, q⟩ := deliver_quiet ip now (queuedNotice item)
    (by intro input; cases item <;> simp [queuedNotice]) empty six
  exact ⟨next, run, q.reasm, by rw [q.icmp]; exact empty, q.want, q.ident, q.sixLen⟩

theorem u64_le_max (x : U64) : x.val ≤ core.num.U64.MAX.val := by
  have hmax : core.num.U64.MAX = 18446744073709551615#u64 := rfl
  rw [hmax]
  scalar_tac

section Slow

open fictionet_layer_link LinkLayerState

/-- The link's clock after `advance now`. -/
def clockAfter (l : ArrayLink) (now : U64) : U64 :=
  if callNow now > l.now then callNow now else l.now

theorem clockAfter_val (l : ArrayLink) (now : U64) :
    (clockAfter l now).val = max l.now.val (min now.val (U64.max - 1)) :=
  advance_now_val l now

/-- A pull that does not answer at once: the link advances its clock, the
discovery timer is not due, and the ARP scan (when the ARP timer is due at
the advanced clock) gives `scanned`. With nothing owed up then, the pull
answers nothing; else it hands up the first notice owed. -/
theorem pull_slow (l : ArrayLink) (now : U64) (scanned : ArrayLink)
    (slow : ¬ (l.owed_up_len = 0#usize ∧ now < l.due ∧ now < l.arp_due))
    (ndQuiet : (clockAfter l now).val < l.due.val)
    (scan : (if clockAfter l now ≥ l.arp_due
        then Link.fail_due_arp Mem { l with now := clockAfter l now } (clockAfter l now)
        else ok { l with now := clockAfter l now }) = ok scanned) :
    (scanned.owed_up_len = 0#usize →
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Mem l now = ok (.Nothing, scanned)) ∧
    (∀ k, scanned.owed_up_len.val = k + 1 → scanned.owed_up_start.val < 32 →
      ∃ next,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
          Mem l now = ok (.Up (queuedNotice (scanned.owed_up.val.getD scanned.owed_up_start.val default)), next) ∧
        next = { scanned with owed_up_start := next.owed_up_start, owed_up_len := next.owed_up_len } ∧
        next.owed_up_start.val = (scanned.owed_up_start.val + 1) % 32 ∧ next.owed_up_len.val = k) := by
  unfold clockAfter at ndQuiet scan
  have notNdDue : ¬ (if callNow now > l.now then callNow now else l.now) ≥ l.due := by
    intro h
    have hv : l.due.val ≤ (if callNow now > l.now then callNow now else l.now).val := h
    omega
  have notFast : ¬ ((decide (l.owed_up_len = 0#usize) && decide (now < l.due)) &&
      decide (now < l.arp_due)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    tauto
  constructor
  · intro zero
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_right notFast]
    unfold Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only
    rw [ite_eq_right notNdDue, Std.bind_ok]
    dsimp only
    rw [scan, Std.bind_ok]
    simp [zero]
  · intro k count start
    have entries : scanned.owed_up.val.length = 32 := scanned.owed_up.property
    have notZero : scanned.owed_up_len ≠ 0#usize := by intro eq; rw [eq] at count; simp at count
    obtain ⟨item, head, value⟩ := ok_of_spec (Slice.index_usize_spec scanned.owed_up.to_slice scanned.owed_up_start
      (by simpa only [Slice.length, Array.val_to_slice, entries] using start))
    have capacityBound : (32#usize : Usize).val ≤ Usize.max := by
      have bound := (32#usize : Usize).hBounds
      rw [Usize.max_def, Usize.numBits_def]
      omega
    obtain ⟨nextStart, advance, advanceVal⟩ := after_spec scanned.owed_up_start 32#usize start capacityBound
    obtain ⟨nextLength, shorten, shortenVal⟩ := ok_of_spec
      (Usize.sub_spec (x := scanned.owed_up_len) (y := 1#usize) (by scalar_tac))
    have isHead : item = scanned.owed_up.val.getD scanned.owed_up_start.val default := by
      rw [value]
      simp [Array.val_to_slice, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [entries]; exact start)]
    rw [← isHead]
    have one : (1#usize : Usize).val = 1 := rfl
    refine ⟨{ scanned with owed_up_start := nextStart, owed_up_len := nextLength }, ?_, rfl, advanceVal,
      by have := shortenVal.1; change nextLength.val = k; omega⟩
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    rw [ite_eq_right notFast]
    unfold Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only
    rw [ite_eq_right notNdDue, Std.bind_ok]
    dsimp only
    rw [scan, Std.bind_ok]
    have empty : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
    cases item <;> simp [notZero, head, up_capacity_spec, advance, shorten, empty, queuedNotice, lift, Std.bind_ok]

/-- **The drain's loop before the discovery timer, ARP timer due or not.**
With IP owing no ICMP message, the loop ends with nothing owed up and keeps
the link's owed frames, `due`, `arp_due` and ND state, and IP's reassembly
and wake times. The link's clock stays or moves to `clockAfter l now`; it
moves whenever the first pull does not answer at once (something owed up,
or the ARP timer due at `now`). -/
theorem drain_link_up_loop_quiet {U : Type} (UpperInst : Upper U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u') :
    ∀ (n : Nat) (l : ArrayLink) (ip : StackIp R MB) (upper : U) (now : U64),
      ip.host.icmp.len = 0#usize → pendingLinkDrain l = n → l.owed_up_start.val < 32 →
      l.now.val < l.due.val → now.val < l.due.val → ip.host.six.len.val ≤ 8 →
      ∃ l' ip' upper', Stack.drain_link_up_loop UpperInst l ip upper now false = ok (l', ip', upper') ∧
        l'.owed_up_len = 0#usize ∧ l'.owed_len = l.owed_len ∧ l'.owed = l.owed ∧
        l'.owed_start = l.owed_start ∧ l'.due = l.due ∧ l'.arp_due = l.arp_due ∧ l'.nd = l.nd ∧
        ip'.reasm = ip.reasm ∧ ip'.host.icmp.len = 0#usize ∧ ip'.host.want_wake = ip.host.want_wake ∧
        ip'.host.ident4_wake = ip.host.ident4_wake ∧ l'.now.val < l'.due.val ∧
        (l'.now = l.now ∨ l'.now = clockAfter l now) ∧
        (¬ (l.owed_up_len = 0#usize ∧ now < l.arp_due) → l'.now = clockAfter l now) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l ip upper now empty count hstart hlnow hnow six
    by_cases fast : l.owed_up_len = 0#usize ∧ now < l.arp_due
    · exact ⟨l, ip, upper, drain_link_up_empty_before_due UpperInst l ip upper now fast.1 hnow fast.2,
        fast.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, empty, rfl, rfl, hlnow, .inl rfl, fun slow => absurd fast slow⟩
    · have slow : ¬ (l.owed_up_len = 0#usize ∧ now < l.due ∧ now < l.arp_due) :=
        fun h => fast ⟨h.1, h.2.2⟩
      have dueBound : l.due.val ≤ U64.max := by scalar_tac
      have clock := clockAfter_val l now
      have ndQuiet : (clockAfter l now).val < l.due.val := by omega
      have still : ¬ (callNow now > clockAfter l now) := not_callNow_gt (by omega)
      obtain ⟨scanned, scan, frame, _, balance⟩ :=
        read_arp_before_drain ({ l with now := clockAfter l now } : ArrayLink) hstart
      have pulls := pull_slow l now scanned slow ndQuiet scan
      have fields : ∀ x : ArrayLink,
          x = { scanned with owed_up_start := x.owed_up_start, owed_up_len := x.owed_up_len } →
          x.now = clockAfter l now ∧ x.owed_len = l.owed_len ∧ x.owed = l.owed ∧ x.owed_start = l.owed_start ∧
          x.due = l.due ∧ x.arp_due = l.arp_due ∧ x.nd = l.nd ∧ x.neighbours = scanned.neighbours ∧
          x.owed_up = scanned.owed_up := by
        intro x hx
        rw [hx, frame]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      by_cases zero : scanned.owed_up_len = 0#usize
      · obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -⟩ := fields scanned rfl
        exact ⟨scanned, ip, upper,
          drain_link_up_loop_step_nothing UpperInst l scanned ip upper now (pulls.1 zero), zero,
          n2, n3, n4, n5, n6, n7, rfl, empty, rfl, rfl, by rw [n1, n5]; exact ndQuiet, .inr n1, fun _ => n1⟩
      · obtain ⟨k, hk⟩ : ∃ k, scanned.owed_up_len.val = k + 1 :=
          ⟨scanned.owed_up_len.val - 1, by
            have : scanned.owed_up_len.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
            omega⟩
        have scannedStart : scanned.owed_up_start.val < 32 := by rw [frame]; exact hstart
        obtain ⟨next, pull, keep, nextStart, nextLength⟩ := pulls.2 k hk scannedStart
        obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, -⟩ := fields next keep
        obtain ⟨mid, accept, reasm, midEmpty, wake, ident, midSix⟩ :=
          deliver_notice_quiet ip now (scanned.owed_up.val.getD scanned.owed_up_start.val default) empty six
        obtain ⟨upper1, told⟩ := hupper upper
        have fewer : pendingLinkDrain next < n := by
          change scanned.owed_up_len.val + pendingArpCount scanned = l.owed_up_len.val + pendingArpCount l at balance
          have arps : pendingArpCount next = pendingArpCount scanned := by
            unfold pendingArpCount; rw [n8]
          unfold pendingLinkDrain
          rw [arps, nextLength]
          unfold pendingLinkDrain at count
          omega
        obtain ⟨l', ip', upper', tail, noUp, lo, frames, start, nextDue, nextArp, nextNd, nextReasm,
          nextEmpty, nextWake, nextIdent, nextNow, moved, _⟩ :=
          ih (pendingLinkDrain next) fewer next mid upper1 now midEmpty rfl
            (by rw [nextStart]; exact Nat.mod_lt _ (by decide)) (by rw [n1, n5]; exact ndQuiet)
            (by rw [n5]; exact hnow) (by rw [midSix]; exact six)
        have nextClock : clockAfter next now = next.now := by
          unfold clockAfter; rw [n1, ite_eq_right still]
        have final : l'.now = clockAfter l now := by
          rcases moved with h | h
          · rw [h, n1]
          · rw [h, nextClock, n1]
        refine ⟨l', ip', upper', ?_, noUp, lo.trans n2, frames.trans n3, start.trans n4,
          nextDue.trans n5, nextArp.trans n6, nextNd.trans n7, nextReasm.trans reasm, nextEmpty,
          nextWake.trans wake, nextIdent.trans ident, nextNow, .inr final, fun _ => final⟩
        rw [drain_link_up_loop_step_up_to UpperInst l next ip mid upper upper1 now _ pull accept told, tail]

end Slow

end StackDifftest
