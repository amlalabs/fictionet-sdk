import LinkLayer.Effect.RetryAfterPop
import LinkLayer.Effect.Advance

/-! # `Link::pull` and `Link::pull_owed`, the one place proofs read them

`Link::pull` keeps the link when nothing is owed up and no timer is due;
otherwise it runs `Link::pull_owed`. That moves the clock to the call's
(`advancedLink`), runs the timers and the ARP failure pass when they are due,
and then takes the first notice owed up and retries the router report
(`retryAfterPop`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

/-- The native notice represented by one queued item. -/
def LinkLayerState.queuedNotice : OwedUp → fictionet_interface_packets.ToIp (Slice U8)
  | .Address report => .Address report
  | .Parameters parameters => .Parameters parameters
  | .Unreachable hop => .Unreachable
      { next_hop := .V6 (core.num.U128.to_be_bytes hop), reason := .NoAnswer, packet := EMPTY_PACKET.to_slice }
  | .NoSource hop => .Unreachable
      { next_hop := .V6 (core.num.U128.to_be_bytes hop), reason := .NoSource, packet := EMPTY_PACKET.to_slice }
  | .GivenUp hop => .Unreachable
      { next_hop := .V6 (core.num.U128.to_be_bytes hop), reason := .PlaceNeeded, packet := EMPTY_PACKET.to_slice }
  | .Unreachable4 hop => .Unreachable
      { next_hop := .V4 (core.num.U32.to_be_bytes hop), reason := .NoAnswer, packet := EMPTY_PACKET.to_slice }

namespace LinkEffect

open LinkLayerState (queuedNotice)

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The timers and the ARP failure pass, each when due, take `s` to `swept`. -/
structure Swept (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (timed swept : Link M A N O N6 R6 D6 Ow OU) : Prop where
  timers : (if (advancedLink s now).now ≥ (advancedLink s now).due then
      discovery.Link.timers mem (advancedLink s now) (advancedLink s now).now
    else ok (advancedLink s now)) = ok timed
  arp : (if (advancedLink s now).now ≥ timed.arp_due then
      Link.fail_due_arp mem timed (advancedLink s now).now else ok timed) = ok swept

/-- `PullOwed mem s now answer s'`: `pull_owed` on `s` answers `answer` and leaves `s'`. -/
inductive PullOwed (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) :
    fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8)) →
      Link M A N O N6 R6 D6 Ow OU → Prop
  /-- Nothing is owed up after the passes. -/
  | nothing {timed swept : Link M A N O N6 R6 D6 Ow OU} (passes : Swept mem s now timed swept)
      (empty : swept.owed_up_len = 0#usize) : PullOwed s now .Nothing swept
  /-- The first notice goes up. -/
  | up {timed swept s' : Link M A N O N6 R6 D6 Ow OU} {ring : Slice OwedUp} {item : OwedUp}
      {capacity start len : Usize} (passes : Swept mem s now timed swept)
      (read : mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref swept.owed_up = ok ring)
      (found : Slice.index_usize ring swept.owed_up_start = ok item)
      (places : Link.up_capacity mem swept = ok capacity)
      (next : after swept.owed_up_start capacity = ok start)
      (count : len.val + 1 = swept.owed_up_len.val)
      (retry : retryAfterPop mem swept
        { swept with owed_up_start := start, owed_up_len := len } = ok s') :
      PullOwed s now (.Up (queuedNotice item)) s'

private theorem empty_packet :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl

/-- With nothing owed up after the passes, `pull_owed` answers `Nothing`. -/
theorem pull_owed_none {s timed swept : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    (passes : Swept mem s now timed swept) (empty : swept.owed_up_len = 0#usize) :
    Link.pull_owed mem s now = ok (.Nothing, swept) := by
  unfold Link.pull_owed
  rw [advance_eq, Std.bind_ok, passes.timers, Std.bind_ok, passes.arp, Std.bind_ok,
    ite_eq_left empty]

/-- Otherwise it hands up the first notice, once the router report's retry returns. -/
theorem pull_owed_first {s timed swept : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {ring : Slice OwedUp} {item : OwedUp} {capacity start len : Usize}
    (passes : Swept mem s now timed swept)
    (read : mem.coreconvertAsRefSelf_OwedUpSliceOwedUpInst.as_ref swept.owed_up = ok ring)
    (found : Slice.index_usize ring swept.owed_up_start = ok item)
    (places : Link.up_capacity mem swept = ok capacity)
    (next : after swept.owed_up_start capacity = ok start)
    (count : len.val + 1 = swept.owed_up_len.val) :
    Link.pull_owed mem s now = (do
      let out ← retryAfterPop mem swept { swept with owed_up_start := start, owed_up_len := len }
      ok (.Up (queuedNotice item), out)) := by
  have one : (1#usize).val = 1 := rfl
  have some : ¬ swept.owed_up_len = 0#usize := by
    intro none
    rw [none] at count
    exact Nat.succ_ne_zero _ count
  obtain ⟨rest, sub, restVal⟩ := Library.sub_ok swept.owed_up_len 1#usize (by omega)
  obtain rfl : rest = len := UScalar.eq_of_val_eq (by omega)
  unfold Link.pull_owed
  rw [advance_eq, Std.bind_ok, passes.timers, Std.bind_ok, passes.arp, Std.bind_ok,
    ite_eq_right some, read, Std.bind_ok, found, Std.bind_ok, places, Std.bind_ok, next,
    Std.bind_ok, sub, Std.bind_ok]
  cases medium : swept.medium <;> cases item <;>
    simp [retryAfterPop, medium, queuedNotice, lift, empty_packet, Std.bind_ok]

theorem pull_owed_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (answer : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8)))
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.pull_owed mem s now = ok (answer, s') ↔ PullOwed mem s now answer s' := by
  have one : (1#usize).val = 1 := rfl
  constructor
  · intro run
    unfold Link.pull_owed at run
    rw [advance_eq, Std.bind_ok] at run
    obtain ⟨timed, timers, run⟩ := Library.bind_ok_inv run
    obtain ⟨swept, arp, run⟩ := Library.bind_ok_inv run
    by_cases empty : swept.owed_up_len = 0#usize
    · rw [ite_eq_left empty] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .nothing ⟨timers, arp⟩ empty
    · rw [ite_eq_right empty] at run
      obtain ⟨ring, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨item, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨capacity, places, run⟩ := Library.bind_ok_inv run
      obtain ⟨start, next, run⟩ := Library.bind_ok_inv run
      obtain ⟨len, sub, run⟩ := Library.bind_ok_inv run
      obtain ⟨out, retry, run⟩ := Library.bind_ok_inv run
      have count : len.val + 1 = swept.owed_up_len.val := by
        have := Library.sub_ok_val sub
        omega
      have retried : retryAfterPop mem swept
          { swept with owed_up_start := start, owed_up_len := len } = ok out := by
        cases medium : swept.medium <;> simpa [retryAfterPop, medium, Std.bind_ok] using retry
      have answers : ok (.Up (queuedNotice item), out) = ok (answer, s') := by
        cases item <;> simpa only [queuedNotice, lift, empty_packet, Std.bind_ok] using run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answers
      exact .up ⟨timers, arp⟩ read found places next count retried
  · intro effect
    cases effect with
    | nothing passes empty => exact pull_owed_none mem passes empty
    | up passes read found places next count retry =>
      rw [pull_owed_first mem passes read found places next count, retry, Std.bind_ok]

/-- Nothing is owed up at `now` and no timer is due. -/
abbrev Quiet (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Prop :=
  ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true

/-- A quiet `pull` keeps the link. -/
theorem pull_quiet {s : Link M A N O N6 R6 D6 Ow OU} {now : U64} (quiet : Quiet s now) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  rw [ite_eq_left quiet]

/-- Any other `pull` is `pull_owed`. -/
theorem pull_busy {s : Link M A N O N6 R6 D6 Ow OU} {now : U64} (busy : ¬ Quiet s now) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = Link.pull_owed mem s now := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  rw [ite_eq_right busy]

/-- A record the link hands IP that is not a packet: an address report,
link parameters, or an unreachable next hop. -/
def UpNotice : fictionet_interface_packets.ToIp (Slice U8) → Prop
  | .Packet _ => False
  | _ => True

/-- `pull_owed` hands up only notices. -/
theorem pull_owed_up_notice (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Up x, s')) : UpNotice x := by
  cases (pull_owed_effect mem s now _ s').mp h with
  | @up _ _ _ _ item => cases item <;> trivial

/-- **`pull` hands up only notices.** -/
theorem pull_up_notice (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Up x, s')) : UpNotice x := by
  by_cases quiet : Quiet s now
  · rw [pull_quiet mem quiet] at h
    cases (Library.ok_pair_inj h).1
  · exact pull_owed_up_notice mem s now (pull_busy mem quiet ▸ h)

/-- **`pull_owed` that finds nothing** is its passes, which left nothing
owed up. -/
theorem pull_owed_nothing (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Nothing, s')) :
    ∃ s2,
      (if (advancedLink s now).now ≥ (advancedLink s now).due then
          discovery.Link.timers mem (advancedLink s now) (advancedLink s now).now
        else ok (advancedLink s now)) = ok s2 ∧
      (if (advancedLink s now).now ≥ s2.arp_due then
          Link.fail_due_arp mem s2 (advancedLink s now).now else ok s2) = ok s' ∧
      s'.owed_up_len = 0#usize := by
  cases (pull_owed_effect mem s now _ s').mp h with
  | nothing passes empty => exact ⟨_, passes.timers, passes.arp, empty⟩

/-- **`pull` that finds nothing** took the fast path or ran `pull_owed`. -/
theorem pull_nothing_read (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Nothing, s')) :
    (s.owed_up_len = 0#usize ∧ now < s.due ∧ s' = s) ∨
      Link.pull_owed mem s now = ok (.Nothing, s') := by
  by_cases quiet : Quiet s now
  · rw [pull_quiet mem quiet] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at quiet
    exact .inl ⟨quiet.1.1, quiet.1.2, (Library.ok_pair_inj h).2.symm⟩
  · exact .inr (pull_busy mem quiet ▸ h)

/-- With nothing owed up and no timer due, `pull` keeps the link. -/
theorem pull_fast (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    (up : s.owed_up_len = 0#usize) (early : now < s.due) (arpEarly : now < s.arp_due) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Nothing, s) :=
  pull_quiet mem (by simp [Quiet, up, early, arpEarly])

/-- Read the pop after the timer passes and any retry of the router report. -/
theorem pull_owed_pops (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.pull_owed mem s now = ok (.Up x, s')) :
    ∃ s2 s3 popped,
      (if (advancedLink s now).now ≥ (advancedLink s now).due then
          discovery.Link.timers mem (advancedLink s now) (advancedLink s now).now
        else ok (advancedLink s now)) = ok s2 ∧
      (if (advancedLink s now).now ≥ s2.arp_due then
          Link.fail_due_arp mem s2 (advancedLink s now).now else ok s2) = ok s3 ∧
      popped.owed_up_len.val + 1 = s3.owed_up_len.val ∧
      popped = { s3 with owed_up_start := popped.owed_up_start, owed_up_len := popped.owed_up_len } ∧
      retryAfterPop mem s3 popped = ok s' ∧
      ∃ capacity, Link.up_capacity mem s3 = ok capacity ∧
        after s3.owed_up_start capacity = ok popped.owed_up_start := by
  cases (pull_owed_effect mem s now _ s').mp h with
  | @up _ swept _ _ _ _ start len passes _ _ places next count retry =>
    exact ⟨_, swept, { swept with owed_up_start := start, owed_up_len := len },
      passes.timers, passes.arp, count, rfl, retry, _, places, next⟩

/-- **`pull` that hands a notice up ran `pull_owed`.** -/
theorem pull_up_owed (s : Link M A N O N6 R6 D6 Ow OU) (now : U64)
    {x : fictionet_interface_packets.ToIp (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      mem s now = ok (.Up x, s')) : Link.pull_owed mem s now = ok (.Up x, s') := by
  by_cases quiet : Quiet s now
  · rw [pull_quiet mem quiet] at h
    cases (Library.ok_pair_inj h).1
  · exact pull_busy mem quiet ▸ h

end LinkEffect
