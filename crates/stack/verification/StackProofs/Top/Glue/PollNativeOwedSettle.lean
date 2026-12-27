import StackProofs.Top.Glue.PollNativeOwedCheckRecords
import IpLayer.Lemmas.Queue.SlotPush
import FictionetLayerIp.Groups.Host_tick
import FictionetLayerIp.Groups.Host_settle_owed

/-! Exact physical prefix removal by the native owed IPv6 size check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerQueue IpLayerWire
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The saved packet's native IPv6 fixed-header read provides the destination
used by the actual path payload limit, and the saved slice exceeds it. -/
def NativeOwedTooBig (entries : Slice Pmtu6) (link : U32) (now expiry : U64)
    (packet : StackBoundary.Frame) : Prop :=
  ∃ first fixed limit cap,
    wire first.val = packet.bytes ∧
    fictionet_proto_ip.ipv6.fixed first = ok (some fixed) ∧
    path_payload6 entries link fixed.destination now expiry = ok limit ∧
    (UScalar.cast .Usize limit : Usize) + 40#usize = ok cap ∧
    ¬ first.len ≤ cap

variable {M A4 A6 R4 R6 Sl Re Msg Bytes P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Msg Bytes P4 P6}

local notation "Ring" => icmp.Icmp M A4 A6 R4 R6 Sl Re Msg Bytes P4 P6

private theorem native_owed_front_fitting_loop_suffix {entries : Slice Pmtu6} {link : U32}
    {now expiry : U64} {before : Ring}
    {hd : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    {queue : Msg} {bytes : Bytes} {capacity size start len : Usize}
    {frames : List StackBoundary.Frame}
    (owed : Owes mem before frames)
    (ran : icmp.Icmp.front_fitting_loop mem before entries link now expiry =
      ok (hd, queue, bytes, capacity, size, start, len)) :
    ∃ n, n ≤ frames.length ∧
      Owes mem ⟨queue, bytes, capacity, size, start, len⟩ (frames.drop n) ∧
      ∀ packet ∈ frames.take n, NativeOwedTooBig entries link now expiry packet := by
  induction frames generalizing before with
  | nil =>
    have empty : ¬ before.len > 0#usize := by
      have len := owed.frames_len
      change ¬ 0 < before.len.val
      simpa using congrArg (fun n : Nat => ¬ 0 < n) len.symm
    rw [icmp.Icmp.front_fitting_loop, ite_eq_right empty] at ran
    cases Library.ok_inj ran
    exact ⟨0, Nat.le_refl _, owed, by simp⟩
  | cons packet rest ih =>
    have positive : before.len > 0#usize := by
      have len := owed.frames_len
      change 0 < before.len.val
      simp only [List.length_cons] at len
      omega
    rw [icmp.Icmp.front_fitting_loop, ite_eq_left positive] at ran
    obtain ⟨first, read, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨fixed, parsed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨fits, tested, ran⟩ := Library.bind_ok_inv ran
    cases fits with
    | true =>
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact ⟨0, Nat.zero_le _, owed, by simp⟩
    | false =>
      obtain ⟨next, popped, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, pop⟩ := pop_spec mem before packet rest owed
      cases Library.ok_inj (pop.run.symm.trans popped)
      obtain ⟨n, count, tail, tooBig⟩ := ih pop.owes ran
      refine ⟨n + 1, Nat.succ_le_succ count, tail, ?_⟩
      intro p member
      rw [List.take_succ_cons, List.mem_cons] at member
      rcases member with rfl | later
      · cases fixed with
        | none => cases Library.ok_inj tested
        | some fixed =>
          obtain ⟨limit, looked, tested⟩ := Library.bind_ok_inv tested
          simp only [lift, bind_ok] at tested
          obtain ⟨cap, capRead, tested⟩ := Library.bind_ok_inv tested
          obtain ⟨_, firstRun, packetBytes⟩ := first_bytes_spec mem before p rest owed
          cases Library.ok_inj (firstRun.symm.trans read)
          have tooLarge : ¬ first.len ≤ cap :=
            decide_eq_false_iff_not.mp (Library.ok_inj tested)
          exact ⟨first, fixed, limit, cap, packetBytes, parsed, looked, capRead, tooLarge⟩
      · exact tooBig p later

/-- A literal native front-fitting return retains the exact suffix and
certifies the native failed path-limit comparison for each removed packet. -/
theorem native_owed_front_fitting_suffix {entries : Slice Pmtu6} {link : U32}
    {now expiry : U64} {before after : Ring}
    {hd : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    {frames : List StackBoundary.Frame}
    (owed : Owes mem before frames)
    (ran : icmp.Icmp.front_fitting mem before entries link (now, expiry) = ok (hd, after)) :
    ∃ n, n ≤ frames.length ∧ Owes mem after (frames.drop n) ∧
      ∀ packet ∈ frames.take n, NativeOwedTooBig entries link now expiry packet := by
  unfold icmp.Icmp.front_fitting at ran
  obtain ⟨⟨_, _, _, _, _, _, _⟩, looped, ran⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj ran).2
  exact native_owed_front_fitting_loop_suffix owed looped

/-- The actual host settlement selects the active PMTU6 entries and reads
the limit at the native maximum of its argument and stored clock. -/
theorem native_owed_settle_suffix
    {before after : Host M A4 A6 R4 R6 Sl Re Msg Bytes P4 P6}
    {now : U64} {frames : List StackBoundary.Frame}
    (owed : Owes mem before.icmp frames)
    (ran : Host.settle_owed mem before now = ok after) :
    ∃ (n : Nat) (raw active : Slice Pmtu6) (count : Usize),
      n ≤ frames.length ∧
      count = (if before.has_pmtu6 then before.path_mtu_entries.2 else 0#usize) ∧
      mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref before.pmtu6 = ok raw ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        raw { «end» := count } = ok active ∧
      Owes mem after.icmp (frames.drop n) ∧
      ∀ packet ∈ frames.take n,
        NativeOwedTooBig active before.payload_max.2 (core.cmp.impls.OrdU64.max now before.now)
          before.config.path_mtu_expiry_ms.2 packet := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨sizes, count⟩, counted, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  have countIs : count = (if before.has_pmtu6 then before.path_mtu_entries.2 else 0#usize) := by
    split at counted <;> rename_i yes
    · rw [ite_eq_left yes]
      exact (Library.ok_pair_inj counted).2.symm
    · rw [ite_eq_right yes]
      exact (Library.ok_pair_inj counted).2.symm
  obtain ⟨raw, read, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨active, took, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨limitTime, atTime, ran⟩ := Library.bind_ok_inv ran
  have limitTimeIs : limitTime = core.cmp.impls.OrdU64.max now before.now :=
    (Library.ok_inj atTime).symm
  subst limitTime
  obtain ⟨⟨_, ring⟩, fitted, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨n, num, suffix, lost⟩ := native_owed_front_fitting_suffix owed fitted
  have finalRing : after.icmp = ring := by
    split at ran
    · obtain ⟨⟨_, next⟩, ticked, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair] at ran
      cases Library.ok_inj ran
      unfold Host.tick at ticked
      obtain ⟨_, _, ticked⟩ := Library.bind_ok_inv ticked
      split at ticked <;> (cases (Library.ok_pair_inj ticked).2; rfl)
    · cases Library.ok_inj ran
      rfl
  exact ⟨n, raw, active, count, num, countIs, read, took, finalRing.symm ▸ suffix, lost⟩

namespace NativeOwedCheckedQueue

variable {R MB : Usize} {Kind : Type}

/-- Settlement removes the oldest original IDs, keeps all remaining
annotations verbatim, and produces no new birth or head callback. -/
theorem settle (current : NativeOwedCheckedQueue Kind)
    {before after : StackEffect.StackIp R MB} {now : U64}
    (reached : current.journal.At before)
    (ran : Host.settle_owed (ipMem R MB) before.host now = ok after.host) :
    ∃ (n : Nat) (next : NativeOwedCheckedQueue Kind) (active : Slice Pmtu6),
      n = before.host.icmp.len.val - after.host.icmp.len.val ∧
      next.journal.At after ∧
      next.journal.births = current.journal.births ∧ next.journal.consumed = current.journal.consumed ∧
      next.journal.pending = current.journal.pending.drop n ∧ next.checks = current.checks.drop n ∧
      ∀ entry ∈ current.journal.pending.take n,
        NativeOwedTooBig active before.host.payload_max.2
          (core.cmp.impls.OrdU64.max now before.host.now) before.host.config.path_mtu_expiry_ms.2 entry.2 := by
  obtain ⟨n, _, active, _, count, _, _, _, suffix, dropped⟩ :=
    native_owed_settle_suffix reached ran
  let journal : NativeOwedJournal Kind :=
    { births := current.journal.births
      consumed := current.journal.consumed
      pending := current.journal.pending.drop n
      ordered := by
        simp only [List.map_append, List.map_drop]
        exact ((List.Sublist.refl _).append (List.drop_sublist _ _)).trans
          (by simpa only [List.map_append] using current.journal.ordered) }
  have actual : journal.At after := by
    simpa only [NativeOwedJournal.At, journal, List.map_drop] using suffix
  have dropCount : n = before.host.icmp.len.val - after.host.icmp.len.val := by
    have countBefore := reached.frames_len
    have countAfter := suffix.frames_len
    simp only [List.length_drop, List.length_map] at count countBefore countAfter
    omega
  refine ⟨n, ⟨journal, _, List.forall₂_drop n current.aligned⟩, active,
    dropCount, actual, rfl, rfl, rfl, rfl, ?_⟩
  intro entry member
  apply dropped
  rw [← List.map_take]
  exact List.mem_map_of_mem member

end NativeOwedCheckedQueue

#print axioms native_owed_front_fitting_suffix
#print axioms native_owed_settle_suffix
#print axioms NativeOwedCheckedQueue.settle

end StackGlue.Poll
