import StackProofs.Top.Glue.PollNativeOwedPrepareExpire
import StackProofs.Top.Glue.PollNativeOwedSettle
import StackProofs.Top.Glue.PollNativeOwedTimeoutAppend
import StackProofs.Lemmas.Driven.IpMemory

/-! The exact native owed queue before and after the preparation stages. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackDifftest (StackHost)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open IpLayerQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Settlement either skips the empty ring or removes its exact too-large
prefix. The limit comes from the literal active PMTU6 slice. -/
inductive NativePrepareQueueSettle (clock : U64) (aged : StackHost R MB)
    (frames : List StackBoundary.Frame) : StackHost R MB → Nat → Prop
  | empty (zero : aged.icmp.len = 0#usize) : NativePrepareQueueSettle clock aged frames aged 0
  | checked {settled : StackHost R MB} {n : Nat} {raw active : Slice Pmtu6} {count : Usize}
      (call : Host.settle_owed (ipMem R MB) aged clock = ok settled)
      (bound : n ≤ frames.length)
      (countOf : count = if aged.has_pmtu6 then aged.path_mtu_entries.2 else 0#usize)
      (read : (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref aged.pmtu6 = ok raw)
      (sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        raw { «end» := count } = ok active)
      (removed : ∀ packet ∈ frames.take n,
        NativeOwedTooBig active aged.payload_max.2 (core.cmp.impls.OrdU64.max clock aged.now)
          aged.config.path_mtu_expiry_ms.2 packet) :
      NativePrepareQueueSettle clock aged frames settled n

private theorem settle_keeps_address_counts {aged settled : StackHost R MB} {clock : U64}
    (ran : Host.settle_owed (ipMem R MB) aged clock = ok settled) :
    settled.v4_len = aged.v4_len ∧ settled.v6_len = aged.v6_len := by
  unfold Host.settle_owed at ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  iterate 3 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    unfold Host.tick at tick
    obtain ⟨_, _, tick⟩ := Library.bind_ok_inv tick
    split at tick <;> (cases (Library.ok_pair_inj tick).2; exact ⟨rfl, rfl⟩)
  · cases Library.ok_inj ran
    exact ⟨rfl, rfl⟩

private theorem native_prepare_settle_queue {aged settled : StackHost R MB} {clock : U64}
    {frames : List StackBoundary.Frame} (owed : Owes (ipMem R MB) aged.icmp frames)
    (ran : (if aged.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) aged clock else ok aged) =
      ok settled) :
    ∃ removed, NativePrepareQueueSettle clock aged frames settled removed ∧
      Owes (ipMem R MB) settled.icmp (frames.drop removed) ∧
      settled.v4_len = aged.v4_len ∧ settled.v6_len = aged.v6_len := by
  by_cases active : (aged.icmp.len != 0#usize) = true
  · rw [ite_eq_left active] at ran
    obtain ⟨n, _, _, _, bound, count, read, sliced, suffix, removed⟩ :=
      native_owed_settle_suffix owed ran
    exact ⟨n, .checked ran bound count read sliced removed, suffix, settle_keeps_address_counts ran⟩
  · rw [ite_eq_right active] at ran
    cases Library.ok_inj ran
    have zero : aged.icmp.len = 0#usize := UScalar.eq_of_val_eq (by simpa using active)
    exact ⟨0, .empty zero, owed, rfl, rfl⟩

/-- The expiry decision enriches its native scan with ordered packet
appends. The two skip branches preserve the entire entry state. -/
inductive NativePrepareQueueGrowth (clock : U64) (entry : StackIp R MB)
    (frames : List StackBoundary.Frame) :
    {after : StackIp R MB} → NativePrepareExpireScan clock entry after → List StackBoundary.Frame → Prop
  | idle (empty : entry.reasm.earliest = core.num.U64.MAX) :
      NativePrepareQueueGrowth clock entry frames (.idle empty) []
  | waits (scheduled : entry.reasm.earliest ≠ core.num.U64.MAX) {wake : U64}
      (read : reasm.Reassembly.wake (ipMem R MB) entry.reasm = ok wake)
      (later : ¬ wake ≤ (if clock > entry.host.now then clock else entry.host.now)) :
      NativePrepareQueueGrowth clock entry frames (.waits scheduled read later) []
  | expired {after : StackIp R MB} (scheduled : entry.reasm.earliest ≠ core.num.U64.MAX)
      {wake scanClock : U64} {added : List StackBoundary.Frame}
      (read : reasm.Reassembly.wake (ipMem R MB) entry.reasm = ok wake)
      (due : wake ≤ (if clock > entry.host.now then clock else entry.host.now))
      (time : layer.call_time (if clock > entry.host.now then clock else entry.host.now) = ok scanClock)
      (scan : NativeOwedExpireSlots scanClock 0#usize entry after)
      (growth : NativeOwedExpiryAppends scanClock scan frames added) :
      NativePrepareQueueGrowth clock entry frames (.expires scheduled read due time scan) added

private theorem ring_count_fits {entry : StackIp R MB} {frames : List StackBoundary.Frame}
    (owed : Owes (ipMem R MB) entry.host.icmp frames) :
    entry.host.icmp.count.val + entry.host.icmp.count.val ≤ Usize.max := by
  obtain ⟨messages, _, arena⟩ := owed.slices
  have read := arena.queue_ref
  change ok entry.host.icmp.queue.to_slice = ok messages at read
  cases Library.ok_inj read
  have fits : entry.host.icmp.count.val ≤ 4 := by simpa using arena.message_room
  have capacity : (8#usize : Usize).val ≤ Usize.max := by scalar_tac
  change 8 ≤ Usize.max at capacity
  omega

private theorem NativePrepareExpireScan.queue_growth {entry after : StackIp R MB} {clock : U64}
    {frames : List StackBoundary.Frame} (scan : NativePrepareExpireScan clock entry after)
    (owed : Owes (ipMem R MB) entry.host.icmp frames)
    (fits4 : entry.host.v4_len.val ≤ 4) (fits6 : entry.host.v6_len.val ≤ 4) :
    ∃ added, NativePrepareQueueGrowth clock entry frames scan added ∧
      Owes (ipMem R MB) after.host.icmp (frames ++ added) := by
  cases scan with
  | idle empty => exact ⟨[], .idle empty, by simpa only [List.append_nil] using owed⟩
  | waits scheduled read later =>
    exact ⟨[], .waits scheduled read later, by simpa only [List.append_nil] using owed⟩
  | expires scheduled read due time scan =>
    obtain ⟨added, growth, next, _, _, _⟩ :=
      scan.appends StackDriven.ipMem_laws fits4 fits6 (ring_count_fits owed) owed
    exact ⟨added, .expired scheduled read due time scan growth, next⟩

/-- The physical queue changes of the actual prepare call. Its two lists
are identified by the same native settlement and expiration witnesses. -/
abbrev NativeOwedPrepareQueue (before after : StackIp R MB) (now : U64)
    (offer : Option (layer.Header (fictionet_interface_packets.Frame U32)))
    (frames : List StackBoundary.Frame) : Prop :=
    ∃ (clock : U64) (aged settled : StackHost R MB) (expired : StackIp R MB)
      (front : Option (layer.Header (fictionet_interface_packets.Frame U32))) (removed : Nat)
      (added : List StackBoundary.Frame)
      (scan : NativePrepareExpireScan clock { before with host := settled } expired),
      layer.call_time now = ok clock ∧
      NativePrepareHostFrame before.host aged ∧
      NativePrepareQueueSettle clock aged frames settled removed ∧
      nativePrepareExpireCall clock { before with host := settled } = ok expired ∧
      NativePrepareQueueGrowth clock { before with host := settled } (frames.drop removed) scan added ∧
      icmp.Icmp.front (ipMem R MB) expired.host.icmp = ok front ∧
      (offer = none ∨ offer = front) ∧
      after.host = expired.host ∧ after.reasm = expired.reasm ∧
      Owes (ipMem R MB) after.host.icmp (frames.drop removed ++ added)

/-- One actual prepare preserves the original FIFO suffix following native
settlement, then appends exactly the typed timeout packets of its own scan.
The bounds are those of the original reached host. -/
theorem native_owed_prepare_queue {before after : StackIp R MB} {now : U64}
    {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    {frames : List StackBoundary.Frame}
    (ran : (ipTakes R MB).LayerInst.prepare before now = ok (offer, after))
    (owed : Owes (ipMem R MB) before.host.icmp frames)
    (fits4 : before.host.v4_len.val ≤ 4) (fits6 : before.host.v6_len.val ≤ 4) :
    NativeOwedPrepareQueue before after now offer frames := by
  obtain ⟨clock, aged, settled, expired, front, callTime, age, settle, expiry, scan,
    frontRead, offered, sameHost, sameReasm⟩ := native_owed_prepare_expiry_fields ran
  obtain ⟨removed, settledPrefix, suffix, settled4, settled6⟩ :=
    native_prepare_settle_queue (age.ring.symm ▸ owed) settle
  have fit4 : settled.v4_len.val ≤ 4 := by rw [settled4, age.len4]; exact fits4
  have fit6 : settled.v6_len.val ≤ 4 := by rw [settled6, age.len6]; exact fits6
  obtain ⟨added, growth, finalQueue⟩ := scan.queue_growth suffix fit4 fit6
  exact ⟨clock, aged, settled, expired, front, removed, added, scan, callTime, age, settledPrefix,
    expiry, growth, frontRead, offered, sameHost, sameReasm, sameHost.symm ▸ finalQueue⟩

#print axioms native_owed_prepare_queue

end StackGlue.Poll
