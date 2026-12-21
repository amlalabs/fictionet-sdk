import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Step.NoHangs.Burst
import IpWork.ExpiryQueueLengthFrame
import IpWork.SettlementCapacityFrame
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollNativeOwedExpireSlots

/-! # The work of IP falls with each message that leaves

Read from the native calls alone: a reassembly that ends frees its slot and queues one message at
most. So `prepare` adds no work, and what it found leaves the queue with `emit` or `unsent`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerReassemble IpLayerHost IpLayerExpire IpLayerTop IpLayerSend
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private abbrev IpHost (R MB : Usize) := Host (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
  (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize) (Std.Array reasm.Slot 4#usize) (Std.Array U8 R)
  (Std.Array icmp.Message 4#usize) (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)

private theorem branch {α : Type} {c : Prop} [Decidable c] {yes no answer : Result α}
    (run : (if c then yes else no) = answer) : (c ∧ yes = answer) ∨ (¬ c ∧ no = answer) := by
  split at run
  · exact .inl ⟨by assumption, run⟩
  · exact .inr ⟨by assumption, run⟩

/-- `Ip::prepare` from the host whose clock moved and whose identifiers were aged. -/
private def prepareRest (ip : StackEffect.StackIp R MB) (start : IpHost R MB) (now : U64) :
    Result (Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) ×
      StackEffect.StackIp R MB) := do
  let clocked ← Host.path_mtu_clock (ipMem R MB) start now
  let settled ← if clocked.icmp.len != 0#usize then Host.settle_owed (ipMem R MB) clocked now else ok clocked
  let aged ←
    if ip.reasm.earliest != core.num.U64.MAX then do
      let eff ← if now > settled.now then ok now else ok settled.now
      let wake ← reasm.Reassembly.wake (ipMem R MB) ip.reasm
      if wake <= eff then Ip.expire (ipMem R MB) { ip with host := settled } eff
      else ok { ip with host := settled }
    else ok { ip with host := settled }
  let front ← icmp.Icmp.front (ipMem R MB) aged.host.icmp
  match front with
  | none => ok (none, aged)
  | some unit =>
    let eff ← lift (core.cmp.impls.OrdU64.max now aged.host.now)
    match aged.retry with
    | none => if aged.deferred_at = eff then ok (none, aged) else ok (front, aged)
    | some waiting =>
      let (hop, retry) := waiting
      let same ← icmp.same_hop hop unit.requested.next_hop
      if same then
        match retry with
        | .At when =>
          if eff >= when then
            let free ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) aged
            ok (front, free)
          else ok (none, aged)
        | .OnLowerProgress => ok (none, aged)
      else
        let free ← Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) aged
        ok (front, free)

/-- A reassembly that ends leaves the number of places. -/
private theorem end_slot_places {ip done : StackEffect.StackIp R MB} {now : U64} {slot : Usize}
    (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) : done.reasm.count = ip.reasm.count := by
  unfold Ip.end_slot at run
  iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨freed, freeing, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]
  change freed.count = ip.reasm.count
  unfold reasm.Reassembly.free at freeing
  iterate 3 obtain ⟨_, _, freeing⟩ := Library.bind_ok_inv freeing
  obtain ⟨⟨_, _⟩, _, freeing⟩ := Library.bind_ok_inv freeing
  obtain ⟨⟨_, _⟩, _, freeing⟩ := Library.bind_ok_inv freeing
  unfold reasm.Reassembly.recount at freeing
  iterate 2 obtain ⟨_, _, freeing⟩ := Library.bind_ok_inv freeing
  rw [← Library.ok_inj freeing]

/-- The slot whose reassembly ends is freed, and no other memory of IP is written. -/
private theorem end_slot_frees {ip done : StackEffect.StackIp R MB} {now : U64} {slot : Usize} (run : Ip.end_slot (ipMem R MB) ip slot now = ok done) :
    reasm.Reassembly.free (ipMem R MB) ip.reasm slot = ok done.reasm := by
  unfold Ip.end_slot at run
  iterate 5 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨freed, freeing, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]; exact freeing

private noncomputable abbrev Work (s : StackEffect.StackIp R MB) : Nat := ipBurst (ipMem R MB) s

private theorem active_slots (s : StackEffect.StackIp R MB) :
    activeSlots (ipMem R MB) s = (s.reasm.slots.val.take s.reasm.count.val).countP (·.phase.isActive) := by
  have has : ∃ ss, (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss := ⟨_, rfl⟩
  unfold activeSlots
  rw [dite_eq_left has]
  have is := Classical.choose_spec has
  have same : Classical.choose has = s.reasm.slots.to_slice := (Library.ok_inj is).symm
  rw [same, Array.val_to_slice]

private theorem work_eq {a b : StackEffect.StackIp R MB} (reasm : b.reasm = a.reasm) :
    Work b + a.host.icmp.len.val = Work a + b.host.icmp.len.val := by
  unfold Work ipBurst
  rw [active_slots, active_slots, reasm]; omega

private theorem recount_slots {r after : reasm.Reassembly _ _ _ _ _ _ _ _ _ _ _}
    (ran : reasm.Reassembly.recount (ipMem R MB) r = ok after) : after.slots = r.slots := by
  unfold reasm.Reassembly.recount at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

/-- One message less, and no slot in use more. -/
private theorem work_lt {ip a b : StackEffect.StackIp R MB} (reasm : b.reasm = a.reasm) (le : Work a ≤ Work ip)
    (popped : b.host.icmp.len.val + 1 = a.host.icmp.len.val) : Work b < Work ip := by
  have := work_eq reasm
  omega

/-- The slot that ended was in use, and is free. -/
private theorem end_slot_work {before after : StackEffect.StackIp R MB} {at_ : Usize} {now : U64}
    (within : at_ < before.reasm.count)
    (check : reasm.Reassembly.expired (ipMem R MB) before.reasm at_ now = ok true)
    (run : Ip.end_slot (ipMem R MB) before at_ now = ok after) : Work after ≤ Work before := by
  obtain ⟨_, counted⟩ := (fictionet_layer_ip.Counted.Ip.end_slot.erase (ipMem R MB) before at_ now _).mp run
  have queue := fictionet_layer_ip.Counted.Ip.end_slot_queue_len_le (ipMem R MB) before at_ now counted
  have count := end_slot_places run
  have freed := end_slot_frees run
  obtain ⟨old, read, used⟩ : ∃ old, before.reasm.slots.val[at_.val]? = some old ∧ old.phase.isActive = true := by
    unfold reasm.Reassembly.expired at check
    obtain ⟨slots, is, check⟩ := Library.bind_ok_inv check
    cases Library.ok_inj is
    obtain ⟨old, index, check⟩ := Library.bind_ok_inv check
    refine ⟨old, ?_, ?_⟩
    · unfold Slice.index_usize at index
      split at index
      · simp at index
      · rename_i found
        rw [← Library.ok_inj index]; rw [Slice.getElem?_Usize_eq] at found
        exact (congrArg (·[at_.val]?) (Array.val_to_slice before.reasm.slots)).symm.trans found
    · cases phase : old.phase <;> simp_all [reasm.Phase.isActive]
  obtain ⟨new, written, free⟩ : ∃ new, after.reasm.slots.val = before.reasm.slots.val.set at_.val new ∧
      new.phase.isActive = false := by
    unfold reasm.Reassembly.free at freed
    iterate 3 obtain ⟨_, _, freed⟩ := Library.bind_ok_inv freed
    obtain ⟨⟨_, _⟩, taken, freed⟩ := Library.bind_ok_inv freed
    simp only [Std.uncurry_apply_pair] at freed
    obtain ⟨⟨_, _⟩, index, counts⟩ := Library.bind_ok_inv freed
    simp only [Std.uncurry_apply_pair] at counts
    change Array.Insts.CoreConvertAsMutSlice.as_mut before.reasm.slots = _ at taken
    rw [LinkLayerState.array_as_mut_eq] at taken
    cases Library.ok_inj taken
    rw [recount_slots counts]
    exact ⟨_, (LinkLayerResCap.slice_index_mut_ok_bounds before.reasm.slots at_ _ _ index).2.2 _, rfl⟩
  have below : at_.val < before.reasm.count.val := within
  have long := (List.getElem?_eq_some_iff.mp read).1
  have inTake : at_.val < (before.reasm.slots.val.take before.reasm.count.val).length := by
    rw [List.length_take]; omega
  have one : 0 < (before.reasm.slots.val.take before.reasm.count.val).countP (·.phase.isActive) := by
    refine List.countP_pos_iff.mpr ⟨old, ?_, used⟩
    refine List.mem_of_getElem? (i := at_.val) ?_
    rw [List.getElem?_take_of_lt below]; exact read
  have fewer : activeSlots (ipMem R MB) after + 1 = activeSlots (ipMem R MB) before := by
    rw [active_slots, active_slots, count, written, List.take_set, List.countP_set inTake]
    have was : (before.reasm.slots.val.take before.reasm.count.val)[at_.val] = old := by
      rw [List.getElem_take]; exact (List.getElem?_eq_some_iff.mp read).2
    simp only [was, used, free, ↓reduceIte, Bool.false_eq_true]
    omega
  unfold Work ipBurst
  omega

private theorem expire_work {before after : StackEffect.StackIp R MB} {now : U64}
    (run : Ip.expire (ipMem R MB) before now = ok after) : Work after ≤ Work before := by
  obtain ⟨_, _, slots⟩ := native_ip_expire_slots run
  clear run
  generalize 0#usize = at_ at slots
  induction slots with
  | done => exact Nat.le_refl _
  | live _ _ _ _ ih => exact ih
  | expired within check ended _ _ _ ih => exact ih.trans (end_slot_work within check ended)

private theorem tick_queue {host after : IpHost R MB} {now eff : U64}
    (run : Host.tick (ipMem R MB) host now = ok (eff, after)) : after.icmp = host.icmp := by
  unfold Host.tick at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> (cases Library.ok_inj run; rfl)

private theorem prepare_from_work {ip done : StackEffect.StackIp R MB} {host : IpHost R MB} {now : U64}
    {o} (run : prepareRest ip host now = ok (o, done)) :
    Work done ≤ Work { ip with host } ∧ (o ≠ none → done.host.icmp.len ≠ 0#usize) := by
  unfold prepareRest at run
  obtain ⟨clocked, clocking, run⟩ := Library.bind_ok_inv run
  obtain ⟨settled, settling, run⟩ := Library.bind_ok_inv run
  obtain ⟨aged, aging, run⟩ := Library.bind_ok_inv run
  obtain ⟨front, asked, run⟩ := Library.bind_ok_inv run
  have first : clocked.icmp = host.icmp := by
    unfold Host.path_mtu_clock at clocking
    split at clocking
    · obtain ⟨⟨_, _⟩, ticked, clocking⟩ := Library.bind_ok_inv clocking
      cases Library.ok_inj clocking
      exact tick_queue ticked
    · cases Library.ok_inj clocking; rfl
  have second : settled.icmp.len.val ≤ clocked.icmp.len.val := by
    split at settling
    · obtain ⟨_, counted⟩ := (fictionet_layer_ip.Counted.Host.settle_owed.erase (ipMem R MB) clocked now _).mp settling
      exact fictionet_layer_ip.Counted.Host.settle_owed_queue_len_le (ipMem R MB) clocked now counted
    · cases Library.ok_inj settling; exact Nat.le_refl _
  have third : Work aged ≤ Work { ip with host := settled } := by
    split at aging
    · obtain ⟨_, _, aging⟩ := Library.bind_ok_inv aging
      obtain ⟨_, _, aging⟩ := Library.bind_ok_inv aging
      split at aging
      · exact expire_work aging
      · cases Library.ok_inj aging; exact Nat.le_refl _
    · cases Library.ok_inj aging; exact Nat.le_refl _
  have fourth := work_eq (a := { ip with host }) (b := { ip with host := settled }) rfl
  rw [first] at second
  dsimp only at fourth
  have whole : Work aged ≤ Work { ip with host } := by omega
  have some_ : front ≠ none → aged.host.icmp.len ≠ 0#usize := by
    intro has empty
    unfold icmp.Icmp.front at asked
    rw [ite_eq_left empty] at asked
    exact has (Library.ok_inj asked).symm
  have freed {free : StackEffect.StackIp R MB}
      (un : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked (ipMem R MB) aged = ok free) :
      free.host = aged.host ∧ free.reasm = aged.reasm := by
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at un
    cases Library.ok_inj un; exact ⟨rfl, rfl⟩
  have asFreed {free : StackEffect.StackIp R MB} (is : free.host = aged.host ∧ free.reasm = aged.reasm) (has : front ≠ none) :
      Work free ≤ Work { ip with host } ∧ free.host.icmp.len ≠ 0#usize := by
    have same := work_eq is.2
    rw [is.1] at same ⊢
    exact ⟨by omega, some_ has⟩
  cases front with
  | none => cases Library.ok_inj run; exact ⟨whole, fun no => (no rfl).elim⟩
  | some unit =>
    have is := some_ (by exact nofun)
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases waits : aged.retry with
    | none =>
      simp only [waits] at run
      split at run <;> (cases Library.ok_inj run; exact ⟨whole, fun _ => is⟩)
    | some waiting =>
      obtain ⟨hop, retry⟩ := waiting
      simp only [waits] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases retry with
        | At _ =>
          dsimp only at run
          split at run
          · obtain ⟨_, un, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            exact ⟨(asFreed (freed un) (by exact nofun)).1, fun _ => (asFreed (freed un) (by exact nofun)).2⟩
          · cases Library.ok_inj run; exact ⟨whole, fun _ => is⟩
        | OnLowerProgress => cases Library.ok_inj run; exact ⟨whole, fun _ => is⟩
      · obtain ⟨_, un, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨(asFreed (freed un) (by exact nofun)).1, fun _ => (asFreed (freed un) (by exact nofun)).2⟩

private theorem prepare_work {ip done : StackEffect.StackIp R MB} {now : U64} {o}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip now =
      ok (o, done)) : Work done ≤ Work ip ∧ (o ≠ none → done.host.icmp.len ≠ 0#usize) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  obtain ⟨clock, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨wake, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨moved, moving, run⟩ := Library.bind_ok_inv run
  have first : moved.icmp = ip.host.icmp := by
    split at moving
    · rw [set_now_route_cache_eq] at moving
      cases Library.ok_inj moving; rfl
    · cases Library.ok_inj moving; rfl
  have tail {start : IpHost R MB} (same : start.icmp = ip.host.icmp)
      (run : prepareRest ip start clock = ok (o, done)) : Work done ≤ Work ip ∧ (o ≠ none → done.host.icmp.len ≠ 0#usize) := by
    obtain ⟨le, has⟩ := prepare_from_work run
    have eq := work_eq (a := ip) (b := { ip with host := start }) rfl
    dsimp only at eq
    rw [same] at eq
    exact ⟨by omega, has⟩
  obtain ⟨fields, aged, run⟩ := Library.bind_ok_inv run
  rcases branch aged with ⟨_, aged⟩ | ⟨_, aged⟩
  swap
  · cases Library.ok_inj aged
    exact tail (start := moved) first run
  rcases branch aged with ⟨_, aged⟩ | ⟨_, aged⟩
  · obtain ⟨⟨_, ticked⟩, ticking, aged⟩ := Library.bind_ok_inv aged
    cases Library.ok_inj aged
    exact tail (start := { ticked with ident4_wake := 0#u64 }) ((tick_queue ticking).trans first) run
  rcases branch aged with ⟨_, aged⟩ | ⟨_, aged⟩
  · obtain ⟨⟨_, ticked⟩, ticking, aged⟩ := Library.bind_ok_inv aged
    cases Library.ok_inj aged
    exact tail (start := { ticked with ident4_wake := 0#u64 }) ((tick_queue ticking).trans first) run
  · cases Library.ok_inj aged
    exact tail (start := moved) first run

private theorem pop_queue {before after : _} (run : icmp.Icmp.pop (ipMem R MB) before = ok after)
    (some_ : before.len ≠ 0#usize) : after.len.val + 1 = before.len.val := by
  unfold icmp.Icmp.pop at run
  rw [ite_eq_right some_] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, less, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have value := Library.sub_val less
  have positive : before.len.val ≠ 0 := fun zero => some_ (UScalar.eq_of_val_eq zero)
  have one : (1#usize : Usize).val = 1 := rfl
  dsimp only
  omega

theorem ip_prepare_burst_le {ip ip' : StackDriven.IpState R MB} {now : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip now =
      ok (o, ip')) : ipBurst (ipMem R MB) ip' ≤ ipBurst (ipMem R MB) ip := (prepare_work hprep).1

theorem ip_emit_after_prepare_burst_lt {ip ip1 ip2 : StackDriven.IpState R MB} {now : U64}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)} {out out' : Slice U8}
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip now =
      ok (some hd, ip1))
    (hemit : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit (ipMem R MB) ip1 now out =
      ok (ip2, out')) : ipBurst (ipMem R MB) ip2 < ipBurst (ipMem R MB) ip := by
  obtain ⟨le, some_⟩ := prepare_work hprep
  have some_ := some_ (by exact nofun)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit at hemit
  obtain ⟨⟨_, ticked⟩, ticking, hemit⟩ := Library.bind_ok_inv hemit
  obtain ⟨⟨queue, _⟩, popping, hemit⟩ := Library.bind_ok_inv hemit
  cases Library.ok_inj hemit
  have same := tick_queue ticking
  have popped : queue.len.val + 1 = ip1.host.icmp.len.val := by
    rw [← same] at some_ ⊢
    unfold icmp.Icmp.pop_into at popping
    rw [ite_eq_right some_] at popping
    iterate 4 obtain ⟨_, _, popping⟩ := Library.bind_ok_inv popping
    obtain ⟨_, pop, popping⟩ := Library.bind_ok_inv popping
    cases Library.ok_inj popping
    exact pop_queue pop some_
  exact work_lt (a := ip1) rfl le popped

theorem ip_unsent_after_prepare_burst_lt {ip ip1 ip2 : StackDriven.IpState R MB} {now : U64}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)} {why : fictionet_interface_datagrams.SendRefusal}
    (hprep : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare (ipMem R MB) ip now =
      ok (some hd, ip1))
    (hunsent : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent (ipMem R MB) ip1 now why =
      ok ip2) : ipBurst (ipMem R MB) ip2 < ipBurst (ipMem R MB) ip := by
  obtain ⟨le, some_⟩ := prepare_work hprep
  have some_ := some_ (by exact nofun)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at hunsent
  obtain ⟨queue, pop, hunsent⟩ := Library.bind_ok_inv hunsent
  cases Library.ok_inj hunsent
  exact work_lt (a := ip1) rfl le (pop_queue pop some_)

#print axioms ip_prepare_burst_le
#print axioms ip_emit_after_prepare_burst_lt
#print axioms ip_unsent_after_prepare_burst_lt

end StackGlue.Poll
