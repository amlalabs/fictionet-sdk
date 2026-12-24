import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeQueue
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReread
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollReceivePrepPull
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.Takes
import UdpLayer.Effect.Arrive

/-! # Each call on the UDP layer during a poll ages its rows

One lemma for each native layer function a poll or a sync reaches. No premise but the
storage laws. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "RowsInst" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem UdpRxGrown.trans {a b c : Queue U P} (first : UdpRxGrown mem a b) (second : UdpRxGrown mem b c) :
    UdpRxGrown mem a c := by
  intro es met pay view
  obtain ⟨more, met, pay, view, kept⟩ := first es met pay view
  obtain ⟨later, met, pay, view, kept'⟩ := second _ met pay view
  exact ⟨more ++ later, met, pay, by rwa [← List.append_assoc],
    fun m here => (kept' m (List.mem_append_left _ here)).trans (kept m here)⟩

/-- A datagram pushed goes behind what waits, or the queue is as it was. -/
theorem UdpRxGrown.pushed (storage : UdpStorageLaws mem) {row : Socket U P} {octets options : Slice U8}
    {between : addresses.Address × addresses.Address} {port : U16} {specific : Option addresses.Address}
    {checksum : Checksummed} {taken : Bool} {q : Queue U P}
    (push : UdpEffect.QueueArrivalPush mem row octets options between port specific checksum taken q) :
    UdpRxGrown mem row.rx q := by
  intro es met pay view
  cases push with
  | @mk payload _ _ _ push =>
    obtain ⟨b, q', out⟩ := UdpQueue.push_view _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
      (UdpLayerRfc.Lawful.of_chain storage.payload) view
      (UdpBuild.queueMeta between.2 between.1 port 0#usize 0#usize (.Datagram specific checksum (Slice.len options)))
      options payload
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans (UdpEffect.queue_push_parts_of_run push))
    cases b with
    | false =>
      obtain ⟨rfl, _⟩ := out.full rfl
      exact UdpRxGrown.refl _ es met pay view
    | true =>
      obtain ⟨_, done⟩ := out.queued rfl
      exact ⟨_, _, _, done.view, done.keeps⟩

theorem UdpRowPolled.refl (row : Socket U P) : UdpRowPolled mem row row := ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩

theorem UdpRowPolled.trans {a b c : Socket U P} (first : UdpRowPolled mem a b) (second : UdpRowPolled mem b c) :
    UdpRowPolled mem a c :=
  ⟨⟨second.port.trans first.port, second.address.trans first.address, second.remote.trans first.remote,
    first.tx.trans second.tx⟩, first.rx.trans second.rx⟩

theorem UdpRowsAged.refl (rows : Rows) : UdpRowsAged mem rows rows :=
  ⟨rfl, fun _ row h => ⟨row, h, .refl row⟩, fun _ h => h⟩

theorem UdpRowsAged.trans {a b c : Rows} (first : UdpRowsAged mem a b) (second : UdpRowsAged mem b c) :
    UdpRowsAged mem a c := by
  refine ⟨second.count.trans first.count, fun i row h => ?_, fun i h => second.none_ i (first.none_ i h)⟩
  obtain ⟨mid, read, aged⟩ := first.some_ i row h
  obtain ⟨next, read', aged'⟩ := second.some_ i mid read
  exact ⟨next, read', aged.trans aged'⟩

/-- One row written back, aged. -/
theorem UdpRowsAged.write (law : RowsLawful RowsInst) {rows : Rows} {slot : Usize} {old next : Socket U P}
    {back : Option (Socket U P) → Rows} (mutable : (RowsInst).row_mut rows slot = ok (some old, back))
    (aged : UdpRowPolled mem old next) : UdpRowsAged mem rows (back (some next)) := by
  obtain ⟨seen, _, read, mutable'⟩ := law.1 rows slot
  obtain rfl := (Library.ok_pair_inj (mutable'.symm.trans mutable)).1
  obtain ⟨count, each⟩ := law.2.1 _ _ _ _ mutable next
  refine ⟨count, fun i row h => ?_, fun i h => ?_⟩
  · by_cases same_ : i = slot
    · subst same_
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
      exact ⟨next, (each i).trans (ite_eq_left rfl), aged⟩
    · exact ⟨row, (each i).trans ((ite_eq_right same_).trans h), .refl row⟩
  · have other : i ≠ slot := by
      rintro rfl
      cases Library.ok_inj (read.symm.trans h)
    exact (each i).trans ((ite_eq_right other).trans h)

/-- Nothing written back where there was nothing. -/
theorem UdpRowsAged.missing (law : RowsLawful RowsInst) {rows : Rows} {slot : Usize}
    {back : Option (Socket U P) → Rows} (mutable : (RowsInst).row_mut rows slot = ok (none, back)) :
    UdpRowsAged mem rows (back none) := by
  rw [law.2.2.2 _ _ _ mutable]; exact .refl rows

theorem udpTake_aged (storage : UdpStorageLaws mem) {u next : Udp} {d answer}
    (run : UdpEffect.TakeRun mem u d (answer, next)) : UdpRowsAged mem u.rows next.rows := by
  have arrival : ∀ {slot d s p port sp} {next : Udp}, UdpEffect.QueueArrivalRun mem u slot d s p port sp next →
      UdpRowsAged mem u.rows next.rows := by
    intro slot d s p port sp next run
    cases run with
    | empty _ row => exact .missing storage.rows row
    | queued _ row push => exact .write storage.rows row ⟨⟨rfl, rfl, rfl, .refl _⟩, .pushed storage push⟩
  cases run with
  | acquiring_branch _ acq =>
    cases acq with
    | matched _ _ _ q =>
      cases q with
      | mk _ w => exact arrival w
    | _ => exact .refl _
  | matched _ _ _ w => exact arrival w
  | _ => exact .refl _

theorem udpArrive_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick record answer}
    (run : (udpLayerTakes mem).arrive u tick record = ok (answer, next)) : UdpRowsAged mem u.rows next.rows := by
  cases UdpEffect.arrive_to_run (now := tick) run with
  | transport rec => exact udpTake_aged storage rec
  | error _ _ => exact .refl _
  | probe_due => exact .refl _

theorem udpClearDeferred_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.clear_deferred mem u = ok next) : UdpRowsAged mem u.rows next.rows := by
  have loop : ∀ (t : Rows) (count i : Usize) (out : Rows),
      fictionet_layer_udp.Udp.clear_deferred_loop mem t count i = ok out → UdpRowsAged mem t out := by
    intro t count i out
    revert t i out
    apply fictionet_layer_udp.Udp.clear_deferred_loop.fixpoint_induct mem count
      (motive := fun loop => ∀ t i out, loop t i = ok out → UdpRowsAged mem t out)
    · exact Loop.answers_admissible2 _
    · intro loop ih t i out run
      dsimp only at run
      split at run
      · obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
        obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
        pop run
        refine UdpRowsAged.trans ?_ (ih _ _ _ run)
        cases o with
        | none => cases Library.ok_inj wrote; exact .missing storage.rows row
        | some old => cases Library.ok_inj wrote; exact .write storage.rows row ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩
      · cases Library.ok_inj run; exact .refl _
  unfold fictionet_layer_udp.Udp.clear_deferred at run
  pop run
  obtain ⟨out, cleared, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact loop _ _ _ _ cleared

theorem udpUnblocked_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : (udpLayerTakes mem).LayerInst.unblocked u = ok next) : UdpRowsAged mem u.rows next.rows := by
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok next at run
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · exact udpClearDeferred_aged storage run
  · cases Library.ok_inj run; exact .refl _

theorem udpRefuse_aged (storage : UdpStorageLaws mem) {u next : Udp} {slot : Usize}
    (run : fictionet_layer_udp.Udp.refuse mem u slot = ok next) : UdpRowsAged mem u.rows next.rows := by
  unfold fictionet_layer_udp.Udp.refuse at run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => cases Library.ok_inj run; exact .missing storage.rows row
  | some old =>
    obtain ⟨q, popped, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .write storage.rows row ⟨⟨rfl, rfl, rfl, .popped (.refl _) popped⟩, .refl _⟩

theorem udpQueueFailed_aged (storage : UdpStorageLaws mem) {u next : Udp} {n : Usize}
    (count : (RowsInst).count u.rows = ok n) (run : fictionet_layer_udp.Udp.queue_failed_v6 mem u = ok next) :
    UdpRowsAged mem u.rows next.rows := by
  cases UdpLayerSim.queue_failed_resolution_effect mem u next n count run with
  | unchanged => exact .refl _
  | queued _ _ _ _ drop => have step := udpRefuse_aged storage drop; exact step

/-- The row count reads on every table a run of the layer starts from. -/
theorem udpQueueFailed_aged' (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.queue_failed_v6 mem u = ok next) : UdpRowsAged mem u.rows next.rows := by
  by_cases idle : u.send_error = none
  · have native := run
    unfold fictionet_layer_udp.Udp.queue_failed_v6 at native
    simp only [idle, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at native
    obtain ⟨n, count, _⟩ := Library.bind_ok_inv native
    exact udpQueueFailed_aged storage count run
  · unfold fictionet_layer_udp.Udp.queue_failed_v6 at run
    obtain ⟨why, owed⟩ := Option.ne_none_iff_exists'.1 idle
    simp only [owed, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
    cases Library.ok_inj run
    exact .refl _

theorem udpFailedV6_aged (storage : UdpStorageLaws mem) {u next : Udp} {now hop : U64}
    (run : (udpLayerTakes mem).LayerInst.failed_v6 u now hop = ok next) : UdpRowsAged mem u.rows next.rows := by
  have law := storage.rows
  have rows : UdpLayerSim.RowsOk RowsInst := by
    obtain ⟨r, w, p, nb⟩ := law
    exact ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨r, w⟩, p, nb⟩
  obtain ⟨n, hn⟩ : ∃ n, (RowsInst).count u.rows = ok n := by
    change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now hop = ok next at run
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at run
    obtain ⟨n, count, _⟩ := Library.bind_ok_inv run
    exact ⟨n, count⟩
  obtain ⟨newRows, marked, count, effect⟩ := UdpLayerSim.failed_resolution_effect mem rows u now hop n hn
  have step : UdpRowsAged mem u.rows newRows := by
    refine ⟨count.trans hn.symm, fun i row h => ?_, fun i h => ?_⟩
    · by_cases inside : i.val < n.val
      · refine ⟨markResolutionFailed hop row, ?_, ?_⟩
        · rw [marked i inside, h, Std.bind_ok]; rfl
        · unfold markResolutionFailed
          split <;> (try split) <;> exact ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩
      · have := law.2.2.1 u.rows n i hn (by omega)
        rw [h] at this; cases Library.ok_inj this
    · by_cases inside : i.val < n.val
      · rw [marked i inside, h, Std.bind_ok]; rfl
      · exact law.2.2.1 newRows n i count (by omega)
  exact step.trans (udpQueueFailed_aged storage (u := { u with rows := newRows }) count (effect.symm.trans run))

theorem udpDropUnfit_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.drop_unfit mem u = ok next) : UdpRowsAged mem u.rows next.rows := by
  rcases udp_drop_unfit_case mem run with rfl | ⟨_, _, _, refused, rfl⟩
  · exact .refl _
  · have step := udpRefuse_aged storage refused
    exact step

theorem udpCheckSources_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.check_sources mem u = ok next) : UdpRowsAged mem u.rows next.rows := by
  unfold fictionet_layer_udp.Udp.check_sources at run
  obtain ⟨s4, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have walk : ∀ (t : Rows) (i : Usize) (out : Rows),
      fictionet_layer_udp.Udp.check_sources_loop mem t s4 u.source6 u.addresses n i = ok out →
      UdpRowsAged mem t out := by
    apply fictionet_layer_udp.Udp.check_sources_loop.fixpoint_induct mem s4 u.source6 u.addresses n
      (motive := fun loop => ∀ t i out, loop t i = ok out → UdpRowsAged mem t out)
    · exact Loop.answers_admissible2 _
    · intro loop ih t i out run
      dsimp only at run
      split at run
      · obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
        obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
        pop run
        refine UdpRowsAged.trans ?_ (ih _ _ _ run)
        cases o with
        | none => cases Library.ok_inj wrote; exact .missing storage.rows row
        | some old =>
          obtain ⟨_, checked, wrote⟩ := Library.bind_ok_inv wrote
          cases Library.ok_inj wrote
          exact .write storage.rows row (udpCheckSource_aged storage checked)
      · cases Library.ok_inj run; exact .refl _
  exact walk _ _ _ loop

theorem udpSetSizes_aged (storage : UdpStorageLaws mem) {u next : Udp} {max4 max6 : Usize}
    (run : fictionet_layer_udp.Udp.set_sizes mem u max4 max6 = ok next) : UdpRowsAged mem u.rows next.rows := by
  unfold fictionet_layer_udp.Udp.set_sizes at run
  dsimp only at run
  split at run
  · exact udpDropUnfit_aged storage (u := { u with size4_max := max4, size6_max := max6 }) run
  · cases Library.ok_inj run; exact .refl _

theorem udpDeferredChosen_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick : U64}
    (run : fictionet_layer_udp.Udp.deferred_chosen mem u tick = ok next) : UdpRowsAged mem u.rows next.rows := by
  unfold fictionet_layer_udp.Udp.deferred_chosen at run
  pop run
  split at run
  · obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
    pop run
    have step : UdpRowsAged mem u.rows mid := by
      cases o with
      | none => cases Library.ok_inj wrote; exact .missing storage.rows row
      | some old => cases Library.ok_inj wrote; exact .write storage.rows row ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩
    split at run <;> (cases Library.ok_inj run; exact step)
  · cases Library.ok_inj run; exact .refl _

theorem udpNextSenderMaybeDeferred_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    {slot : Option Usize} (run : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (slot, next)) :
    UdpRowsAged mem u.rows next.rows := by
  unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at run
  split at run
  · obtain ⟨cleared, clear, run⟩ := Library.bind_ok_inv run
    pop run
    cases (Library.ok_pair_inj run).2
    exact udpClearDeferred_aged storage clear
  · pop run
    cases (Library.ok_pair_inj run).2
    exact .refl _

theorem udpPull_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick : U64}
    {report : layer.Pulled UdpLayerSim.Ab} (run : (udpLayerTakes mem).pull u tick = ok (report, next)) :
    UdpRowsAged mem u.rows next.rows := by
  change Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    mem u tick = ok (report, next) at run
  unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  cases owed : u.send_error with
  | some why =>
    rw [owed] at run
    dsimp only at run
    split at run
    · obtain ⟨u1, drop, run⟩ := Library.bind_ok_inv run
      obtain ⟨u2, failed, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact (udpDropUnfit_aged storage (u := { u with send_error := none }) drop).trans
        (udpQueueFailed_aged' storage failed)
    · obtain ⟨u1, failed, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact udpQueueFailed_aged' storage (u := { u with send_error := none }) failed
  | none =>
    rw [owed] at run
    obtain ⟨⟨sel, idx⟩, select, run⟩ := Library.bind_ok_inv run
    have first : UdpRowsAged mem u.rows sel.rows := by
      split at select
      · pop select; cases (Library.ok_pair_inj select).1; exact .refl _
      · obtain ⟨⟨_, mid⟩, found, select⟩ := Library.bind_ok_inv select
        cases (Library.ok_pair_inj select).1
        exact udpNextSenderMaybeDeferred_aged storage found
    cases idx with
    | none => cases (Library.ok_pair_inj run).2; exact first
    | some slot =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact first
      | some _ =>
        pop run; pop run; split at run
        · cases (Library.ok_pair_inj run).2; exact first
        · refine first.trans ?_
          cases UdpLayerSim.unsendable_to_run mem run with
          | deferred _ deferred => exact udpDeferredChosen_aged storage (u := { sel with chosen := slot }) deferred
          | checked _ drop checked =>
            have check : ∀ {u0 : Udp} {r0 : Rows}, UdpLayerSim.Rechecked mem u0 slot r0 →
                UdpRowsAged mem u0.rows r0 := by
              intro u0 r0 hr
              cases hr with
              | none row => exact .missing storage.rows row
              | some row ran => exact .write storage.rows row (udpCheckSource_aged storage ran)
            cases drop with
            | kept => exact check checked
            | dropped refused => exact (udpRefuse_aged storage refused).trans (check checked)

theorem udpPullRun_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick : U64}
    (steps : UdpPullRun mem tick u next) : UdpRowsAged mem u.rows next.rows := by
  induction steps with
  | nil _ => exact .refl _
  | single step => exact udpPull_aged storage step
  | cons step _ ih => exact (udpPull_aged storage step).trans ih

theorem udpErrorDrain_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    (steps : UdpSendErrorDrain mem now u next) : UdpRowsAged mem u.rows next.rows := by
  induction steps with
  | done => exact .refl _
  | step _ once _ ih =>
    obtain ⟨_, pull⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, once⟩
    exact (udpPull_aged storage pull).trans ih

theorem udpPrepare_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (o, next)) :
    UdpRowsAged mem u.rows next.rows := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  cases owed : u.send_error with
  | some _ => simp only [owed] at run; cases (Library.ok_pair_inj run).2; exact .refl _
  | none =>
    simp only [owed] at run
    obtain ⟨⟨u1, slot⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have first : UdpRowsAged mem u.rows u1.rows := by
      split at select
      · pop select; cases (Library.ok_pair_inj select).1; exact .refl _
      · obtain ⟨⟨_, u2⟩, found, select⟩ := Library.bind_ok_inv select
        simp only [Std.uncurry_apply_pair] at select
        cases (Library.ok_pair_inj select).1
        exact udpNextSenderMaybeDeferred_aged storage found
    cases slot with
    | none => cases (Library.ok_pair_inj run).2; exact first
    | some _ =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact first
      | some _ =>
        pop run; split at run
        · unfold fictionet_layer_udp.Udp.prepare_unspecified at run
          pop run; split at run
          · pop run; pop run; cases (Library.ok_pair_inj run).2; exact first
          · cases (Library.ok_pair_inj run).2; exact first
        · pop run; split at run
          · pop run; pop run; pop run; cases (Library.ok_pair_inj run).2; exact first
          · cases (Library.ok_pair_inj run).2; exact first

theorem udpEmit_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64} {buf out : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now buf = ok (next, out)) :
    UdpRowsAged mem u.rows next.rows := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run
  pop run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none => cases (Library.ok_pair_inj run).1; exact .missing storage.rows row
  | some old =>
    obtain ⟨head, front, run⟩ := Library.bind_ok_inv run
    cases head with
    | none => cases (Library.ok_pair_inj run).1; exact .write storage.rows row (.refl _)
    | some _ =>
      pop run; split at run
      · cases (Library.ok_pair_inj run).1; exact .write storage.rows row (.refl _)
      · pop run; pop run; pop run; pop2 run; pop run
        obtain ⟨q, popped, run⟩ := Library.bind_ok_inv run
        pop run
        cases (Library.ok_pair_inj run).1
        have some_ : old.tx.len ≠ 0#usize := fun empty => by simp [Queue.front, empty] at front
        rw [UdpQueue.pop_front_eq_pop _ _ _ _ _ some_] at popped
        exact .write storage.rows row ⟨⟨rfl, rfl, rfl, .popped (.refl _) popped⟩, .refl _⟩

theorem udpDeferred_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem u now = ok next) :
    UdpRowsAged mem u.rows next.rows := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred at run
  exact udpDeferredChosen_aged storage run

theorem udpWaitingForV6_aged (storage : UdpStorageLaws mem) {u next : Udp} {hop : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem u hop = ok next) :
    UdpRowsAged mem u.rows next.rows := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none => cases Library.ok_inj run; exact .missing storage.rows row
  | some old =>
    dsimp only at run
    split at run <;> (cases Library.ok_inj run; exact .write storage.rows row ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩)

theorem udpUnsent_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem u now why = ok next) :
    UdpRowsAged mem u.rows next.rows := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  obtain ⟨u1, refused, run⟩ := Library.bind_ok_inv run
  pop run
  cases Library.ok_inj run
  have step := udpRefuse_aged storage refused
  exact step

end StackGlue.Poll
