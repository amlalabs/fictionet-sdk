import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeQueue
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReread
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.SocketUdpDrains
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.Takes
import UdpLayer.Effect.Arrive
import UdpLayer.Top.PullIdle
import UdpLayer.Top.UnsendableDropped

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
  obtain ⟨old₁, more, met₁, pay₁, view₁, kept₁⟩ := first es met pay view
  obtain ⟨old₂, later, met₂, pay₂, view₂, kept₂⟩ := second _ met₁ pay₁ view₁
  refine ⟨old₂.take old₁.length, old₂.drop old₁.length ++ later, met₂, pay₂, ?_, ?_⟩
  · rwa [← List.append_assoc, List.take_append_drop]
  · rw [List.map_take, kept₂, List.map_append, List.take_left' (by simp)]
    exact kept₁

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
      refine ⟨_, _, _, _, done.view, ?_⟩
      rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      show UdpLayerTop.Waiting.mk _ _ _ _ _ _ = UdpLayerTop.Waiting.mk _ _ _ _ _ _
      rw [done.keeps e he]
      rfl

theorem UdpRowPolled.refl (row : Socket U P) : UdpRowPolled mem row row := ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩

theorem UdpRowPolled.trans {a b c : Socket U P} (first : UdpRowPolled mem a b) (second : UdpRowPolled mem b c) :
    UdpRowPolled mem a c :=
  ⟨⟨second.port.trans first.port, second.address.trans first.address, second.remote.trans first.remote,
    first.tx.trans second.tx⟩, first.rx.trans second.rx⟩

theorem UdpRowsAged.refl (rows : Rows) : UdpRowsAged mem rows rows :=
  ⟨rfl, fun _ row h => ⟨row, h, .refl row⟩, fun _ h => h, fun _ row h held => ⟨row, h, held⟩⟩

theorem UdpRowsAged.trans {a b c : Rows} (first : UdpRowsAged mem a b) (second : UdpRowsAged mem b c) :
    UdpRowsAged mem a c := by
  refine ⟨second.count.trans first.count, fun i row h => ?_, fun i h => second.none_ i (first.none_ i h),
    fun i row h held => let ⟨mid, h', held'⟩ := first.permit i row h held; second.permit i mid h' held'⟩
  obtain ⟨mid, read, aged⟩ := first.some_ i row h
  obtain ⟨next, read', aged'⟩ := second.some_ i mid read
  exact ⟨next, read', aged.trans aged'⟩

/-- An empty send queue stays empty. -/
theorem UdpTxAged.empty {mem : memory.Memory UM U P Rows Addr} {q q' : Queue U P} (aged : UdpTxAged mem q q')
    (empty : q.len = 0#usize) : q'.len = 0#usize := by
  induction aged with
  | refl => exact empty
  | @popped mid next _ ran ih =>
    have : udpTxPop mem mid = ok mid := by simp [udpTxPop, Queue.pop, ih]
    obtain rfl := Library.ok_inj (this.symm.trans ran)
    exact ih
  | reread _ read ih => rw [read.queue]; exact ih

variable (mem) in
/-- A datagram waits to be sent on the row at `i`. -/
def UdpRowWaits (u : Udp) (i : Usize) : Prop :=
  ∃ row, (RowsInst).row u.rows i = ok (some row) ∧ row.tx.len ≠ 0#usize

theorem UdpRowWaits.not_idle {u : Udp} {i : Usize} (waits : UdpRowWaits mem u i) : ¬ UdpRowIdle mem u i := by
  rintro ⟨⟨_, read, quiet⟩, _⟩
  obtain ⟨row, read', waits⟩ := waits
  obtain rfl := Library.ok_inj (read.symm.trans read')
  exact waits (quiet row rfl).2

theorem udpFirst_waits {u : Udp} {i : Usize} {m : Meta}
    (first : fictionet_layer_udp.Udp.first mem u i = ok (some m)) : UdpRowWaits mem u i := by
  unfold fictionet_layer_udp.Udp.first at first
  obtain ⟨row, read, first⟩ := Library.bind_ok_inv first
  cases row with
  | none => cases Library.ok_inj first
  | some row => exact ⟨row, read, fun empty => by simp [Queue.front, empty] at first⟩

/-- What a poll does to UDP: its rows age, and an idle one stays idle. -/
structure UdpAged (mem : memory.Memory UM U P Rows Addr) (before after : Udp) : Prop where
  rows : UdpRowsAged mem before.rows after.rows
  idle : ∀ i, UdpRowIdle mem before i → UdpRowIdle mem after i

theorem UdpAged.of_unowed {u next : Udp} (aged : UdpRowsAged mem u.rows next.rows)
    (unowed : ∀ i, UdpRowIdle mem u i → next.send_error.isSome → next.send_error_at ≠ i) : UdpAged mem u next where
  rows := aged
  idle i was :=
    ⟨match was.read with
      | ⟨none, read, _⟩ => ⟨none, aged.none_ i read, nofun⟩
      | ⟨some row, read, quiet⟩ =>
        let ⟨next, read, polled⟩ := aged.some_ i row read
        let ⟨port, empty⟩ := quiet row rfl
        ⟨some next, read, fun _ here => Option.some.inj here ▸ ⟨polled.port.trans port, polled.tx.empty empty⟩⟩,
      unowed i was⟩

/-- A step that leaves the refusal UDP holds. -/
theorem UdpAged.of_rows {u next : Udp} (aged : UdpRowsAged mem u.rows next.rows)
    (error : next.send_error = u.send_error := by rfl) (at_ : next.send_error_at = u.send_error_at := by rfl) :
    UdpAged mem u next :=
  .of_unowed aged fun _ was => by rw [error, at_]; exact was.unowed

theorem UdpAged.refl (u : Udp) : UdpAged mem u u := .of_rows (.refl u.rows)

theorem UdpAged.trans {a b c : Udp} (first : UdpAged mem a b) (second : UdpAged mem b c) : UdpAged mem a c :=
  ⟨first.rows.trans second.rows, fun i was => second.idle i (first.idle i was)⟩

/-- One row written back, aged and with its permission. -/
theorem UdpRowsAged.write (law : RowsLawful RowsInst) {rows : Rows} {slot : Usize} {old next : Socket U P}
    {back : Option (Socket U P) → Rows} (mutable : (RowsInst).row_mut rows slot = ok (some old, back))
    (aged : UdpRowPolled mem old next)
    (permit : old.bootstrap = .Acquiring → next.bootstrap = .Acquiring := by exact id) :
    UdpRowsAged mem rows (back (some next)) := by
  obtain ⟨seen, _, read, mutable'⟩ := law.1 rows slot
  obtain rfl := (Library.ok_pair_inj (mutable'.symm.trans mutable)).1
  obtain ⟨count, each⟩ := law.2.1 _ _ _ _ mutable next
  refine ⟨count, fun i row h => ?_, fun i h => ?_, fun i row h held => ?_⟩
  · by_cases same_ : i = slot
    · subst same_
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
      exact ⟨next, (each i).trans (ite_eq_left rfl), aged⟩
    · exact ⟨row, (each i).trans ((ite_eq_right same_).trans h), .refl row⟩
  rotate_left
  · by_cases same_ : i = slot
    · subst same_
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
      exact ⟨next, (each i).trans (ite_eq_left rfl), permit held⟩
    · exact ⟨row, (each i).trans ((ite_eq_right same_).trans h), held⟩
  · have other : i ≠ slot := by
      rintro rfl
      cases Library.ok_inj (read.symm.trans h)
    exact (each i).trans ((ite_eq_right other).trans h)

/-- Nothing written back where there was nothing. -/
theorem UdpRowsAged.missing (law : RowsLawful RowsInst) {rows : Rows} {slot : Usize}
    {back : Option (Socket U P) → Rows} (mutable : (RowsInst).row_mut rows slot = ok (none, back)) :
    UdpRowsAged mem rows (back none) := by
  rw [law.2.2.2 _ _ _ mutable]; exact .refl rows

theorem udpRowsOk (storage : UdpStorageLaws mem) : UdpLayerSim.RowsOk RowsInst :=
  let ⟨reads, writes, past, nothing⟩ := storage.rows
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨reads, writes⟩, past, nothing⟩

theorem udpTake_aged (storage : UdpStorageLaws mem) {u next : Udp} {d answer}
    (run : UdpEffect.TakeRun mem u d (answer, next)) : UdpAged mem u next := by
  have arrival : ∀ {slot d s p port sp} {next : Udp}, UdpEffect.QueueArrivalRun mem u slot d s p port sp next →
      UdpAged mem u next := by
    intro slot d s p port sp next run
    cases run with
    | empty _ row => exact .of_rows (.missing storage.rows row)
    | queued _ row push => exact .of_rows (.write storage.rows row ⟨⟨rfl, rfl, rfl, .refl _⟩, .pushed storage push⟩)
  cases run with
  | acquiring_branch _ acq =>
    cases acq with
    | matched _ _ _ q =>
      cases q with
      | mk _ w => exact arrival w
    | _ => exact .of_rows (.refl _)
  | matched _ _ _ w => exact arrival w
  | _ => exact .of_rows (.refl _)

theorem udpArrive_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick record answer}
    (run : (udpLayerTakes mem).arrive u tick record = ok (answer, next)) : UdpAged mem u next := by
  cases UdpEffect.arrive_to_run (now := tick) run with
  | transport rec => exact udpTake_aged storage rec
  | error _ _ | probe_due => exact .of_rows (.refl _)

theorem udpClearDeferred_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.clear_deferred mem u = ok next) : UdpAged mem u next := by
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
  exact .of_rows (loop _ _ _ _ cleared)

theorem udpUnblocked_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : (udpLayerTakes mem).LayerInst.unblocked u = ok next) : UdpAged mem u next := by
  change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok next at run
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · exact udpClearDeferred_aged storage run
  · cases Library.ok_inj run; exact .refl _

theorem udpRefuse_aged (storage : UdpStorageLaws mem) {u next : Udp} {slot : Usize}
    (run : fictionet_layer_udp.Udp.refuse mem u slot = ok next) : UdpAged mem u next := by
  unfold fictionet_layer_udp.Udp.refuse at run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => cases Library.ok_inj run; exact .of_rows (.missing storage.rows row)
  | some old =>
    obtain ⟨q, popped, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .of_rows (.write storage.rows row ⟨⟨rfl, rfl, rfl, .popped (.refl _) popped⟩, .refl _⟩)

/-- UDP may come to hold a refusal for a row a datagram waited on. -/
theorem UdpAged.owes {u mid next : Udp} (aged : UdpAged mem u mid) (rows : next.rows = mid.rows)
    (waits : UdpRowWaits mem u next.send_error_at) : UdpAged mem u next :=
  .of_unowed (rows ▸ aged.rows) fun _ was _ here => waits.not_idle (here ▸ was)

theorem udpQueueFailed_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.queue_failed_v6 mem u = ok next) : UdpAged mem u next := by
  obtain ⟨_, effect⟩ := UdpLayerSim.queue_failed_v6_run mem run
  cases effect with
  | unchanged => exact .refl _
  | queued _ read _ waits drop => exact (udpRefuse_aged storage drop).owes rfl ⟨_, read, waits⟩

theorem udpFailedV6_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64} {hop : U128}
    (run : (udpLayerTakes mem).LayerInst.failed_v6 u now hop = ok next) : UdpAged mem u next := by
  have law := storage.rows
  have rows := udpRowsOk storage
  obtain ⟨n, hn⟩ : ∃ n, (RowsInst).count u.rows = ok n := by
    change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now hop = ok next at run
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 at run
    obtain ⟨n, count, _⟩ := Library.bind_ok_inv run
    exact ⟨n, count⟩
  obtain ⟨newRows, marked, count, effect⟩ := UdpLayerSim.failed_resolution_effect mem rows u now hop n hn
  have step : UdpRowsAged mem u.rows newRows := by
    have mark : ∀ i row, (RowsInst).row u.rows i = ok (some row) →
        (RowsInst).row newRows i = ok (some (markResolutionFailed hop row)) := by
      intro i row h
      by_cases inside : i.val < n.val
      · rw [marked i inside, h, Std.bind_ok]; rfl
      · have := law.2.2.1 u.rows n i hn (by omega)
        rw [h] at this; cases Library.ok_inj this
    refine ⟨count.trans hn.symm, fun i row h => ⟨_, mark i row h, ?_⟩, fun i h => ?_,
      fun i row h held => ⟨_, mark i row h, ?_⟩⟩
    · unfold markResolutionFailed
      split <;> (try split) <;> exact ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩
    · by_cases inside : i.val < n.val
      · rw [marked i inside, h, Std.bind_ok]; rfl
      · exact law.2.2.1 newRows n i count (by omega)
    · unfold markResolutionFailed
      split <;> (try split) <;> exact held
  exact (UdpAged.of_rows (next := { u with rows := newRows }) step).trans (udpQueueFailed_aged storage (effect.symm.trans run))

theorem udpCheckSources_aged (storage : UdpStorageLaws mem) {u next : Udp}
    (run : fictionet_layer_udp.Udp.check_sources mem u = ok next) : UdpAged mem u next := by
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
          exact .write storage.rows row (udpCheckSource_aged storage checked).1
            (udpCheckSource_aged storage checked).2.trans
      · cases Library.ok_inj run; exact .refl _
  exact .of_rows (walk _ _ _ loop)

theorem udpDeferredChosen_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick : U64}
    (run : fictionet_layer_udp.Udp.deferred_chosen mem u tick = ok next) : UdpAged mem u next := by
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
    split at run <;> (cases Library.ok_inj run; exact .of_rows step)
  · cases Library.ok_inj run; exact .of_rows (.refl _)

theorem udpNextSenderMaybeDeferred_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    {slot : Option Usize} (run : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (slot, next)) :
    UdpAged mem u next := by
  unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at run
  split at run
  · obtain ⟨cleared, clear, run⟩ := Library.bind_ok_inv run
    pop run
    cases (Library.ok_pair_inj run).2
    exact udpClearDeferred_aged storage clear
  · pop run
    cases (Library.ok_pair_inj run).2
    exact .refl _

/-- A pull ages UDP, and an idle row is in no report of it. -/
theorem udpPull_aged (storage : UdpStorageLaws mem) {u next : Udp} {tick : U64}
    {report : layer.Pulled UdpLayerSim.Ab} (run : (udpLayerTakes mem).pull u tick = ok (report, next)) :
    UdpAged mem u next ∧ ∀ i, UdpRowIdle mem u i → ∀ sizes, ∀ note ∈ udpReportNotes sizes (pulledReports report),
      note.1 ≠ i := by
  cases owed : u.send_error with
  | some why =>
    obtain ⟨_, refill, run⟩ := Library.bind_ok_inv ((UdpLayerSim.pull_ip_refusal_effect mem u tick owed).symm.trans run)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    have told : UdpAged mem u { u with send_error := none } := .of_unowed (.refl _) fun _ _ held => nomatch held
    refine ⟨told.trans (udpQueueFailed_aged storage refill), fun i was sizes note here => ?_⟩
    obtain rfl := List.mem_singleton.mp here
    exact was.unowed (by rw [owed]; rfl)
  | none =>
    obtain ⟨sel, turn, chose, left⟩ := UdpLayerTop.udpPull_idle_cases (mem := mem) owed run
    have picked : UdpAged mem u sel := by
      unfold UdpLayerTop.udpSelectSender at chose
      split at chose
      · obtain ⟨_, _, chose⟩ := Library.bind_ok_inv chose
        cases (Library.ok_pair_inj chose).1
        exact .refl _
      · obtain ⟨⟨_, _⟩, found, chose⟩ := Library.bind_ok_inv chose
        cases (Library.ok_pair_inj chose).1
        exact udpNextSenderMaybeDeferred_aged storage found
    obtain ⟨rfl, rfl, _⟩ | ⟨slot, m, _, first, _, verdict⟩ := left
    · exact ⟨picked, fun _ _ _ _ here => nomatch here⟩
    obtain ⟨held, _, mid, rows, rfl, _, drop, again, rfl⟩ :=
      UdpLayerTop.udp_unsendable_head ((UdpLayerSim.first_copy_ok mem _ _ _).mpr first) verdict
    have check : UdpAged mem mid { mid with rows } := .of_rows <| by
      cases again with
      | none row => exact .missing storage.rows row
      | some row ran =>
        obtain ⟨aged, permit⟩ := udpCheckSource_aged storage ran
        exact .write storage.rows row aged permit.trans
    have dropped : UdpAged mem sel mid := by
      cases drop with
      | kept => exact .refl _
      | dropped refused => exact udpRefuse_aged storage refused
    refine ⟨picked.trans (dropped.trans check), fun i was sizes note here => ?_⟩
    cases held with
    | true => cases here
    | false =>
      obtain rfl := List.mem_singleton.mp here
      rintro rfl
      exact (udpFirst_waits first).not_idle (picked.idle _ was)

/-- So does a run of pulls. -/
theorem udpPulls_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64} {reports : List UdpLayerSim.Ab}
    (pulls : UdpPulls mem now u reports next) :
    UdpAged mem u next ∧ ∀ i, UdpRowIdle mem u i → ∀ sizes, ∀ note ∈ udpReportNotes sizes reports, note.1 ≠ i := by
  induction pulls with
  | nil _ => exact ⟨.refl _, fun _ _ _ _ here => nomatch here⟩
  | cons pull _ ih =>
    obtain ⟨first, silent⟩ := udpPull_aged storage pull
    refine ⟨first.trans ih.1, fun i was sizes note here => ?_⟩
    rw [udpReportNotes_append] at here
    exact (List.mem_append.mp here).elim (silent i was sizes note) (ih.2 i (first.idle i was) sizes note)

/-- `prepare` ages UDP, and what it offers waits on the row it chose. -/
theorem udpPrepare_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (o, next)) :
    UdpAged mem u next ∧ (o.isSome → UdpRowWaits mem next next.chosen) := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  cases owed : u.send_error with
  | some _ => simp only [owed] at run; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨.of_rows (.refl _) owed.symm, nofun⟩
  | none =>
    simp only [owed] at run
    obtain ⟨⟨u1, slot⟩, select, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have first : UdpAged mem u u1 := by
      split at select
      · pop select; cases (Library.ok_pair_inj select).1; exact .refl _
      · obtain ⟨⟨_, u2⟩, found, select⟩ := Library.bind_ok_inv select
        simp only [Std.uncurry_apply_pair] at select
        cases (Library.ok_pair_inj select).1
        exact udpNextSenderMaybeDeferred_aged storage found
    cases slot with
    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨first.trans (.of_rows (.refl _)), nofun⟩
    | some _ =>
      obtain ⟨head, front, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨first.trans (.of_rows (.refl _)), nofun⟩
      | some _ =>
        have waits := udpFirst_waits front
        pop run; split at run
        · unfold fictionet_layer_udp.Udp.prepare_unspecified at run
          pop run; split at run
          · pop run; pop run; cases (Library.ok_pair_inj run).2; exact ⟨first.trans (.of_rows (.refl _)), fun _ => waits⟩
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨first.trans (.of_rows (.refl _)), nofun⟩
        · pop run; split at run
          · pop run; pop run; pop run; cases (Library.ok_pair_inj run).2; exact ⟨first.trans (.of_rows (.refl _)), fun _ => waits⟩
          · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨first.trans (.of_rows (.refl _)), nofun⟩

theorem udpEmit_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64} {buf out : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem u now buf = ok (next, out)) :
    UdpAged mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at run
  pop run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none => cases (Library.ok_pair_inj run).1; exact .of_rows (.missing storage.rows row)
  | some old =>
    obtain ⟨head, front, run⟩ := Library.bind_ok_inv run
    cases head with
    | none => cases (Library.ok_pair_inj run).1; exact .of_rows (.write storage.rows row (.refl _))
    | some _ =>
      pop run; split at run
      · cases (Library.ok_pair_inj run).1; exact .of_rows (.write storage.rows row (.refl _))
      · pop run; pop run; pop run; pop2 run; pop run
        obtain ⟨q, popped, run⟩ := Library.bind_ok_inv run
        pop run
        cases (Library.ok_pair_inj run).1
        have some_ : old.tx.len ≠ 0#usize := fun empty => by simp [Queue.front, empty] at front
        rw [UdpQueue.pop_front_eq_pop _ _ _ _ _ some_] at popped
        exact .of_rows (.write storage.rows row ⟨⟨rfl, rfl, rfl, .popped (.refl _) popped⟩, .refl _⟩)

theorem udpDeferred_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem u now = ok next) :
    UdpAged mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred at run
  exact udpDeferredChosen_aged storage run

theorem udpWaitingForV6_aged (storage : UdpStorageLaws mem) {u next : Udp} {hop : U128}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem u hop = ok next) :
    UdpAged mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at run
  obtain ⟨⟨o, back⟩, row, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases o with
  | none => cases Library.ok_inj run; exact .of_rows (.missing storage.rows row)
  | some old =>
    dsimp only at run
    split at run <;> (cases Library.ok_inj run; exact .of_rows (.write storage.rows row ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩))

theorem udpUnsent_aged (storage : UdpStorageLaws mem) {u next : Udp} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (waits : UdpRowWaits mem u u.chosen)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem u now why = ok next) :
    UdpAged mem u next := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  obtain ⟨u1, refused, run⟩ := Library.bind_ok_inv run
  pop run
  cases Library.ok_inj run
  have chosen : UdpAged mem u { u with chosen := core.num.Usize.MAX } := .of_rows (.refl _)
  exact (chosen.trans (udpRefuse_aged storage refused)).owes rfl waits

end StackGlue.Poll
