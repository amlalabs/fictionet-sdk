import StackProofs.Top.Glue.PollPublicUdpPullsAged
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeState
import StackProofs.Top.Glue.PollUdpConfiguredSizeStep
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollEgressUdpLive
import StackProofs.Top.Glue.PollPublicUdpSplitSendStorage
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.SliceEntryWritten
import UdpLayer.Top.ArriveAnswer

/-! # The socket set's own calls during a poll keep every UDP reservation

Arrivals, reports, failed lookups, the pull and the sync, each `UdpTableAged`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpEntryAged.trans {a b c : sockets.UdpEntry} (first : UdpEntryAged a b) (second : UdpEntryAged b c) :
    UdpEntryAged a c := by
  rcases first with rfl | ⟨named, i, rfl⟩
  · exact second
  · rcases second with rfl | ⟨_, j, rfl⟩
    · exact .inr ⟨named, i, rfl⟩
    · exact .inr ⟨named, j, rfl⟩

/-- The same entries, count and set, and rows that aged. -/
theorem UdpTableMoved.of_rows {before after : UdpSocks} (set : after.set = before.set) (count : after.count = before.count)
    (entries : after.entries = before.entries) (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows)
    (sizes : UdpSizesKept before after := by exact ⟨rfl, rfl⟩) :
    UdpTableMoved udp before after :=
  ⟨set, count, sizes, fun old read => ⟨old, by rw [entries]; exact read, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩, rows⟩

theorem UdpTableMoved.trans {a b c : UdpSocks} (first : UdpTableMoved udp a b) (second : UdpTableMoved udp b c) :
    UdpTableMoved udp a c := by
  refine ⟨second.set.trans first.set, second.count.trans first.count,
    ⟨second.sizes.1.trans first.sizes.1, second.sizes.2.trans first.sizes.2⟩, fun old read => ?_,
      first.rows.trans second.rows⟩
  obtain ⟨mid, readMid, size, each⟩ := first.entries old read
  obtain ⟨new, readNew, size', each'⟩ := second.entries mid readMid
  refine ⟨new, readNew, size'.trans size, fun i e h => ?_⟩
  obtain ⟨e', h', aged⟩ := each i e h
  obtain ⟨e'', h'', aged'⟩ := each' i e' h'
  exact ⟨e'', h'', aged.trans aged'⟩

/-- The same with UDP's state aged. -/
theorem UdpTableAged.of_rows {before after : UdpSocks} (set : after.set = before.set) (count : after.count = before.count)
    (entries : after.entries = before.entries) (aged : UdpAged (memOf udp) before.udp after.udp)
    (sizes : UdpSizesKept before after := by exact ⟨rfl, rfl⟩) :
    UdpTableAged udp before after :=
  { UdpTableMoved.of_rows set count entries aged.rows sizes with
    idle := fun i was => ⟨aged.idle i was, fun old read => ⟨old, by rw [entries]; exact read, rfl⟩⟩ }

theorem UdpTableAged.refl (table : UdpSocks) : UdpTableAged udp table table := .of_rows rfl rfl rfl (.refl _)

theorem UdpEntrySame.trans {a b c : UdpSocks} {i : Usize} (first : UdpEntrySame udp a b i)
    (second : UdpEntrySame udp b c i) : UdpEntrySame udp a c i := fun old read =>
  let ⟨mid, readMid, same₁⟩ := first old read
  let ⟨new, readNew, same₂⟩ := second mid readMid
  ⟨new, readNew, same₂.trans same₁⟩

theorem UdpTableAged.trans {a b c : UdpSocks} (first : UdpTableAged udp a b) (second : UdpTableAged udp b c) :
    UdpTableAged udp a c :=
  { first.toUdpTableMoved.trans second.toUdpTableMoved with
    idle := fun i was =>
      let ⟨mid, same₁⟩ := first.idle i was
      let ⟨last, same₂⟩ := second.idle i mid
      ⟨last, same₁.trans same₂⟩ }

/-- An error is kept for a row a handle names, and dropped for any other. -/
theorem udpNoteError_moved (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {slot : Usize}
    {error : sockets.udp.UdpError}
    (run : sockets.udp.UdpSockets.note_error udp before slot error = ok after) : UdpTableMoved udp before after := by
  obtain ⟨es, back, read, mutable, keep⟩ := entriesLaw before.entries
  unfold sockets.udp.UdpSockets.note_error at run
  simp only [mutable, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut] at run
  have wrote : ∀ (e : sockets.UdpEntry) (next : sockets.UdpEntry), es[slot]? = some e → UdpEntryAged e next →
      UdpTableMoved udp before { before with entries := back (es.set_opt slot (some next)) } := by
    intro e next at_ aged
    obtain ⟨old, new, readOld, readNew, at0, isNew⟩ := udpSplitEntryWritten_of_back read keep at_ next
    refine ⟨rfl, rfl, ⟨rfl, rfl⟩, fun old' read' => ?_, .refl _⟩
    obtain rfl := Library.ok_inj (readOld.symm.trans read')
    refine ⟨new, readNew, by simp only [Slice.length, isNew, List.length_set], fun i x h => ?_⟩
    by_cases same_ : slot.val = i
    · subst same_
      obtain rfl := Option.some.inj (at0.symm.trans h)
      exact ⟨next, by rw [isNew]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 at0).1, aged⟩
    · exact ⟨x, by rw [isNew, List.getElem?_set_ne same_]; exact h, .inl rfl⟩
  cases at_ : es[slot]? with
  | none =>
    rw [at_] at run
    obtain rfl := Library.ok_inj run
    refine ⟨rfl, rfl, ⟨rfl, rfl⟩, fun old read' => ?_, .refl _⟩
    obtain rfl := Library.ok_inj (read.symm.trans read')
    have same_ : es.set_opt slot none = es := by
      apply Slice.ext
      rw [Slice.set_opt_val_eq]
      have := udpList_set_opt_same es.val slot.val
      have none_ : es.val[slot.val]? = none := at_
      rwa [none_] at this
    refine ⟨es, ?_, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩
    have kept := keep es rfl
    rw [← same_] at kept
    simpa only [same_] using kept
  | some e =>
    rw [at_] at run
    cases state : e.state <;>
      simp only [state, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run <;>
      obtain rfl := Library.ok_inj run
    · exact wrote e _ at_ (.inl rfl)
    · exact wrote e _ at_ (.inr ⟨state, some error, by rw [← state]⟩)
    · exact wrote e _ at_ (.inl rfl)

/-- An error noted for another row leaves the entry at `i`. -/
theorem udpNoted_same (entriesLaw : EntriesLaw udp) {i : Usize} {notes : List UdpNote} {before after : UdpSocks}
    (run : udpNoted udp before notes = ok after) (others : ∀ note ∈ notes, note.1 ≠ i) :
    UdpEntrySame udp before after i := by
  induction notes generalizing before with
  | nil => cases Library.ok_inj run; exact fun old read => ⟨old, read, rfl⟩
  | cons note rest ih =>
    obtain ⟨_, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, read, wrote, kept⟩ := socket_note_error_eq udp entriesLaw before note.1 note.2
    obtain rfl := Library.ok_inj (wrote.symm.trans first)
    refine .trans (fun old readOld => ?_) (ih run fun note here => others note (List.mem_cons_of_mem _ here))
    obtain rfl := Library.ok_inj (read.symm.trans readOld)
    exact ⟨_, kept, (slice_set_opt_map ..).trans (by simp [others note List.mem_cons_self])⟩

/-- UDP's new state, with its refusals noted in the entries. None of them is about an idle row. -/
theorem UdpTableAged.noted (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {out : Udp UM U P Rows Addr}
    {reports : List UdpLayerSim.Ab} (noted : UdpSetAfter udp before after out reports)
    (aged : UdpAged (memOf udp) before.udp out)
    (others : ∀ i, UdpRowIdle (memOf udp) before.udp i →
      ∀ note ∈ udpReportNotes (udpSizes out) reports, note.1 ≠ i) : UdpTableAged udp before after :=
  have first : UdpTableMoved udp before { before with udp := out } := .of_rows rfl rfl rfl aged.rows
  { first.trans (noted.frame (fun _ => .of_rows rfl rfl rfl (.refl _)) .trans (udpNoteError_moved entriesLaw)) with
    idle := fun i was => ⟨noted.udp_eq ▸ aged.idle i was,
      fun old read => udpNoted_same entriesLaw noted.run (others i was) old read⟩ }

/-- An error noted for a row that is not idle. -/
theorem UdpTableAged.note (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {slot : Usize}
    {error : sockets.udp.UdpError} (run : sockets.udp.UdpSockets.note_error udp before slot error = ok after)
    (busy : ¬ UdpRowIdle (memOf udp) before.udp slot) : UdpTableAged udp before after :=
  { udpNoteError_moved entriesLaw run with
    idle := fun i was =>
      ⟨by rw [note_error_fields run]; exact was, udpNoted_same entriesLaw ((udpNoted_one ..).trans run) fun note here => by
        obtain rfl := List.mem_singleton.mp here
        rintro rfl
        exact busy was⟩ }

theorem udpPullAll_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before tick = ok (handed, after)) : UdpTableAged udp before after :=
  let ⟨_, pulls, noted, _⟩ := pull_all_pulled run
  let ⟨aged, silent⟩ := udpPulls_aged storage.rows pulls
  .noted entriesLaw noted aged fun i was => silent i was _

/-- The copy of the interface's settings: new sources, sizes and checks. -/
theorem udpCopy_aged (storage : UdpStorageLaws (memOf udp)) {cfg : ifaceOn! lm im} {before after : UdpSocks}
    (run : iface.InterfaceOf.copy_to_udp lm.mem im.mem udp cfg before cfg.stack.sources cfg.stack.addresses = ok after) :
    UdpTableAged udp before after := by
  obtain ⟨addresses, _, _, checks, rfl⟩ := copy_to_udp_iff.1 run
  exact .of_rows rfl rfl rfl
    ((UdpAged.same (a := before.udp) (b := syncedUdp cfg before.udp addresses) rfl).trans
      (check_sources_aged storage.rows checks))

/-- The slow sync: the copy, and the waits it ends. -/
theorem udpSyncSlow_aged (storage : UdpStorageLaws (memOf udp))
    {cfg : ifaceOn! lm im} {before after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp cfg before = ok after) :
    UdpTableAged udp before.udp after.udp := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  have run := sync.unblocked
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run
  obtain ⟨open_, unblocked, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine (udpCopy_aged storage sync.copied).trans ?_
  unfold sockets.udp.UdpSockets.unblock at unblocked
  split at unblocked
  · unfold sockets.udp.UdpSockets.unblock_cold at unblocked
    obtain ⟨_, cleared, unblocked⟩ := Library.bind_ok_inv unblocked
    cases Library.ok_inj unblocked
    exact .of_rows rfl rfl rfl (unblocked_aged storage.rows cleared)
  · cases Library.ok_inj unblocked; exact .refl _

theorem udpPrepareSockets_aged (storage : UdpStorageLaws (memOf udp))
    {cfg : ifaceOn! lm im} {before after : Socks} {active : Bool}
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp cfg before = ok (active, after)) :
    UdpTableAged udp before.udp after.udp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have first : UdpTableAged udp before.udp mid.udp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact .refl _
    | true => exact udpSyncSlow_aged storage synced
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  pop ran; pop ran
  cases (Library.ok_pair_inj ran).2
  exact first

theorem udpSocketArrive_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive before tick record = ok (answer, after)) :
    UdpTableAged udp before.udp after.udp := by
  have cold : ∀ {after : Socks} {record answer},
      sockets.upper.SocketSet.arrive_udp_cold tcp udp before tick record = ok (answer, after) →
      UdpTableAged udp before.udp after.udp := by
    intro after record answer run
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨a, u⟩, arrived, run⟩ := Library.bind_ok_inv run
    have first : UdpTableAged udp before.udp { before.udp with udp := u } :=
      .of_rows rfl rfl rfl (arrive_aged storage.rows (now := tick) arrived)
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; exact first
    | Up report =>
      obtain ⟨_, _, _, _, rfl, read, bound⟩ := UdpLayerTop.takes_arrive_up_icmp _ (udpRowsOkOfLawful storage.rows) (now := tick) arrived
      obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact first.trans (.note entriesLaw noted fun ⟨⟨_, read', quiet⟩, _⟩ => by
        obtain rfl := Library.ok_inj (read'.symm.trans read)
        exact bound (quiet _ rfl).1)
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp before tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  pop run; split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    pop run
    obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases (Library.ok_pair_inj run).2; exact .refl _)
  · split at run
    · cases record with
      | ProbeDue => exact cold run
      | Upward r =>
        cases r with
        | Error _ _ => exact cold run
        | Transport _ _ =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨_, acquiring⟩, -, run⟩ := Library.bind_ok_inv run
          cases acquiring with
          | true => exact cold run
          | false =>
            obtain ⟨⟨a, u⟩, taken, run⟩ := Library.bind_ok_inv run
            have first : UdpTableAged udp before.udp { before.udp with udp := u } :=
              .of_rows rfl rfl rfl (take_aged storage.rows (UdpEffect.take_to_run taken))
            cases a <;> (cases (Library.ok_pair_inj run).2; exact first)
    · cases (Library.ok_pair_inj run).2; exact .refl _

theorem udpSocketUnblocked_aged (storage : UdpStorageLaws (memOf udp)) {before after : Socks}
    (run : (socketUpper tcp udp).unblocked before = ok after) : UdpTableAged udp before.udp after.udp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run
  obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold sockets.udp.UdpSockets.unblock at unblocked
  split at unblocked
  · unfold sockets.udp.UdpSockets.unblock_cold at unblocked
    obtain ⟨_, cleared, unblocked⟩ := Library.bind_ok_inv unblocked
    cases Library.ok_inj unblocked
    exact .of_rows rfl rfl rfl (unblocked_aged storage.rows cleared)
  · cases Library.ok_inj unblocked; exact .refl _

theorem udpSocketLearned_aged {before after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken before = ok (lesson, after)) :
    UdpTableAged udp before.udp after.udp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp before = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  simp only [Std.bind_ok, Std.uncurry_apply_pair] at run
  split at run
  · cases (Library.ok_pair_inj run).2; exact .of_rows rfl rfl rfl (.same rfl)
  · cases (Library.ok_pair_inj run).2; exact .refl _

theorem udpSocketFailedV6_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Socks} {now : U64} {hop : U128} (run : (socketUpper tcp udp).failed_v6 before now hop = ok after) :
    UdpTableAged udp before.udp after.udp := by
  obtain ⟨_, _, _, _, lost, pulls, noted, _⟩ := socket_failed_v6_eq run
  have first := failed_v6_aged storage.rows (now := now) lost
  obtain ⟨aged, silent⟩ := udpPulls_aged storage.rows pulls.toPulls
  exact .noted entriesLaw noted (first.trans aged) fun i was => silent i (first.idle i was) _

/-- Everything one delivered frame, or a run of them, asks of the sockets. -/
theorem udpReceiveUpper_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Socks} {tick : U64} (run : ReceiveUpperRun (socketUpper tcp udp) tick before after) :
    UdpTableAged udp before.udp after.udp := by
  induction run with
  | «same» => exact .refl _
  | unblock run => exact udpSocketUnblocked_aged storage run
  | arrive run => exact udpSocketArrive_aged storage entriesLaw run
  | learn run => exact udpSocketLearned_aged run
  | trans _ _ ih ih' => exact ih.trans ih'

end StackGlue.Poll
