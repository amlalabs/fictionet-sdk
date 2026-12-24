import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeLayer
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollEntryUdpConfig
import StackProofs.Top.Glue.PollPublicUdpSplitSendStorage
import StackProofs.Effect.Stack.ConfigGen

/-! # The socket set's own calls during a poll keep every UDP reservation

Arrivals, reports, failed lookups, the pull and the sync, each `UdpTableAged`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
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
theorem UdpTableAged.of_rows {before after : UdpSocks} (set : after.set = before.set) (count : after.count = before.count)
    (entries : after.entries = before.entries) (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows)
    (sizes : UdpSizesKept before after := by exact ⟨rfl, rfl⟩) :
    UdpTableAged udp before after :=
  ⟨set, count, sizes, fun old read => ⟨old, by rw [entries]; exact read, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩, rows⟩

theorem UdpTableAged.refl (table : UdpSocks) : UdpTableAged udp table table := .of_rows rfl rfl rfl (.refl _)

theorem UdpTableAged.trans {a b c : UdpSocks} (first : UdpTableAged udp a b) (second : UdpTableAged udp b c) :
    UdpTableAged udp a c := by
  refine ⟨second.set.trans first.set, second.count.trans first.count,
    ⟨second.sizes.1.trans first.sizes.1, second.sizes.2.trans first.sizes.2⟩, fun old read => ?_, first.rows.trans second.rows⟩
  obtain ⟨mid, readMid, size, each⟩ := first.entries old read
  obtain ⟨new, readNew, size', each'⟩ := second.entries mid readMid
  refine ⟨new, readNew, size'.trans size, fun i e h => ?_⟩
  obtain ⟨e', h', aged⟩ := each i e h
  obtain ⟨e'', h'', aged'⟩ := each' i e' h'
  exact ⟨e'', h'', aged.trans aged'⟩

/-- An error is kept for a row a handle names, and dropped for any other. -/
theorem udpNoteError_aged (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {slot : Usize}
    {error : sockets.udp.UdpError}
    (run : sockets.udp.UdpSockets.note_error udp before slot error = ok after) : UdpTableAged udp before after := by
  obtain ⟨es, back, read, mutable, keep⟩ := entriesLaw before.entries
  unfold sockets.udp.UdpSockets.note_error at run
  simp only [mutable, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut] at run
  have wrote : ∀ (e : sockets.UdpEntry) (next : sockets.UdpEntry), es[slot]? = some e → UdpEntryAged e next →
      UdpTableAged udp before { before with entries := back (es.set_opt slot (some next)) } := by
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

/-- UDP's new state, with its refusals noted in the entries. -/
theorem UdpTableAged.noted (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {out : Udp UM U P Rows Addr}
    {reports : List UdpLayerSim.Ab} (noted : UdpSetAfter udp before after out reports)
    (rows : UdpRowsAged (memOf udp) before.udp.rows out.rows) : UdpTableAged udp before after :=
  have first : UdpTableAged udp before { before with udp := out } := .of_rows rfl rfl rfl rows
  first.trans (noted.frame .refl .trans (udpNoteError_aged entriesLaw))

/-- A drain of the refusals UDP owes. -/
private theorem udpSetDrained_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {tick : U64} (run : UdpSetDrained udp tick before after) :
    UdpTableAged udp before after :=
  let ⟨_, pulls, noted⟩ := run
  .noted entriesLaw noted (udpErrorDrain_aged storage pulls.toDrain)

theorem udpPullAll_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before tick = ok (handed, after)) : UdpTableAged udp before after :=
  let ⟨_, _, noted, _⟩ := pull_all_pulled run
  .noted entriesLaw noted (udpPullRun_aged storage (udp_pull_all_to_run udp run).1)

/-- The slow sync: new sources, sizes and checks. -/
theorem udpSyncSlow_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {cfg : iface.InterfaceOf R MB} {before after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp cfg before = ok after) :
    UdpTableAged udp before.udp after.udp := by
  unfold iface.InterfaceOf.sync_sockets_slow at run
  obtain ⟨⟨v4, v6⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  pop run; pop run
  obtain ⟨addresses, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨sized, sizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨checked, checks, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mtu, run⟩ := Library.bind_ok_inv run
  pop run; pop run; pop run
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run
  obtain ⟨open_, unblocked, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases Library.ok_inj mtu
  have first : UdpTableAged udp before.udp sized := by
    obtain ⟨mid, _, _, _, drain0, resized, _, _, drain1⟩ := set_sizes_drained sizes
    have start := udpSetDrained_aged storage entriesLaw drain0
    have last := udpSetDrained_aged storage entriesLaw drain1
    refine .trans ?_ (start.trans (.trans ?_ last))
    · exact .of_rows rfl rfl rfl (.refl _)
    · exact .of_rows rfl rfl rfl (udpSetSizes_aged storage resized)
  have second : UdpTableAged udp sized { sized with udp := checked } :=
    .of_rows rfl rfl rfl (udpCheckSources_aged storage checks)
  refine first.trans (second.trans ?_)
  unfold sockets.udp.UdpSockets.unblock at unblocked
  split at unblocked
  · unfold sockets.udp.UdpSockets.unblock_cold at unblocked
    obtain ⟨_, cleared, unblocked⟩ := Library.bind_ok_inv unblocked
    cases Library.ok_inj unblocked
    exact .of_rows rfl rfl rfl (udpUnblocked_aged storage cleared)
  · cases Library.ok_inj unblocked; exact .refl _

theorem udpPrepareSockets_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {cfg : iface.InterfaceOf R MB} {before after : Socks} {active : Bool}
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp cfg before = ok (active, after)) :
    UdpTableAged udp before.udp after.udp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have first : UdpTableAged udp before.udp mid.udp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact .refl _
    | true => exact udpSyncSlow_aged storage entriesLaw synced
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
      .of_rows rfl rfl rfl (udpArrive_aged storage (tick := tick) arrived)
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; exact first
    | Up report =>
      cases report <;> try (cases (Library.ok_pair_inj run).2; exact first)
      obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact first.trans (udpNoteError_aged entriesLaw noted)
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
              .of_rows rfl rfl rfl (udpTake_aged storage (UdpEffect.take_to_run taken))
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
    exact .of_rows rfl rfl rfl (udpUnblocked_aged storage cleared)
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
  · cases (Library.ok_pair_inj run).2; exact .of_rows rfl rfl rfl (.refl _)
  · cases (Library.ok_pair_inj run).2; exact .refl _

theorem udpSocketFailedV6_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Socks} {now hop : U64} (run : (socketUpper tcp udp).failed_v6 before now hop = ok after) :
    UdpTableAged udp before.udp after.udp := by
  obtain ⟨_, _, _, _, lost, pulls, noted, _⟩ := socket_failed_v6_eq run
  exact .noted entriesLaw noted ((udpFailedV6_aged storage (now := now) lost).trans (udpErrorDrain_aged storage pulls.toDrain))

/-- Everything one delivered frame, or a run of them, asks of the sockets. -/
theorem udpReceiveUpper_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Socks} (run : ReceiveUpperRun (socketUpper tcp udp) before after) :
    UdpTableAged udp before.udp after.udp := by
  induction run with
  | «same» => exact .refl _
  | unblock run => exact udpSocketUnblocked_aged storage run
  | arrive run => exact udpSocketArrive_aged storage entriesLaw run
  | learn run => exact udpSocketLearned_aged run
  | trans _ _ ih ih' => exact ih.trans ih'

end StackGlue.Poll
