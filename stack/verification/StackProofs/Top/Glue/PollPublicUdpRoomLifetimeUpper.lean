import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeLayer
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollEntryUdpConfig
import StackProofs.Top.Glue.PollPublicUdpSplitSendStorage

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
    (entries : after.entries = before.entries) (rows : UdpRowsAged (memOf udp) before.udp.rows after.udp.rows) :
    UdpTableAged udp before after :=
  ⟨set, count, fun old read => ⟨old, by rw [entries]; exact read, rfl, fun _ e h => ⟨e, h, .inl rfl⟩⟩, rows⟩

theorem UdpTableAged.refl (table : UdpSocks) : UdpTableAged udp table table := .of_rows rfl rfl rfl (.refl _)

theorem UdpTableAged.trans {a b c : UdpSocks} (first : UdpTableAged udp a b) (second : UdpTableAged udp b c) :
    UdpTableAged udp a c := by
  refine ⟨second.set.trans first.set, second.count.trans first.count, fun old read => ?_, first.rows.trans second.rows⟩
  obtain ⟨mid, readMid, size, each⟩ := first.entries old read
  obtain ⟨new, readNew, size', each'⟩ := second.entries mid readMid
  refine ⟨new, readNew, size'.trans size, fun i e h => ?_⟩
  obtain ⟨e', h', aged⟩ := each i e h
  obtain ⟨e'', h'', aged'⟩ := each' i e' h'
  exact ⟨e'', h'', aged.trans aged'⟩

/-- An ICMP error is kept for a row a handle names, and dropped for any other. -/
theorem udpNoteIcmp_aged (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {slot : Usize}
    {message : fictionet_interface_datagrams.IcmpMessage}
    (run : sockets.udp.UdpSockets.note_icmp udp before slot message = ok after) : UdpTableAged udp before after := by
  obtain ⟨es, back, read, mutable, keep⟩ := entriesLaw before.entries
  unfold sockets.udp.UdpSockets.note_icmp at run
  simp only [mutable, Std.bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut] at run
  have wrote : ∀ (e : sockets.UdpEntry) (next : sockets.UdpEntry), es[slot]? = some e → UdpEntryAged e next →
      UdpTableAged udp before { before with entries := back (es.set_opt slot (some next)) } := by
    intro e next at_ aged
    obtain ⟨old, new, readOld, readNew, at0, isNew⟩ := udpSplitEntryWritten_of_back read keep at_ next
    refine ⟨rfl, rfl, fun old' read' => ?_, .refl _⟩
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
    refine ⟨rfl, rfl, fun old read' => ?_, .refl _⟩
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
    · exact wrote e _ at_ (.inr ⟨state, some message, by rw [← state]⟩)
    · exact wrote e _ at_ (.inl rfl)

private theorem udp_pull_heads_meta {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} {tick : U64}
    (run : sockets.udp.UdpSockets.pull_heads udp before tick = ok after) :
    after.set = before.set ∧ after.entries = before.entries ∧ after.count = before.count := by
  unfold sockets.udp.UdpSockets.pull_heads at run
  obtain ⟨result, ran, rest⟩ := Library.bind_ok_inv run
  have hStays : ∀ (u : UdpSocks) res, sockets.udp.UdpSockets.pull_heads_loop udp u tick = ok res →
      res.1 = u.set ∧
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.entries ∧
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.count := by
    apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp tick
      (motive := fun loop => ∀ u res, loop u = ok res →
        res.1 = u.set ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.entries ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.count)
    · exact Loop.answers_admissible1 _
    · intro loop ih u res ran
      obtain ⟨⟨more, u'⟩, _, ran⟩ := Library.bind_ok_inv ran
      cases more with
      | true => exact ih { u with udp := u' } res ran
      | false =>
        change (if u'.turn = u.udp.turn then _ else _) = ok res at ran
        split at ran
        · cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
        · exact ih { u with udp := u' } res ran
  have hMeta := hStays before result ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := result
  cases Library.ok_inj rest
  exact hMeta

theorem udpPullAll_aged (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks} {tick : U64}
    (run : sockets.udp.UdpSockets.pull_all udp before tick = ok after) : UdpTableAged udp before after := by
  have rows := udpPullRun_aged storage (udp_pull_all_to_run udp run).1
  have fields : after.set = before.set ∧ after.entries = before.entries ∧ after.count = before.count := by
    unfold sockets.udp.UdpSockets.pull_all at run
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv run
    split at ran
    · unfold sockets.udp.UdpSockets.pull_single at ran
      dsimp only at ran
      split at ran
      · split at ran
        · obtain ⟨row, _, ran⟩ := Library.bind_ok_inv ran
          cases row with
          | none => pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨head, _, ran⟩ := Library.bind_ok_inv ran
            cases head with
            | none => pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
            | some _ =>
              obtain ⟨sendable, _, ran⟩ := Library.bind_ok_inv ran
              cases sendable with
              | true => cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
              | false => pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
        · pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
      · pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
    · exact udp_pull_heads_meta ran
  exact .of_rows fields.1 fields.2.2 fields.2.1 rows

/-- The slow sync: new sources, sizes and checks. -/
theorem udpSyncSlow_aged (storage : UdpStorageLaws (memOf udp)) {cfg : iface.InterfaceOf R MB} {before after : Socks}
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
    unfold sockets.udp.UdpSockets.set_sizes at sizes
    obtain ⟨out0, loop0, sizes⟩ := Library.bind_ok_inv sizes
    obtain ⟨mid, resized, sizes⟩ := Library.bind_ok_inv sizes
    pop sizes; pop sizes
    obtain ⟨out1, loop1, sizes⟩ := Library.bind_ok_inv sizes
    cases Library.ok_inj sizes
    obtain ⟨drain0, _, set, entries, count, _⟩ := set_sizes_loop0_to_drain udp _ _ out0 loop0
    obtain ⟨drain1, _⟩ := set_sizes_loop1_to_drain udp _ mid out1 loop1
    exact .of_rows set count entries
      ((udpErrorDrain_aged storage drain0).trans ((udpSetSizes_aged storage resized).trans (udpErrorDrain_aged storage drain1)))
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

theorem udpPrepareSockets_aged (storage : UdpStorageLaws (memOf udp)) {cfg : iface.InterfaceOf R MB}
    {before after : Socks} {active : Bool}
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp cfg before = ok (active, after)) :
    UdpTableAged udp before.udp after.udp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap Stack.impl.config_gen at ran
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
      .of_rows rfl rfl rfl (udpArrive_aged storage (tick := tick) arrived)
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; exact first
    | Up report =>
      cases report <;> try (cases (Library.ok_pair_inj run).2; exact first)
      obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact first.trans (udpNoteIcmp_aged entriesLaw noted)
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

private def failureUdpSocks
    (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
      Option fictionet_interface_datagrams.SendRefusal × Usize × Std.Array U8 32#usize ×
      U64 × U64 × BootstrapMode UM × Option fictionet_interface_datagrams.TooBig × UE ×
      Usize × Usize × Usize × Usize × Usize × Bool) : UdpSocks :=
  let (i, t1, i1, i2, i3, i4, t2, i5, i6, o, i7, a, i8, i9, bm, o1, t3, i10, i11, i12, i13, i14, _) := out
  { set := i
    udp :=
      { rows := t1, turn := i1, chosen := i2, source4 := i3, source6 := i4, addresses := t2,
        size4_max := i5, size6_max := i6, send_error := o, send_error_at := i7,
        ephemeral_key := a, ephemeral_binds := i8, deferred_at := i9, bootstrap := bm, too_big := o1 }
    entries := t3, count := i10, queue_entries := i11, queue_bytes := i12,
    payload4_max := i13, payload6_max := i14 }

theorem udpSocketFailedV6_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Socks} {now hop : U64} (run : (socketUpper tcp udp).failed_v6 before now hop = ok after) :
    UdpTableAged udp before.udp after.udp := by
  have loop : ∀ (us : UdpSocks) (b : Bool) out,
      sockets.upper.SocketSet.report_failed_v6_loop tcp udp us b now = ok out →
      UdpTableAged udp us (failureUdpSocks out) := by
    apply sockets.upper.SocketSet.report_failed_v6_loop.fixpoint_induct tcp udp now
      (motive := fun loop => ∀ us b out, loop us b = ok out → UdpTableAged udp us (failureUdpSocks out))
    · exact Loop.answers_admissible2 _
    · intro loop ih us b out run
      dsimp only at run
      split at run
      · obtain ⟨⟨p, next⟩, pulled, run⟩ := Library.bind_ok_inv run
        have first : UdpTableAged udp us { us with udp := next } :=
          .of_rows rfl rfl rfl (udpPull_aged storage pulled)
        cases p with
        | Taken | Nothing => exact first.trans (ih { us with udp := next } b out run)
        | Up report =>
          cases report with
          | IpResult handle result =>
            cases handle with
            | none => exact first.trans (ih { us with udp := next } b out run)
            | some slot =>
              cases result with
              | Sent => exact first.trans (ih { us with udp := next } b out run)
              | Refused refusal =>
                cases refusal with
                | AddressUnreachable6 =>
                  obtain ⟨noted, note, run⟩ := Library.bind_ok_inv run
                  exact (first.trans (udpNoteIcmp_aged entriesLaw note)).trans (ih noted true out run)
                | _ => exact first.trans (ih { us with udp := next } b out run)
          | _ => exact first.trans (ih { us with udp := next } b out run)
      · cases Library.ok_inj run; exact .refl us
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp before now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  pop run
  obtain ⟨u1, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, walked, run⟩ := Library.bind_ok_inv run
  have same_ : after.udp = failureUdpSocks out := by
    rcases out with ⟨i, t1, i1, i2, i3, i4, t2, i5, i6, o, i7, a, i8, i9, bm, o1, t3, i10, i11, i12, i13, i14, b⟩
    exact congrArg sockets.SocketSet.udp (Library.ok_inj run).symm
  rw [same_]
  have first : UdpTableAged udp before.udp { before.udp with udp := u1 } :=
    .of_rows rfl rfl rfl (udpFailedV6_aged storage (now := now) failed)
  exact first.trans (loop _ before.arrived_changed out walked)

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
