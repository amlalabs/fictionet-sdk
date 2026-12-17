import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # Native `udp_step` that sent nothing, with cold wildcards waiting

The step may start with any lookups, none included. The ordinary run and the
trackers are carried as in `coldWildcardMany_udp_step_no_send_of_run`. A
wildcard that has to wait for a lookup, first time or again, is covered. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingMark

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `i` started to wait for `hop`. The table without lookups is the one of
`plain`, the state before. -/
theorem UdpLookupsCleared.marked {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}
    {plain s' p : UdpState} {i : Usize} {hop : U64} (cleared : UdpLookupsCleared mem lookups plain p)
    (mark : UdpWaitMarked mem plain s' i hop)
    (idle : ∀ sock, (uRowsMk mem).row p.rows i = ok (some sock) → sock.wait_v6 = .None) :
    UdpLookupsCleared mem (lookups.set i (.resolving hop)) s' p := by
  obtain ⟨sock, read, _, read'⟩ := mark.row
  have frame := cleared.frame
  refine ⟨?_, cleared.count.trans mark.count.symm, fun j => ?_, fun j sk some_ readJ => ?_⟩
  · rw [mark.frame]; exact frame
  · by_cases eq : j = i
    · subst eq
      have there := cleared.fwd read
      have none_ := idle _ there
      rw [there, read', ColdWildcardLookups.set_same]
      cases l : lookups j with
      | none =>
        rw [l] at none_
        change sock.wait_v6 = .None at none_
        simp only [Std.bind_ok, Option.map_some, ColdWildcardLookup.clear]
        rw [← none_]
      | resolving _ | failed _ => simp [ColdWildcardLookup.clear]
    · rw [mark.other j eq, ColdWildcardLookups.set_other _ eq]; exact cleared.row j
  · by_cases eq : j = i
    · subst eq
      rw [read'] at readJ
      obtain rfl := Option.some.inj (Library.ok_inj readJ)
      rw [ColdWildcardLookups.set_same]; rfl
    · rw [ColdWildcardLookups.set_other _ eq] at some_ ⊢
      exact cleared.waits j sk some_ ((mark.other j eq).symm.trans readJ)

/-- Native `unsent` of the first entry of row `occ.slot`, whatever the row waits for. -/
theorem coldWildcardResolving_unsent_head_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsMk mem)) {s s' : UdpState} {now : U64} {occ : ColdWildcardOccurrence}
    {check : SourceCheck} {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta}
    {pay : Slice U8} {why : fictionet_interface_datagrams.SendRefusal}
    (row : (uRowsMk mem).row s.rows occ.slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (entry : ColdWildcardEntryMatch occ check pay.val m) (chosen : s.chosen = occ.slot)
    (run : udpUnsent mem s now why = ok s') : ColdWildcardResolvingUnsent mem s s' occ why := by
  unfold udpUnsent Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at run
  rw [chosen] at run
  obtain ⟨left, refused, run⟩ := Library.bind_ok_inv run
  obtain ⟨next, added, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨tx', taken⟩ := refuse_takes_head laws (s := { s with chosen := core.num.Usize.MAX }) row view refused
  have frame := taken.frame
  refine ⟨by conv_lhs => rw [frame], ?_, taken.count, ⟨sock, tx', m, rest, met, check, pay, row, taken.rowAt,
    view, entry, taken.view⟩, taken.rowOther⟩
  have h := UScalar.add_equiv occ.slot 1#usize
  rw [added] at h
  simpa using h.2.1

end ResolvingMark

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

private theorem settled_twice (tracked : List ColdWildcardTracked) :
    (tracked.map (·.settled)).map (·.settled) = tracked.map (·.settled) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨_, _, phase⟩ := t
  cases phase <;> rfl

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Every native `udp_step` that returned and sent nothing, from any lookups. -/
theorem coldWildcardResolving_udp_step_no_send_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : ColdWildcardResolvingHistory} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp s.stack.last_now history set set' went ∧
    UdpNoSendLower driver tcp udp isIp s s' now dev dev' set set' went := by
  obtain ⟨calls, written, lower⟩ := udp_step_no_send_of_run noSend step
  refine ⟨?_, lower⟩
  have rows := udpRowsOkOfLawful storage.rows
  have count : set'.udp.count = n := by rw [written]; exact initial.1
  have logged := initial.2.1
  have oldHead : ∀ i, history.lookups i ≠ .none →
      ∃ t ∈ history.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6 := by
    obtain ⟨_, _, _, _, st⟩ := initial; exact st.body.lookupHead
  have settledHead := (ColdWildcardHeadsKept.settled history.base.tracked history.lookups).lookupHead oldHead
  have settledLog := (ColdWildcardHeadsKept.settled history.base.tracked history.lookups).logged logged
  cases calls with
  | quiet prepare =>
    refine .quiet prepare ?_
    obtain ⟨_, _, q, tagged, st⟩ := initial
    obtain ⟨p, cleared, stP⟩ := st.ready rows
    obtain ⟨p', prepareP, cleared'⟩ := udp_prepare_cleared rows st.body.count cleared prepare
    have sameError : p.send_error = set.udp.udp.send_error := by rw [cleared.frame]
    by_cases free : p.send_error = none
    · obtain ⟨q', tagged', next⟩ := coldWildcardMany_prepare_none_of_run rows
        (wcLog := history.base.events.wildcards)
        ⟨q, tagged, stP.run, stP.kept, stP.notUnfit, stP.body, stP.slotSound free⟩ prepareP
      exact ⟨count, settledLog [], q', tagged', by
        simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
          ColdWildcardEgressEvents.append_empty] using
          next.toOwing.of_ready rows cleared' settledHead fun _ => st.lookupSound (sameError.symm.trans free)⟩
    · obtain ⟨_, fields, same_, next⟩ := stP.prepare_owed free prepareP
      have owed : set'.udp.udp.send_error ≠ none := by
        have := congrArg Udp.send_error (cleared'.frame.symm.trans fields)
        change set'.udp.udp.send_error = p.send_error at this
        rw [this]; exact free
      refine ⟨count, settledLog [], q, tagged, ?_⟩
      have last := next.of_ready rows cleared' (fun i some_ => by rw [← same_]; exact settledHead i some_)
        fun free' => (owed free').elim
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
          ColdWildcardEgressEvents.append_empty, same_] using last
  | full prepare =>
    obtain ⟨clear, sound, _, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, next⟩⟩ :=
      coldWildcardResolving_prepare_some storage initial prepare
    · have split_ := taken.head.tracked
      rw [split_] at rel oldHead logged
      have selectedP : readyP.chosen = occ.slot := by rw [taken.sameP.2]; exact taken.head.selected
      have next := coldWildcard_prepare_either storage rel taken.prepareP selectedP
      have source : coldWildcardSource occ p = coldWildcardSource occ set.udp.udp := by
        unfold coldWildcardSource; rw [taken.sameP.1]
      rw [source] at next
      have kept := ColdWildcardHeadsKept.prepared (before := before) (after := after) (occ := occ) (phase := phase)
        (phase.afterPrepare (coldWildcardSource occ set.udp.udp)) history.lookups
      refine .wildcardFull taken.head (.of_ready rows count ?_ cleared (kept.lookupHead oldHead) sound
        (kept.logged logged []))
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append, List.append_nil] using next
    · refine .ordinaryFull head (.of_ready rows count ?_ cleared settledHead sound (settledLog []))
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append_empty] using next
  | deferred prepare deferred =>
    obtain ⟨clear, sound, freeR, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, next⟩⟩ :=
      coldWildcardResolving_prepare_some storage initial prepare
    · have split_ := taken.head.tracked
      rw [split_] at rel
      have selectedP : readyP.chosen = occ.slot := by rw [taken.sameP.2]; exact taken.head.selected
      have source : coldWildcardSource occ p = coldWildcardSource occ set.udp.udp := by
        unfold coldWildcardSource; rw [taken.sameP.1]
      obtain ⟨sock, _, _, _, _, _, read, _⟩ := taken.row
      have inside := taken.inside
      rw [← taken.head.selected] at inside read
      obtain ⟨p', deferredP, cleared'⟩ := udp_deferred_cleared rows taken.countR inside ⟨sock, read⟩ cleared deferred
      obtain ⟨_, _, _, _, _, next⟩ := coldWildcardMany_prepare_deferred_of_run storage rel taken.prepareP selectedP
        deferredP
      have row := udp_deferred_row_of_run rows taken.countR inside deferred
      rw [taken.head.selected] at row
      refine .wildcardDeferred taken.head deferred row (.of_ready rows count ?_ cleared' settledHead sound
        (settledLog []))
      change ColdWildcardManyRel _ _ _ _ _ _ _ _ _ (_ ++ [.prepareSelectSource occ (coldWildcardSource occ p)]) at next
      rw [source] at next
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append, List.append_nil, split_] using next
    · obtain ⟨sock, read, _⟩ := head.row
      have countR : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
          _ = ok n := cleared.count.symm.trans next.choose_spec.choose_spec.body.count
      obtain ⟨p', deferredP, cleared'⟩ := udp_deferred_cleared rows countR head.inside ⟨sock, read⟩ cleared deferred
      have sameP := cleared.choice
      obtain ⟨_, next⟩ := coldWildcardMany_deferred_ordinary_of_run rows next (sameP.2.trans freeR)
        (by rw [sameP.1]; exact head.inside)
        ⟨sock, by rw [sameP.1, cleared.same_row rows idle]; exact read⟩ deferredP
      rw [settled_twice] at next
      refine .ordinaryDeferred head deferred (udp_deferred_row_of_run rows countR head.inside deferred)
        (.of_ready rows count ?_ cleared' settledHead sound (settledLog []))
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append, List.append_nil] using next
  | refused prepare unsent =>
    obtain ⟨clear, sound, freeR, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, next⟩⟩ :=
      coldWildcardResolving_prepare_some storage initial prepare
    · have split_ := taken.head.tracked
      rw [split_] at rel oldHead logged
      have selectedP : readyP.chosen = occ.slot := by rw [taken.sameP.2]; exact taken.head.selected
      have source : coldWildcardSource occ p = coldWildcardSource occ set.udp.udp := by
        unfold coldWildcardSource; rw [taken.sameP.1]
      obtain ⟨p', unsentP, cleared'⟩ := udp_unsent_cleared rows cleared unsent
      rw [taken.head.selected] at cleared'
      obtain ⟨_, _, _, _, _, next⟩ := coldWildcardMany_prepare_unsent_of_run storage rel taken.prepareP selectedP unsentP
      obtain ⟨sock, m, rest, met, check, pay, read, _, view, _, entry⟩ := taken.row
      have kept := ColdWildcardHeadsKept.left (before := before) (after := after) (occ := occ) (phase := phase)
        history.lookups (·.settled) fun _ => ⟨rfl, rfl⟩
      refine .wildcardRefused taken.head unsent
        (coldWildcardResolving_unsent_head_of_run rows read view entry taken.head.selected unsent)
        (.of_ready rows count ?_ cleared' (kept.lookupHead fun i some_ => ?_) (ColdWildcardLookups.set_none_sound sound _)
          (kept.logged (logged.set_none _) []))
      · change ColdWildcardManyRel _ _ _ _ _ _ _ _ _ (_ ++ [.prepareSelectSource occ (coldWildcardSource occ p), _]) at next
        rw [source] at next
        simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
          ColdWildcardEgressEvents.append, List.append_nil] using next
      · exact oldHead i ((ColdWildcardLookups.set_none_some some_).2 ▸ some_)
    · refine .ordinaryRefused head (.of_ready rows initial.1 ?_ cleared settledHead sound (settledLog [])) unsent
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append_empty] using next
  | waits ethernet ipv6 prepare waiting deferred =>
    obtain ⟨clear, sound, freeR, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, idle, next⟩⟩ :=
      coldWildcardResolving_prepare_some storage initial prepare
    · have split_ := taken.head.tracked
      rw [split_] at rel
      have selectedP : readyP.chosen = occ.slot := by rw [taken.sameP.2]; exact taken.head.selected
      have source : coldWildcardSource occ p = coldWildcardSource occ set.udp.udp := by
        unfold coldWildcardSource; rw [taken.sameP.1]
      obtain ⟨sock, _, _, _, _, _, read, nonempty, _⟩ := taken.row
      have inside := taken.inside
      rw [← taken.head.selected] at inside read
      obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run rows taken.countR inside read nonempty waiting deferred
      rw [taken.head.selected] at differs
      obtain ⟨p', aloneP, cleared'⟩ := udp_deferred_cleared rows taken.countR inside ⟨sock, read⟩ cleared alone
      obtain ⟨_, _, _, _, _, next⟩ := coldWildcardMany_prepare_deferred_of_run storage rel taken.prepareP selectedP aloneP
      have family : occ.family = .v6 := by
        obtain ⟨address, destination⟩ := ipv6
        obtain ⟨s0, prepared⟩ := taken.head.prepared
        have remote := occ.remoteOk
        rw [prepared.request] at destination
        change occ.remote = _ at destination
        cases fam : occ.family with
        | v6 => rfl
        | v4 => rw [fam] at remote; obtain ⟨_, v4, _⟩ := remote; rw [destination] at v4; cases v4
      -- The wildcard is still first on its row.
      have member : (⟨occ, 0, phase⟩ : ColdWildcardTracked).settled ∈ history.base.tracked.map (·.settled) :=
        List.mem_map_of_mem (by rw [split_]; exact List.mem_append_right _ List.mem_cons_self)
      rw [← split_] at next
      have idleP : ∀ sk, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          p'.rows occ.slot = ok (some sk) → sk.wait_v6 = .None := by
        intro sk readP
        obtain ⟨plainSock, readPlain, queued, _⟩ := differs.row
        obtain ⟨_, _, st⟩ := next
        have there := cleared'.fwd readPlain
        obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans readP))
        have head := st.body.heads _ _ taken.inside readP (by rw [ColdWildcardLookup.clear_tx]; exact queued)
        have top : coldWildcardAt (history.base.tracked.map (·.settled)) occ.slot 0 = true :=
          coldWildcardAt_iff.mpr ⟨_, member, rfl, rfl⟩
        rwa [ite_eq_left top] at head
      refine .wildcardWaits ethernet family taken.head waiting deferred alone differs
        (.of_ready rows count ?_ (cleared'.marked differs idleP) (fun i some_ => ?_) (fun i hop' failed => ?_)
          fun i hop' some_ => ?_)
      · change ColdWildcardManyRel _ _ _ _ _ _ _ _ _ (_ ++ [.prepareSelectSource occ (coldWildcardSource occ p)]) at next
        rw [source] at next
        simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
          ColdWildcardEgressEvents.append, List.append_nil] using next
      · by_cases eq : i = occ.slot
        · exact ⟨_, member, eq.symm, rfl, family⟩
        · exact settledHead i (ColdWildcardLookups.set_other (lookups := history.lookups) _ eq ▸ some_)
      · change (history.lookups.set occ.slot _) i = _ at failed
        by_cases eq : i = occ.slot
        · rw [eq, ColdWildcardLookups.set_same] at failed; cases failed
        · rw [ColdWildcardLookups.set_other _ eq] at failed; exact sound i hop' failed
      · change ((history.lookups.set occ.slot _) i).hop? = _ at some_
        by_cases eq : i = occ.slot
        · rw [eq, ColdWildcardLookups.set_same] at some_
          obtain rfl := Option.some.inj some_
          exact ⟨_, member, eq.symm, rfl, _, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
        · rw [ColdWildcardLookups.set_other _ eq] at some_
          exact settledLog _ i hop' some_
    · obtain ⟨sock, read, nonempty⟩ := head.row
      have countR : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
          _ = ok n := cleared.count.symm.trans next.choose_spec.choose_spec.body.count
      obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run rows countR head.inside read nonempty waiting deferred
      obtain ⟨p', aloneP, cleared'⟩ := udp_deferred_cleared rows countR head.inside ⟨sock, read⟩ cleared alone
      have sameP := cleared.choice
      obtain ⟨_, next⟩ := coldWildcardMany_deferred_ordinary_of_run rows next (sameP.2.trans freeR)
        (by rw [sameP.1]; exact head.inside)
        ⟨sock, by rw [sameP.1, cleared.same_row rows idle]; exact read⟩ aloneP
      rw [settled_twice] at next
      refine .ordinaryWaits ethernet ipv6 head waiting deferred alone differs
        (.of_ready rows initial.1 ?_ cleared' settledHead sound (settledLog []))
      simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
        ColdWildcardEgressEvents.append, List.append_nil] using next

/-- A step that sent nothing from the old relation, a first wait included. -/
theorem coldWildcardMany_udp_step_no_send_resolving_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {base : ColdWildcardEgressHistory} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : base.At udp c₀ facts₀ n set) :
    ColdWildcardResolvingNoSend udp c₀ facts₀ n isIp s.stack.last_now ⟨base, fun _ => .none, []⟩ set set' went :=
  (coldWildcardResolving_udp_step_no_send_of_run storage noSend step
    (coldWildcardResolving_at_none_iff.mpr initial)).1

/-- The history goes on at the returned sockets, a wildcard that waits for a
lookup included, or an ordinary packet was refused or has to wait for one. -/
theorem coldWildcardResolving_udp_step_no_send_reaches
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : ColdWildcardResolvingHistory} (noSend : went ≠ .Sent)
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' ∨
      went = .Retry ∧ ∃ i header ready,
        OrdinaryHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready s.stack.last_now
          history.base.tracked i header := by
  cases (coldWildcardResolving_udp_step_no_send_of_run storage noSend step initial).1 with
  | quiet _ at_ | wildcardFull _ at_ | wildcardDeferred _ _ _ at_ | wildcardWaits _ _ _ _ _ _ _ at_
  | wildcardRefused _ _ _ at_ | ordinaryFull _ at_ | ordinaryDeferred _ _ _ at_ => exact .inl ⟨_, _, _, at_, rfl, rfl⟩
  | ordinaryRefused head _ _ => exact .inr ⟨rfl, _, _, _, head⟩
  | ordinaryWaits _ _ head _ _ _ _ _ => exact .inr ⟨rfl, _, _, _, head⟩

#print axioms coldWildcardResolving_udp_step_no_send_of_run
#print axioms coldWildcardResolving_udp_step_no_send_reaches
#print axioms coldWildcardMany_udp_step_no_send_resolving_of_run

end StackGlue.Poll
