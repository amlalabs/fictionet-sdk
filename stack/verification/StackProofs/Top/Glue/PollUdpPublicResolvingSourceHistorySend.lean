import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryAppend
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEnds
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationAppend

/-! # Every accepted public `send_slice`, at every stage

The case is read off the returned call: native `ends_of` gives the source and its
check, and the state says what a check of `.Held` means of the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- A row written back with another transmit queue keeps its own checks. -/
private theorem checks_written {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {u u' : Udp UM U P Rows Addr}
    {slot : Usize} {row : Socket U P} {tx' : Queue U P} (checks : UdpTableChecksTrue mem c u)
    (w : UdpSendRowWritten mem u u' slot row { row with tx := tx' }) : UdpTableChecksTrue mem c u' := by
  intro i sock read
  by_cases here : i = slot
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans read))
    exact checks _ row w.read
  · exact checks i sock ((w.other i here).symm.trans read)

/-- The history after an entry outside the ordinary run was pushed last on its
row. -/
theorem PublicSourceHistory.entry_appended {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Sockets}
    {us' : UdpSocks} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {e : PublicSourceEntry}
    {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta} {met met' : Slice Meta}
    {pay pay' : Slice U8} {waited : List Meta} {s : PublicUdpSend} {event : PublicSourceEvent}
    (logged : PublicSourceLookupsLogged history.entries history.lookups history.log.lookups)
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n set.udp.udp history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (slotLt : e.slot.val < n.val)
    (w : UdpSendRowWritten (udpMemOf udp) set.udp.udp us'.udp e.slot row { row with tx := tx' })
    (p : UdpSendPushed (udpMemOf udp) row.tx tx' es waited met met' pay pay' m) (last : e.pos = es.length)
    (phase : e.QueuedPhase (cfgWithLive c₀ q.live) set.udp.udp.chosen set.udp.udp.send_error)
    (entry : e.Match pay'.val m) :
    (history.next [] [.send s, .source event] (history.entries ++ [e]) history.refusal history.lookups).OnRows
      udp c₀ facts₀ n { set with udp := us' } := by
  have model : PublicUdpLog.model (history.log ++ [.send s, .source event]) = history.log.model := by
    rw [PublicUdpLog.model_append]; exact List.append_nil _
  have lookups : PublicUdpLog.lookups (history.log ++ [.send s, .source event]) = history.log.lookups := by
    rw [PublicUdpLog.lookups_append]; exact List.append_nil _
  have error : us'.udp.send_error = set.udp.udp.send_error := by rw [w.fields]
  refine ⟨?_, q, tagged, ?_⟩
  · change PublicSourceLookupsLogged _ history.lookups (PublicUdpLog.lookups (history.log ++ _))
    rw [lookups]
    intro i hop some_
    obtain ⟨o, ho, rest⟩ := logged i hop some_
    exact ⟨o, List.mem_append_left _ ho, rest⟩
  · change PublicSourceState _ c₀ facts₀ n us'.udp (history.ordinary ++ []) (PublicUdpLog.model (history.log ++ _))
      q tagged _
      history.lookups history.refusal
    rw [model, List.append_nil]
    exact ⟨st.run, st.kept, st.body.append_entry slotLt w p last phase entry, fun free => st.slotSound (error.symm.trans free),
      fun free => st.lookupSound (error.symm.trans free), checks_written st.checks w⟩

/-- The history after an ordinary packet was pushed last on row `slot`. -/
theorem PublicSourceHistory.ready_appended {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n slot : Usize} {history : PublicSourceHistory} {set : Sockets}
    {us' : UdpSocks} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta} {met met' : Slice Meta}
    {pay pay' : Slice U8} {waited : List Meta} {s : PublicUdpSend}
    (logged : PublicSourceLookupsLogged history.entries history.lookups history.log.lookups)
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n set.udp.udp history.ordinary history.log.model q tagged
      history.entries history.lookups history.refusal)
    (slotLt : slot.val < n.val)
    (w : UdpSendRowWritten (udpMemOf udp) set.udp.udp us'.udp slot row { row with tx := tx' })
    (p : UdpSendPushed (udpMemOf udp) row.tx tx' es waited met met' pay pay' m)
    (sent : RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay'.val m s.packet)
    (other : ¬ IsBootstrapMeta m)
    (allowed : ∃ out, Udp.Host.SendAllowed ((effectiveConfigFacts facts₀ c₀ q.live).sendFacts
      q.res.udp.host.ports q.res.udp.host.bootstrap s.packet.request) s.packet.request
        (.sent out s.packet.reportedSource)) :
    (history.next [nativeReadyTake facts₀ c₀ q s.packet]
        (.send s :: (publicUdpReadySendItems s.packet).map .model) history.entries history.refusal
        history.lookups).OnRows udp c₀ facts₀ n { set with udp := us' } := by
  have model : PublicUdpLog.model (history.log ++ (.send s :: (publicUdpReadySendItems s.packet).map .model)) =
      history.log.model ++ publicUdpReadySendItems s.packet := PublicUdpLog.model_append _ _
  have lookups : PublicUdpLog.lookups (history.log ++ (.send s :: (publicUdpReadySendItems s.packet).map .model)) =
      history.log.lookups := by rw [PublicUdpLog.lookups_append]; exact List.append_nil _
  have error : us'.udp.send_error = set.udp.udp.send_error := by rw [w.fields]
  have step := nativeReadyTake_step st.body.agrees (packet := s.packet) rfl rfl allowed
  have ports : publicUdpPortHistory (history.log.model ++ publicUdpReadySendItems s.packet) =
      publicUdpPortHistory history.log.model := by
    rw [publicUdpPortHistory_eq, publicUdpPortHistory_eq, publicUdpLayerItems_append]
    exact congrArg (fun h => ups (projectUdpHistory h)) (List.append_nil _)
  refine ⟨?_, { q with res := udpRunTaken q.res s.packet }, tagged ++ [(slot, s.packet)], ?_⟩
  · change PublicSourceLookupsLogged _ history.lookups (PublicUdpLog.lookups (history.log ++ _))
    rw [lookups]; exact logged
  · change PublicSourceState _ c₀ facts₀ n us'.udp (history.ordinary ++ _) (PublicUdpLog.model (history.log ++ _)) _ _ _
      history.lookups history.refusal
    rw [model]
    refine ⟨st.run.snoc step, st.kept.ready_send st.run step,
      by rw [ports]; exact st.body.append_ready slotLt w p sent rfl other,
      fun free none_ x hx => ?_, fun free => st.lookupSound (error.symm.trans free), checks_written st.checks w⟩
    rcases List.mem_append.mp hx with old | new
    · exact st.slotSound (error.symm.trans free) none_ x old
    · obtain rfl := List.mem_singleton.mp new; rfl

/-- Every successful public `send_slice`, at every stage, on a table with any number
of its rows in use. `sc = .Unspecified` is
the send from 0.0.0.0 under the bootstrap permission, left as its native facts. -/
theorem publicSource_send_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (table : UdpSocketTableInv udp set.udp) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Ok (), us')) :
    ∃ slot row entry loc sc tx' es met at' waited met', ∃ pay pay' : Slice U8,
      UdpReadySendInput udp set.udp st handle data to_ slot row entry loc sc ∧
      UdpReadySendWriteback udp set.udp us' data to_ slot row entry loc sc tx' ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx'
        (waited ++ [udpReadySendMeta row to_ entry loc sc data at']) met' pay' ∧
      (waited.map (waitingOf pay'.val) = es.map (waitingOf pay.val)) ∧
      octetsOf pay'.val (udpReadySendMeta row to_ entry loc sc data at') = data.val ∧
      (∀ e ∈ history.entries, e.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      (∀ e ∈ history.entries, e.slot = slot → e.pos < es.length) ∧
      ((sc = .Unspecified ∧ row.bootstrap = .Acquiring ∧ to_.local = some loc ∧
          loc = coldWildcardZeroAddr .v4) ∨
        ∃ c after, c.s4 = set.udp.udp.source4 ∧ c.s6 = set.udp.udp.source6 ∧ c.z4 = set.udp.udp.size4_max ∧
          c.z6 = set.udp.udp.size6_max ∧
          UdpEffect.ReadsAs (udpMemOf udp).AddressListInst set.udp.udp.addresses c.addrs ∧
          PublicSendStep facts₀ c₀ c (Slice.len data) history
            (publicUdpSendOf slot row entry to_ data loc sc) es.length after ∧
          after.OnRows udp c₀ facts₀ n { set with udp := us' }) := by
  have rowsOk := udpRowsOkOfLawful storage.rows
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨slot, row, entry, loc, sc, input⟩ := udpReadySendInput_of_send_slice storage entriesLaw ran
  obtain ⟨tx', wrote⟩ := udpSockets_send_slice_ready_writeback storage entriesLaw table tag input ran
  have slotLt : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (input.rowAt.symm.trans (rowsOk.past _ _ _ st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo slot row slotLt input.rowAt).tx
  obtain ⟨taken, tx₁, outRan, out⟩ := UdpLayerTop.push_joins _ _ _ _ (Lawful.of_chain storage.metas)
    (Lawful.of_chain storage.payload) queue.view loc to_.remote.address to_.remote.port
    (.Outbound row.port sc 0#u8 entry.hop_limit entry.df_mode) data
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (outRan.symm.trans wrote.push))
  obtain ⟨at', waited, met', pay', queued⟩ := out.joined rfl
  have w : UdpSendRowWritten (udpMemOf udp) set.udp.udp us'.udp slot row { row with tx := tx₁ } :=
    ⟨wrote.udpFrame, wrote.rowCount, input.rowAt, wrote.rowAt, wrote.rowOther, rfl, rfl, rfl, rfl, rfl⟩
  have p : UdpSendPushed (udpMemOf udp) row.tx tx₁ es waited met met' pay pay'
      (udpReadySendMeta row to_ entry loc sc data at') := ⟨queue.view, queued.view, queued.pay_len, queued.older, queued.packed⟩
  obtain ⟨ahead, earlier⟩ := st.body.kept_ahead w p
  have ends := udpSendEnds_of_run (st.checks slot row input.rowAt) input.source
  refine ⟨slot, row, entry, loc, sc, tx₁, es, met, at', waited, met', pay, pay', input, wrote, queue.view, queued.view,
    queued.older, queued.newest, ahead, earlier, ?_⟩
  rcases ends.check with ⟨boot, acquiring, asked, zero⟩ | true_
  · exact .inl ⟨boot, acquiring, asked, zero⟩
  have cfg := st.body.config
  suffices h : ∃ after, PublicSendStep facts₀ c₀ (cfgWithLive c₀ q.live) (Slice.len data) history
      (publicUdpSendOf slot row entry to_ data loc sc) es.length after ∧
      after.OnRows udp c₀ facts₀ n { set with udp := us' } by
    obtain ⟨after, step, at_⟩ := h
    exact .inr ⟨_, after, cfg.source4.symm, cfg.source6.symm, cfg.size4_max.symm, cfg.size6_max.symm,
      cfg.addresses, step, at_⟩
  cases zero : (toAddress loc).zero with
  | true =>
    -- A wildcard, unchecked or already held.
    obtain ⟨family, rfl, matches_⟩ : ∃ family, loc = coldWildcardZeroAddr family ∧
        coldWildcardFamilyMatches family to_.remote.address := by
      rcases zero_address_wildcard zero with ⟨o, isV4, eq⟩ | ⟨o, isV6, eq⟩ <;>
        rcases ends.nonzero with ⟨o', same_, m⟩ | ⟨o', same_, m⟩
      · exact ⟨_, eq, m⟩
      · rw [isV4] at same_; cases same_
      · rw [isV6] at same_; cases same_
      · exact ⟨_, eq, m⟩
    let occ : ColdWildcardOccurrence :=
      { slot := slot, family := family, srcPort := row.port, dstPort := to_.remote.port
        remote := to_.remote.address, hop := entry.hop_limit, df := entry.df_mode, payload := data.val
        remoteOk := matches_, srcPortNz := ends.srcPort, dstPortNz := ends.dstPort }
    have sends : occ.Sends (publicUdpSendOf slot row entry to_ data (coldWildcardZeroAddr family) sc) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rcases true_ with rfl | ⟨rfl, _⟩ <;> exact fun no => nomatch no⟩
    have entry_ : ColdWildcardEntryMatch occ sc pay'.val
        (udpReadySendMeta row to_ entry (coldWildcardZeroAddr family) sc data at') :=
      ⟨rfl, rfl, rfl, rfl, queued.newest, by simp [udpReadySendMeta, UdpBuild.queueMeta, occ]⟩
    rcases true_ with rfl | ⟨rfl, held⟩
    · exact ⟨_, .wildcard occ sends rfl,
        PublicSourceHistory.entry_appended (e := .wildcard ⟨occ, es.length, .unchecked⟩)
        logged st slotLt w p rfl trivial ⟨_, rfl, entry_⟩⟩
    · have fallback : coldWildcardFallbackOk family (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6 = true := by
        rw [coldWildcard_checkOf_eq] at held
        by_contra no
        simp [no] at held
      exact ⟨_, .wildcardHeld occ sends rfl fallback,
        PublicSourceHistory.entry_appended (e := .wildcard ⟨occ, es.length, .syncedHeld⟩)
          logged st slotLt w p rfl fallback ⟨_, rfl, entry_⟩⟩
  | false =>
    let occ : ExplicitUdpOccurrence :=
      ⟨slot, loc, to_.remote.address, row.port, to_.remote.port, entry.hop_limit, entry.df_mode, data.val, zero,
        ends.family, ends.srcPort, ends.dstPort⟩
    have sends : occ.Sends (publicUdpSendOf slot row entry to_ data loc sc) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rcases true_ with rfl | ⟨rfl, _⟩ <;> exact fun no => nomatch no⟩
    have entry_ : ExplicitUdpEntry occ sc pay'.val (udpReadySendMeta row to_ entry loc sc data at') :=
      ⟨rfl, rfl, rfl, rfl, queued.newest, by simp [udpReadySendMeta, UdpBuild.queueMeta, occ]⟩
    rcases true_ with rfl | ⟨rfl, held⟩
    · exact ⟨_, .named occ sends (.inl rfl),
        PublicSourceHistory.entry_appended (e := .named ⟨occ, es.length, .Unchecked⟩)
        logged st slotLt w p rfl trivial entry_⟩
    have host := (checkOf_held_iff_mem_hostAddressesOf cfg.cfg_ok zero).mp held
    obtain ⟨fits, size, _⟩ := fits_family_ok to_.remote.address (Slice.len data) (cfgWithLive c₀ q.live).z4
      (cfgWithLive c₀ q.live).z6
    cases fits with
    | false =>
      exact ⟨_, .named occ sends (.inr ⟨rfl, size⟩),
        PublicSourceHistory.entry_appended (e := .named ⟨occ, es.length, .Held⟩)
        logged st slotLt w p rfl host entry_⟩
    | true =>
      let s := publicUdpSendOf slot row entry to_ data loc .Held
      have source : s.request.source = some (toAddress loc) := by
        simp [s, PublicUdpSend.request, publicUdpSendOf, zero]
      have req : ExplicitUdpRequest occ s.packet :=
        ⟨source, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
      have sent := entry_.retainedSendOf q.res.udp.host.ports q.res.udp.host.bootstrap cfg.cfg_ok host req size
      obtain ⟨_, allowed⟩ := sent.current_ordinary_acceptance zero host
        (by simp only [Udp.Host.sendSource, req.source]; rfl) ((entry_.fits_iff _ _ req).mp size)
      rw [← effectiveConfigFacts_sendFacts q.live sendFacts] at allowed
      exact ⟨_, .ordinary q rfl rfl zero host size,
        PublicSourceHistory.ready_appended logged st slotLt w p sent (entry_.not_bootstrap (.inr (.inl rfl))) allowed⟩

/-- The same with every row in use. `sc = .Unspecified` is
the send from 0.0.0.0 under the bootstrap permission, left as its native facts. -/
theorem publicSource_send_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    {data : Slice U8} {to_ : sockets.udp.UdpTo}
    (initial : history.At udp c₀ facts₀ n set)
    (table : UdpSocketTableInv udp set.udp) (tag : handle.tag ≠ 0#u64)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp set.udp st handle data to_ = ok (.Ok (), us')) :
    ∃ slot row entry loc sc tx' es met at' waited met', ∃ pay pay' : Slice U8,
      UdpReadySendInput udp set.udp st handle data to_ slot row entry loc sc ∧
      UdpReadySendWriteback udp set.udp us' data to_ slot row entry loc sc tx' ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
      View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst tx'
        (waited ++ [udpReadySendMeta row to_ entry loc sc data at']) met' pay' ∧
      (waited.map (waitingOf pay'.val) = es.map (waitingOf pay.val)) ∧
      octetsOf pay'.val (udpReadySendMeta row to_ entry loc sc data at') = data.val ∧
      (∀ e ∈ history.entries, e.KeptAhead (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
      (∀ e ∈ history.entries, e.slot = slot → e.pos < es.length) ∧
      ((sc = .Unspecified ∧ row.bootstrap = .Acquiring ∧ to_.local = some loc ∧
          loc = coldWildcardZeroAddr .v4) ∨
        ∃ c after, c.s4 = set.udp.udp.source4 ∧ c.s6 = set.udp.udp.source6 ∧ c.z4 = set.udp.udp.size4_max ∧
          c.z6 = set.udp.udp.size6_max ∧
          UdpEffect.ReadsAs (udpMemOf udp).AddressListInst set.udp.udp.addresses c.addrs ∧
          PublicSendStep facts₀ c₀ c (Slice.len data) history
            (publicUdpSendOf slot row entry to_ data loc sc) es.length after ∧
          after.At udp c₀ facts₀ n { set with udp := us' }) := by
  obtain ⟨count, rows⟩ := initial
  obtain ⟨slot, row, entry, loc, sc, tx', es, met, at', waited, met', pay, pay', input, wrote, view, view', keeps, reads,
    ahead, earlier, which⟩ := publicSource_send_on_rows storage entriesLaw sendFacts rows table tag ran
  refine ⟨slot, row, entry, loc, sc, tx', es, met, at', waited, met', pay, pay', input, wrote, view, view', keeps, reads,
    ahead, earlier, which.imp id ?_⟩
  rintro ⟨c, after, s4, s6, z4, z6, reads, step, onRows⟩
  exact ⟨c, after, s4, s6, z4, z6, reads, step, wrote.socketCount.trans count, onRows⟩

#print axioms publicSource_send_on_rows
#print axioms publicSource_send_of_run

end StackGlue.Poll
