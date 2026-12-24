import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckQueue
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows

/-! # Native `check_sources` with any number of queued cold UDP wildcards

`coldWildcardMany_check_sources` carries `ColdWildcardManyRel` over the native
whole-table source check, from the sources it was last true at to the installed
ones. Every tracked wildcard keeps its occurrence, index and order, and its
phase is the source check the native run wrote in its entry. It covers any
`tracked` list: none, one, or many, equal occurrences in one row included, and
with or without a pending local refusal. `set_sizes` and drops are not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyCheck

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The configuration native `check_sources` leaves current: the sources and
addresses installed in `s`, with a zero IPv4 source filled from them, and the
sizes `s` already has. -/
def udpCheckedLive (s : UdpState) (a : UdpEffect.AddressLists) : UdpLiveCfg :=
  { s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a
    z4 := s.size4_max, z6 := s.size6_max }

/-- The queued entry of the tracked wildcard `t` before and after the native
check: the same index of the same row's queue, over the same octets. -/
def ColdWildcardCheckedAt (mem : memory.Memory UM U P Rows Addr) (s4 : U32) (s6 : U128)
    (s s' : UdpState) (t : ColdWildcardTracked) : Prop :=
  ∃ sock sock' es es' met met' pay m m' check check',
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows t.occ.slot = ok (some sock) ∧
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows t.occ.slot = ok (some sock') ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es' met' pay ∧
    es[t.pos]? = some m ∧ es'[t.pos]? = some m' ∧
    t.phase.queuedCheck = some check ∧ (t.rechecked s4 s6).phase.queuedCheck = some check' ∧
    ColdWildcardEntryMatch t.occ check pay.val m ∧ ColdWildcardEntryMatch t.occ check' pay.val m' ∧
    m' = { m with entry := .Outbound t.occ.srcPort check' 0#u8 t.occ.hop t.occ.df }

/-- Frame for a step that checks every row's sources and installs `v4`, `v6` and
`ad`: the new configuration differs from `c` in those three alone, and the other
fields come from `b`. -/
theorem ColdWildcardManyBody.checked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg}
    {s o s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {a : UdpEffect.AddressLists}
    (installed : o = { s with source4 := o.source4, source6 := o.source6, addresses := o.addresses })
    (b : ColdWildcardManyBody mem c o q ups n tagged tracked refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (hOk : CfgOk { c with s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a })
    (table : UdpTableChecked mem a s s') :
    ColdWildcardManyBody mem
      { c with s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a } s' q ups n tagged
      (tracked.map (·.rechecked (UdpEffect.source4Of s.source4 a) s.source6)) refusal := by
  have hRows : o.rows = s.rows := by rw [installed]
  have hErr : o.send_error = s.send_error := by rw [installed]
  have hErrAt : o.send_error_at = s.send_error_at := by rw [installed]
  have fwd := table.row
  have back := fun {i sock'} => table.back law (i := i) (sock' := sock')
  have live : ∀ {i}, (∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row o.rows i =
      ok (some sock)) →
      ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) := by
    rintro i ⟨sock, hRow⟩
    obtain ⟨sock', _, hRow', _⟩ := fwd i sock (hRows ▸ hRow)
    exact ⟨sock', hRow'⟩
  have hCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s'.rows = ok n :=
    table.count.trans (hRows ▸ b.count)
  have bootAt : BootOk mem c s'.rows q.udp.host.bootstrap n :=
    boot_congr (hRows ▸ b.boot) rfl
      (fun i sock _ hRow => let ⟨sock', _, hRow', hc⟩ := fwd i sock hRow; ⟨sock', hRow', hc.same⟩)
      (fun i sock' _ hRow => let ⟨sock, hRow0, hc⟩ := back hRow; ⟨sock, hRow0, hc.same⟩)
  have fields := table.fields
  refine
    { b with
      config := ?_
      bootstrapMode := ?_
      ephemeral := ?_
      count := hCount
      slots := (udpSlotCount_replace _ b.count hCount fun i _ =>
        ⟨fun ⟨sock', hRow⟩ => let ⟨sock, hRow0, _⟩ := back hRow; ⟨sock, hRows.symm ▸ hRow0⟩, live⟩).trans b.slots
      ports := fun p => ?_
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := ?_
      boot := ⟨bootAt.mode, fun p => (bootAt.ports p).trans
        ⟨fun ⟨i, sock, h, e⟩ => ⟨i, sock, ⟨h.lt, h.row, h.bound, h.acquiring, h.boot⟩, e⟩,
         fun ⟨i, sock, h, e⟩ => ⟨i, sock, ⟨h.lt, h.row, h.bound, h.acquiring, h.boot⟩, e⟩⟩,
        bootAt.acquiring⟩
      ordered := ?_
      queuedPhase := fun t ht => ?_
      present := fun t ht => ?_
      heads := fun i sock' hi hRow hLen => ?_
      emptyRow := fun i hi hRow => b.emptyRow i hi (hRows.symm ▸ table.back_empty law hRow)
      fifo := fun i sock' hi hRow => ?_
      tailsReady := fun i p hp => b.tailsReady i p (by rwa [coldWildcardAt_rechecked] at hp)
      tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
      emptyReady := fun i sock' hi hRow hLen => ?_ }
  · rw [fields]
    have old := b.config
    rw [installed] at old
    exact ⟨rfl, rfl, old.size4_max, old.size6_max, reads, hOk⟩
  · rw [fields]; have old := b.bootstrapMode; rw [installed] at old; exact old
  · rw [fields]; have old := b.ephemeral; rw [installed] at old; exact old
  · rw [b.ports p, hRows]
    constructor
    · rintro ⟨i, sock, h, rfl⟩
      obtain ⟨sock', _, hRow', hc⟩ := fwd i sock h.row
      exact ⟨i, sock', ⟨h.lt, hRow', by rw [hc.same.port]; exact h.bound⟩, hc.same.portOfSock.symm⟩
    · rintro ⟨i, sock', h, rfl⟩
      obtain ⟨sock, hRow, hc⟩ := back h.row
      exact ⟨i, sock, ⟨h.lt, hRow, by rw [← hc.same.port]; exact h.bound⟩, hc.same.portOfSock⟩
  · obtain ⟨oi, hOi, ci⟩ := back hRi
    obtain ⟨oj, hOj, cj⟩ := back hRj
    rw [ci.same.portOfSock, cj.same.portOfSock]
    exact b.apart i j oi oj hi hj (hRows.symm ▸ hOi) (hRows.symm ▸ hOj)
      (by rwa [← ci.same.port]) (by rwa [← cj.same.port]) hNe
  · have old := b.report
    cases refusal with
    | none =>
      change _ = match s'.send_error with | none => [] | some f => [ipSendRefusalOf f]
      rw [fields]; change _ = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
      rw [← hErr]; exact old
    | some r =>
      obtain ⟨err, errAt, errors, lt, rowLive⟩ := old
      exact ⟨by rw [fields]; exact hErr ▸ err, by rw [fields]; exact hErrAt ▸ errAt, errors, lt, live rowLive⟩
  · exact List.pairwise_map.mpr b.ordered
  · obtain ⟨t0, _, rfl⟩ := List.mem_map.mp ht
    exact t0.rechecked_queuedPhase
      { c with s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a } _ _
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact ⟨(b.present t0 ht0).1, live (b.present t0 ht0).2⟩
  · obtain ⟨sock, hRow0, hc⟩ := back hRow
    have hWait : sock'.wait_v6 = sock.wait_v6 := by rw [hc.fields]
    have hTx : sock'.tx.len = sock.tx.len := by rw [hc.fields]
    rw [coldWildcardAt_rechecked, hWait]
    exact b.heads i sock hi (hRows.symm ▸ hRow0) (hTx ▸ hLen)
  · obtain ⟨sock, hRow0, hc⟩ := back hRow
    obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi (hRows.symm ▸ hRow0)
    obtain ⟨es', met', view', checked⟩ := hc.entries es met pay tx.view
    refine ⟨?_, ?_, es', met', pay, .recheck (c := c) hOk rfl rfl tx view' checked⟩
    · rw [hc.same.port, hc.same.portOfSock]; exact handle
    · obtain ⟨er, mr, pr, rx⟩ := RxQueue.socket rx (by rw [hc.fields]) hc.same.port hc.same.address
        hc.same.remote
      exact ⟨er, mr, pr, rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩
  · obtain ⟨sock, hRow0, hc⟩ := back hRow
    have hWait : sock'.wait_v6 = sock.wait_v6 := by rw [hc.fields]
    have hTx : sock'.tx.len = sock.tx.len := by rw [hc.fields]
    rw [hWait]; exact b.emptyReady i sock hi (hRows.symm ▸ hRow0) (hTx ▸ hLen)

/-- The run, the pull history and the table after a source check that read `table`.
`old4`, `old6` and `oldAddrs` are the sources the body was last true at; `s` holds
the installed ones. -/
theorem ColdWildcardManyBody.refreshed {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {a : UdpEffect.AddressLists}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live)
      { s with source4 := old4, source6 := old6, addresses := oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged tracked refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive s a))))
    (table : UdpTableChecked mem a s s') :
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [.refresh (udpCheckedLive s a)]) { q with live := some (udpCheckedLive s a) } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh (udpCheckedLive s a)]) h ∧
    ColdWildcardManyBody mem (cfgWithLive c₀ (some (udpCheckedLive s a))) s' q.res
      (ups (projectUdpHistory h)) n tagged
      (tracked.map (·.rechecked (udpCheckedLive s a).s4 (udpCheckedLive s a).s6)) refusal := by
  obtain ⟨run', kept'⟩ := retainedUdpForm_refresh_step (udpCheckedLive s a) run kept
  have hCfg : cfgWithLive c₀ (some (udpCheckedLive s a)) = { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a } := by
    have z4 : s.size4_max = (cfgWithLive c₀ q.live).z4 := body.config.size4_max
    have z6 : s.size6_max = (cfgWithLive c₀ q.live).z6 := body.config.size6_max
    cases hLive : q.live <;> rw [hLive] at z4 z6 <;>
      simp only [cfgWithLive] at z4 z6 ⊢ <;> simp only [udpCheckedLive, z4, z6]
  refine ⟨run', kept', ?_⟩
  rw [hCfg]
  exact body.checked law rfl reads (hCfg ▸ installedOk) table

/-- Native `check_sources` on a table with any number of tracked wildcards, with
the retained run and its tagged packets named. `old4`, `old6` and `oldAddrs` are
the sources the relation was last true at; `s` holds the installed ones. -/
theorem ColdWildcardManyTableState.check_sources {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {a : UdpEffect.AddressLists}
    (st : ColdWildcardManyTableState mem c₀ facts₀ n
      { s with source4 := old4, source6 := old6, addresses := oldAddrs }
      l h q tagged tracked refusal wcLog)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive s a))))
    (run : Udp.check_sources mem s = ok s') :
    ColdWildcardManyTableState mem c₀ facts₀ n s' (l ++ [.refresh (udpCheckedLive s a)]) h
      { q with live := some (udpCheckedLive s a) } tagged
      (tracked.map (·.rechecked (udpCheckedLive s a).s4 (udpCheckedLive s a).s6)) refusal wcLog := by
  obtain ⟨run', kept', body⟩ := st.body.refreshed storage.rows st.run st.kept reads installedOk
    (udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads run)
  exact ⟨run', kept', body, st.slotSound⟩

/-- Native `Udp::check_sources` after the host's addresses were installed, with
any number of queued cold wildcards. The returned table is in the many-wildcard
relation at the installed configuration: every wildcard keeps its occurrence and
its index, in the same order, and its phase is the check the native run wrote.
The pull history, the wildcard log and the pending local refusal stay, and the
retained run records the one `refresh`. The native readback of the table and of
each tracked entry comes with it. -/
theorem coldWildcardMany_check_sources {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {a : UdpEffect.AddressLists}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n
      { s with source4 := old4, source6 := old6, addresses := oldAddrs } l h tracked refusal wcLog)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive s a))))
    (run : Udp.check_sources mem s = ok s') :
    ColdWildcardManyRel mem c₀ facts₀ n s' (l ++ [.refresh (udpCheckedLive s a)]) h
      (tracked.map (·.rechecked (udpCheckedLive s a).s4 (udpCheckedLive s a).s6)) refusal wcLog ∧
    UdpTableChecked mem a s s' ∧
    ∀ t ∈ tracked,
      ColdWildcardCheckedAt mem (udpCheckedLive s a).s4 (udpCheckedLive s a).s6 s s' t := by
  obtain ⟨q, tagged, st⟩ := rel
  have table := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads run
  refine ⟨⟨_, tagged, st.check_sources storage reads installedOk run⟩, table, fun t ht => ?_⟩
  obtain ⟨lt, sock, hRow⟩ := st.body.present t ht
  obtain ⟨sock', _, hRow', hc⟩ := table.row _ sock hRow
  obtain ⟨_, _, es, met, pay, tx⟩ := st.body.fifo _ sock lt hRow
  obtain ⟨es', met', view', checked⟩ := hc.entries es met pay tx.view
  obtain ⟨m, m', check, check', entry⟩ := tx.rechecked_entry checked ht rfl
  exact ⟨sock, sock', es, es', met, met', pay, m, m', check, check', hRow, hRow', tx.view, view', entry⟩

/-- With nothing tracked it is the ordinary retained relation, before and after. -/
theorem coldWildcardMany_check_sources_none {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {a : UdpEffect.AddressLists}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n
      { s with source4 := old4, source6 := old6, addresses := oldAddrs } l h)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive s a))))
    (run : Udp.check_sources mem s = ok s') :
    RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ [.refresh (udpCheckedLive s a)]) h :=
  coldWildcardMany_nil_iff.mp (coldWildcardMany_check_sources storage
    (coldWildcardMany_nil_iff (wcLog := []).mpr rel) reads installedOk run).1

/-- The same wildcard queued twice in one row, at `p` and at `p'`: both entries
are there after the check, each at its own index, and both have the same
phase, whatever their checks were. -/
theorem coldWildcardMany_check_sources_repeated {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {p p' : Nat} {phase phase' : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {a : UdpEffect.AddressLists}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n
      { s with source4 := old4, source6 := old6, addresses := oldAddrs } l h
      [⟨occ, p, phase⟩, ⟨occ, p', phase'⟩] refusal wcLog)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive s a))))
    (run : Udp.check_sources mem s = ok s') :
    let after : ColdWildcardPhase :=
      if coldWildcardFallbackOk occ.family (udpCheckedLive s a).s4 (udpCheckedLive s a).s6
      then .syncedHeld else .unchecked
    p < p' ∧ ColdWildcardManyRel mem c₀ facts₀ n s' (l ++ [.refresh (udpCheckedLive s a)]) h
      [⟨occ, p, after⟩, ⟨occ, p', after⟩] refusal wcLog := by
  refine ⟨?_, (coldWildcardMany_check_sources storage rel reads installedOk run).1⟩
  obtain ⟨_, _, st⟩ := rel
  exact (List.pairwise_cons.mp st.body.ordered).1 _ (List.mem_singleton.mpr rfl) rfl

end ColdWildcardManyCheck

#print axioms ColdWildcardManyBody.checked
#print axioms ColdWildcardManyBody.refreshed
#print axioms ColdWildcardManyTableState.check_sources
#print axioms coldWildcardMany_check_sources
#print axioms coldWildcardMany_check_sources_none
#print axioms coldWildcardMany_check_sources_repeated

end StackGlue.Poll
