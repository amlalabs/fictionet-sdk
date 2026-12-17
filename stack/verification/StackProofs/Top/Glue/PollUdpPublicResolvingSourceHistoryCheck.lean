import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheckQueue
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheck

/-! # A native source check with every public SEND queued

`Udp::check_sources` reads each queued source again. Every entry keeps its
occurrence and its index. A wildcard is held when the host has a source of its
family. A datagram from a named source is held when the host has that source,
stays unchecked when no check ever held it, and is withdrawn when one did. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Check

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- A row's own checks after the native check are true at what it checked. -/
theorem socketCheckSource_checks {mem : memory.Memory UM U P Rows Addr} {sock sock' : Socket U P} {s4 : U32}
    {s6 : U128} {ad : Addr} {c : Cfg} (reads : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs)
    (allowed : sock.bootstrap = .Acquiring → c.boot = .Acquiring) (s4_ : s4 = c.s4) (s6_ : s6 = c.s6) (run : socketCheckSource mem sock s4 s6 ad = ok sock') :
    UdpRowChecksTrue c sock' := by
  subst s4_ s6_
  have true_ : ∀ l, UdpRowCheckTrue c l (UdpEffect.checkOf c.s4 c.s6 c.addrs l) := by
    intro l
    cases h : UdpEffect.checkHeld c.s4 c.s6 c.addrs l with
    | true => exact .inr ⟨by simp [UdpEffect.checkOf, h], by simp [UdpEffect.checkOf, h]⟩
    | false => exact .inl (by simp [UdpEffect.checkOf, h])
  unfold socketCheckSource Socket.check_source at run
  cases ha : sock.address with
  | none =>
    simp only [ha, UdpEffect.check_eq reads, bind_ok, Std.uncurry_apply_pair] at run
    obtain ⟨q', _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨allowed, true_ _, true_ _⟩
  | some addr =>
    cases addr <;>
      (simp only [ha, UdpEffect.check_eq reads, bind_ok, Std.uncurry_apply_pair] at run
       obtain ⟨q', _, run⟩ := Library.bind_ok_inv run
       obtain rfl := Library.ok_inj run)
    · exact ⟨allowed, true_ _, rfl⟩
    · exact ⟨allowed, rfl, true_ _⟩

theorem PublicSourceBody.checked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg}
    {s o s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {a : UdpEffect.AddressLists}
    (installed : o = { s with source4 := o.source4, source6 := o.source6, addresses := o.addresses })
    (b : PublicSourceBody mem c o q ups n tagged entries lookups refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (hOk : CfgOk { c with s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a })
    (table : UdpTableChecked mem a s s') :
    PublicSourceBody mem
      { c with s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a } s' q ups n tagged
      (entries.map (·.rechecked (UdpEffect.source4Of s.source4 a) s.source6 a)) lookups refusal := by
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
      tailsReady := fun i p hp => b.tailsReady i p (by rwa [publicSourceAt_rechecked] at hp)
      tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
      emptyReady := fun i sock' hi hRow hLen => ?_
      lookupHead := fun i some_ => by
        obtain ⟨e, he, at_, pos, v6⟩ := b.lookupHead i some_
        exact ⟨_, List.mem_map_of_mem he, by simpa using at_, by simpa using pos, by simpa using v6⟩ }
  · rw [fields]
    have old := b.config
    rw [installed] at old
    exact ⟨rfl, rfl, old.size4_max, old.size6_max, reads, old.send_error, hOk⟩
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
  · exact List.pairwise_map.mpr (by simpa using b.ordered)
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact t0.rechecked_phase (c := c)
      (c' := { c with s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a }) hOk rfl (b.queuedPhase t0 ht0)
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    rw [PublicSourceEntry.rechecked_slot]; exact ⟨(b.present t0 ht0).1, live (b.present t0 ht0).2⟩
  · obtain ⟨sock, hRow0, hc⟩ := back hRow
    have hWait : sock'.wait_v6 = sock.wait_v6 := by rw [hc.fields]
    have hTx : sock'.tx.len = sock.tx.len := by rw [hc.fields]
    rw [publicSourceAt_rechecked, hWait]
    exact b.heads i sock hi (hRows.symm ▸ hRow0) (hTx ▸ hLen)
  · obtain ⟨sock, hRow0, hc⟩ := back hRow
    obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi (hRows.symm ▸ hRow0)
    obtain ⟨es', met', view', checked⟩ := hc.entries es met pay tx.view
    refine ⟨?_, ?_, es', met', pay, .recheck (c := c) hOk rfl rfl b.queuedPhase tx view' checked⟩
    · rw [hc.same.port, hc.same.portOfSock]; exact handle
    · obtain ⟨er, mr, pr, rx⟩ := RxQueue.socket rx (by rw [hc.fields]) hc.same.port hc.same.address
        hc.same.remote
      exact ⟨er, mr, pr, rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩
  · obtain ⟨sock, hRow0, hc⟩ := back hRow
    have hWait : sock'.wait_v6 = sock.wait_v6 := by rw [hc.fields]
    have hTx : sock'.tx.len = sock.tx.len := by rw [hc.fields]
    rw [hWait]; exact b.emptyReady i sock hi (hRows.symm ▸ hRow0) (hTx ▸ hLen)

/-- `old4`, `old6` and `oldAddrs` are the sources the state was last true at; `s`
holds the installed ones. The row checks are true at the installed ones. -/
theorem PublicSourceState.check_sources {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {a : UdpEffect.AddressLists}
    (st : PublicSourceState mem c₀ facts₀ n { s with source4 := old4, source6 := old6, addresses := oldAddrs }
      l h q tagged entries lookups refusal)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive s a))))
    (run : Udp.check_sources mem s = ok s') :
    PublicSourceState mem c₀ facts₀ n s' (l ++ [.refresh (udpCheckedLive s a)]) h
      { q with live := some (udpCheckedLive s a) } tagged
      (entries.map (·.rechecked (udpCheckedLive s a).s4 (udpCheckedLive s a).s6 a)) lookups refusal := by
  have run' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.refresh (udpCheckedLive s a)) _ from rfl)
  have hCfg : cfgWithLive c₀ (some (udpCheckedLive s a)) = { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a } := by
    have z4 : s.size4_max = (cfgWithLive c₀ q.live).z4 := st.body.config.size4_max
    have z6 : s.size6_max = (cfgWithLive c₀ q.live).z6 := st.body.config.size6_max
    cases hLive : q.live <;> rw [hLive] at z4 z6 <;>
      simp only [cfgWithLive] at z4 z6 ⊢ <;> simp only [udpCheckedLive, z4, z6]
  have table := udpCheckSources_table (Lawful.of_chain storage.metas) storage.rows reads run
  have kept' : Kept (retainedUdpForm facts₀ c₀) publicUdpReading (l ++ [.refresh (udpCheckedLive s a)]) (h ++ []) :=
    publicUdpReading_append_layer (step := []) st.kept ⟨_, run'⟩ rfl rfl .nil .nil
  rw [List.append_nil] at kept'
  refine ⟨run', kept', by rw [table.fields]; exact st.notUnfit, ?_, ?_, ?_, fun i sock' read => ?_⟩
  · rw [hCfg]
    exact st.body.checked storage.rows rfl reads (hCfg ▸ installedOk) table
  · rw [table.fields]; exact st.slotSound
  · rw [table.fields]; exact st.lookupSound
  · obtain ⟨sock, readOld, _⟩ := table.back storage.rows read
    obtain ⟨sock₁, ran, read₁, _⟩ := table.row i sock readOld
    obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read))
    rw [hCfg]
    exact socketCheckSource_checks (c := { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of s.source4 a, s6 := s.source6, addrs := a }) reads (st.checks i sock readOld).1 rfl rfl ran

end Check

#print axioms PublicSourceBody.checked
#print axioms PublicSourceState.check_sources

end StackGlue.Poll
