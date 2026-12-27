import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows
import StackProofs.Top.Glue.PollUdpRetainedBundleDrain
import StackProofs.Top.Glue.PollUdpUnblocked

/-! `Udp.check_sources` and `Layer.unblocked` on the retained state, with no premise on what is
queued, its sources or its sizes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSy (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The source check keeps every queued payload and its position, and each entry is still the
retained datagram it was. -/
theorem RetainedTxQueue.checked {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg}
    (hOkNew : CfgOk cNew) (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    {ports boots : List Udp.Host.ReceivePort} {sock sock' : Socket U P} {pending : List Udp.Host.PendingSend}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (tx : RetainedTxQueue mem cOld ports boots sock.tx pending es met pay)
    (check : UdpSocketChecked mem cNew.s4 cNew.s6 cNew.addrs sock sock') :
    ∃ es' met', RetainedTxQueue mem cNew ports boots sock'.tx pending es' met' pay := by
  obtain ⟨es', met', view, each⟩ := check.entries es met pay tx.view
  obtain ⟨len, checks⟩ := List.forall₂_iff_get.mp each
  obtain ⟨len', sends⟩ := List.forall₂_iff_get.mp tx.sends
  exact ⟨es', met', view, hCap ▸ tx.cap, List.forall₂_iff_get.mpr ⟨len.symm.trans len', fun k h h' =>
    (sends k (by omega) h').recheck hOkNew hBoot (checks k (by omega) h)⟩⟩

/-- The source check of a socket keeps its `RetainedRow`. -/
theorem RetainedRow.checked {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg}
    (hOkNew : CfgOk cNew) (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    {q : Udp.Host.Run} {ups : List Up'} {j : Usize} {sock sock' : Socket U P}
    {pending : List Udp.Host.PendingSend} (row : RetainedRow mem cOld q ups j sock pending)
    (check : UdpSocketChecked mem cNew.s4 cNew.s6 cNew.addrs sock sock') :
    RetainedRow mem cNew q ups j sock' pending := by
  obtain ⟨es, met, pay, tx⟩ := row.tx
  obtain ⟨es', met', tx'⟩ := tx.checked hOkNew hCap hBoot check
  obtain ⟨esR, metR, payR, rx⟩ := RxQueue.socket row.rx (by rw [check.fields])
    check.same.port check.same.address check.same.remote
  exact ⟨by rw [check.same.port, check.same.portOfSock]; exact row.handle,
    ⟨esR, metR, payR, rx.view, hCap ▸ rx.cap, rx.datagrams, rx.unbound, rx.held⟩, es', met', pay, tx'⟩

/-- `Socket.check_source` on a live `RetainedRow`, with no premise on the queued sources. -/
theorem socket_check_source_retained_live {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld cNew : Cfg} (hOkNew : CfgOk cNew)
    (hCap : cNew.cap = cOld.cap) (hBoot : cNew.boot = cOld.boot)
    {q : Udp.Host.Run} {ups : List Up'} {j : Usize}
    {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (hRow : RetainedRow mem cOld q ups j sock pending)
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad cNew.addrs) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst sock cNew.s4 cNew.s6 ad = ok sock' ∧
      sock'.port = sock.port ∧ sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
      sock'.rx = sock.rx ∧ sock'.deferred = sock.deferred ∧ sock'.bootstrap = sock.bootstrap ∧
      sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
      RetainedRow mem cNew q ups j sock' pending := by
  obtain ⟨_, _, _, ht⟩ := hRow.tx
  obtain ⟨sock', _, _, out⟩ := check_source_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst hM sock ht.view cNew.s4 cNew.s6 ad cNew.addrs reads
  have check := socketCheckSource_checked hM reads out.call
  exact ⟨sock', out.call, check.same.port, check.same.address, check.same.remote,
    by rw [check.fields], by rw [check.fields], check.same.bootstrap, by rw [check.fields],
    by rw [check.fields], hRow.checked hOkNew hCap hBoot check⟩

/-- Frame for a step that writes every socket in its place: the sockets keep what names them, their
resolution and how much they hold, and `row` says each row still holds its retained datagrams. -/
theorem RetainedUdpNormalBody.each_row {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSy mem))
    {c c' : Cfg} {o s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (b : RetainedUdpNormalBody mem c o q ups n tagged)
    (config : SimConfig mem c' s'.source4 s'.source6 s'.size4_max s'.size6_max s'.addresses)
    (cfg : c'.boot = c.boot ∧ c'.ephemeralKey = c.ephemeralKey ∧ c'.slotCount = c.slotCount)
    (state : s'.bootstrap = o.bootstrap ∧ s'.ephemeral_key = o.ephemeral_key ∧
      s'.ephemeral_binds = o.ephemeral_binds ∧ s'.send_error = o.send_error)
    (count : (uRowsSy mem).count s'.rows = (uRowsSy mem).count o.rows)
    (empty : ∀ i, (uRowsSy mem).row o.rows i = ok none → (uRowsSy mem).row s'.rows i = ok none)
    (row : ∀ i sock, (uRowsSy mem).row o.rows i = ok (some sock) →
      ∃ sock', (uRowsSy mem).row s'.rows i = ok (some sock') ∧ SameSocket sock' sock ∧
        sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
        ∀ pending, RetainedRow mem c q.udp ups i sock pending → RetainedRow mem c' q.udp ups i sock' pending) :
    RetainedUdpNormalBody mem c' s' q ups n tagged := by
  have back : ∀ {i sock'}, (uRowsSy mem).row s'.rows i = ok (some sock') →
      ∃ sock, (uRowsSy mem).row o.rows i = ok (some sock) ∧ SameSocket sock' sock ∧
        sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
        ∀ pending, RetainedRow mem c q.udp ups i sock pending → RetainedRow mem c' q.udp ups i sock' pending := by
    intro i sock' read
    obtain ⟨old, _, acc⟩ := rows.law.agree o.rows i
    cases old with
    | none => cases Library.ok_inj ((empty i acc.row).symm.trans read)
    | some sock =>
      obtain ⟨new, read', kept⟩ := row i sock acc.row
      obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
      exact ⟨sock, acc.row, kept⟩
  have live : ∀ {i}, (∃ sock, (uRowsSy mem).row o.rows i = ok (some sock)) →
      ∃ sock, (uRowsSy mem).row s'.rows i = ok (some sock) :=
    fun ⟨sock, was⟩ => let ⟨sock', read, _⟩ := row _ sock was; ⟨sock', read⟩
  have counted := count.trans b.count
  have bootAt : BootOk mem c s'.rows q.udp.host.bootstrap n :=
    boot_congr b.boot rfl
      (fun i sock _ was => let ⟨sock', read, same_, _⟩ := row i sock was; ⟨sock', read, same_⟩)
      (fun i sock' _ read => let ⟨sock, was, same_, _⟩ := back read; ⟨sock, was, same_⟩)
  exact
    { b with
      config
      bootstrapMode := by rw [state.1, cfg.1]; exact b.bootstrapMode
      ephemeral := by rw [state.2.1, state.2.2.1, cfg.2.1]; exact b.ephemeral
      count := counted
      slots := (udpSlotCount_replace _ b.count counted fun i _ =>
        ⟨fun ⟨_, read⟩ => let ⟨sock, was, _⟩ := back read; ⟨sock, was⟩, live⟩).trans (b.slots.trans cfg.2.2.symm)
      ports := fun p => (b.ports p).trans
        ⟨fun ⟨i, sock, at_, e⟩ =>
          let ⟨sock', read, same_, _⟩ := row i sock at_.row
          ⟨i, sock', ⟨at_.lt, read, same_.port ▸ at_.bound⟩, e.trans same_.portOfSock.symm⟩,
         fun ⟨i, sock', at_, e⟩ =>
          let ⟨sock, was, same_, _⟩ := back at_.row
          ⟨i, sock, ⟨at_.lt, was, same_.port ▸ at_.bound⟩, e.trans same_.portOfSock⟩⟩
      apart := fun i j si sj hi hj readI readJ boundI boundJ ne => by
        obtain ⟨oi, wasI, sameI, _⟩ := back readI
        obtain ⟨oj, wasJ, sameJ, _⟩ := back readJ
        rw [sameI.portOfSock, sameJ.portOfSock]
        exact b.apart i j oi oj hi hj wasI wasJ (sameI.port ▸ boundI) (sameJ.port ▸ boundJ) ne
      errs := by rw [state.2.2.2]; exact b.errs
      boot := ⟨bootAt.mode.trans (by rw [cfg.1]), fun p => (bootAt.ports p).trans
        ⟨fun ⟨i, sock, h, e⟩ => ⟨i, sock, ⟨h.lt, h.row, h.bound, h.acquiring, cfg.1.trans h.boot⟩, e⟩,
         fun ⟨i, sock, h, e⟩ => ⟨i, sock, ⟨h.lt, h.row, h.bound, h.acquiring, cfg.1.symm.trans h.boot⟩, e⟩⟩,
        bootAt.acquiring⟩
      heads := fun i sock' hi read full => by
        obtain ⟨sock, was, _, wait, len, _⟩ := back read
        rw [wait]; exact b.heads i sock hi was (len ▸ full)
      emptyRow := fun i hi read => b.emptyRow i hi (by
        obtain ⟨old, _, acc⟩ := rows.law.agree o.rows i
        cases old with
        | none => exact acc.row
        | some sock =>
          obtain ⟨_, read', _⟩ := row i sock acc.row
          cases Library.ok_inj (read'.symm.trans read))
      fifo := fun i _ hi read =>
        let ⟨sock, was, _, _, _, kept⟩ := back read; kept _ (b.fifo i sock hi was)
      tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
      emptyReady := fun i sock' hi read none_ => by
        obtain ⟨sock, was, _, wait, len, _⟩ := back read
        rw [wait]; exact b.emptyReady i sock hi was (len ▸ none_) }

/-- Unconditional `Udp.check_sources` discharge from `HasRetainedPendingSources`:
lands in `.synced` at `lvNew` with `[.refresh lvNew]`
and ZERO `QueueSourcesCompatible` hypothesis. -/
theorem RetainedUdpSyncRel.check_sources_pending_step
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSy mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (rel : RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged)
    (hPend : HasRetainedPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs)
    (run : Udp.check_sources mem s = ok s') :
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := (cfgWithLive c₀ q.live).z4, z6 := (cfgWithLive c₀ q.live).z6 }
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [.refresh lvNew]) { q with live := some lvNew } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh lvNew]) h ∧
    RetainedUdpNormalBody mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged ∧
    s'.send_error = s.send_error := by
  intro lvNew
  obtain ⟨p, rfl, rfl, rfl, body⟩ := hPend
  have reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses p.targetAddrs := p.addrsEq ▸ p.readsTarget
  have table := udpCheckSources_table (UdpLayerRfc.Lawful.of_chain hM) hRows reads run
  have hCNewEq : cfgWithLive c₀ (some lvNew) =
      { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of s.source4 p.targetAddrs, s6 := s.source6, addrs := p.targetAddrs } := by
    rw [p.src4Eq, p.src6Eq]
    cases hql : q.live <;> simp only [lvNew, hql, cfgWithLive]
  have ok_ : CfgOk (cfgWithLive c₀ (some lvNew)) := by
    rw [hCNewEq, p.src4Eq, p.src6Eq]; exact p.targetOk
  obtain ⟨hRun', hKept'⟩ := retainedUdpForm_refresh_step lvNew rel.run rel.kept
  refine ⟨hRun', hKept', ?_, by rw [table.fields]⟩
  rw [hCNewEq] at ok_ ⊢
  refine body.each_row (udpRowsOkOfLawful hRows) ?_ ⟨rfl, rfl, rfl⟩ ?_ table.count table.empty
    fun i sock was => ?_
  · rw [table.fields]
    exact ⟨rfl, rfl, body.config.size4_max, body.config.size6_max, reads, ok_⟩
  · rw [table.fields]; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨sock', _, read, check⟩ := table.row i sock was
    exact ⟨sock', read, check.same, by rw [check.fields], by rw [check.fields],
      fun _ held => held.checked (cOld := cfgWithLive c₀ q.live) ok_ rfl rfl check⟩

/-- Native `Layer.unblocked` preserves `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.unblocked_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRowsSy mem))
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      RetainedUdpBundleState mem c₀ facts₀ n s' l h q tagged ∧
      s'.send_error = s.send_error := by
  obtain ⟨s', run⟩ := udp_unblocked_returns rows st.body.count
  obtain ⟨after, _⟩ := udp_unblocked_of_run rows st.body.count run
  refine ⟨s', run, ⟨st.run, st.kept, st.body.each_row rows ?_ ⟨rfl, rfl, rfl⟩ ?_ after.count
    (fun i was => (after.row i).trans (by simp only [was, Std.bind_ok, Option.map_none]))
    (fun i sock was => ⟨{ sock with deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false },
      (after.row i).trans (by simp only [was, Std.bind_ok, Option.map_some]),
      ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ held => ?_⟩), st.slotSound⟩, by rw [after.fields]⟩
  · rw [after.fields]; exact st.body.config
  · rw [after.fields]; exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨es, met, pay, rx⟩ := held.rx
    exact ⟨held.handle, ⟨es, met, pay, rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩, held.tx⟩

#print axioms RetainedUdpSyncRel.check_sources_pending_step
#print axioms RetainedUdpBundleState.unblocked_step

end StackGlue.Poll
