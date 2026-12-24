import StackProofs.Top.Glue.PollEntryUdpSizeSpec
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollEntryUdpConfig

/-! One sync with new UDP sizes, at fixed addresses and an unchanged link MTU, whatever is queued:
its events, its boundary history and its replay on the joined layers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uMem (udp : sockets.UdpMemory UM UE U P Rows Addr) := udp.fictionet_layer_udpmemoryMemoryInst
private abbrev uRows (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem rowsOkOfLawful {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRows mem)) : RowsOk (uRows mem) :=
  ⟨UdpLayerRfc.RowsLaw.of_chain _ ⟨hRows.1, hRows.2.1⟩, hRows.2.2.1, hRows.2.2.2⟩

/-- Existential dynamic-sizes UDP invariant matching `LayerSyncStep`'s `(S → H → Prop)` shape. -/
def UdpDynamicSizeInv (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (h : List UdpPullHistoryItem) : Prop := ∃ l q tagged, UdpSizeStateRel mem c₀ facts₀ n s l h q tagged

/-- Boundary history items appended by a sequence of addressed `UdpPullCall.inr ()` reports. -/
def pullHistoryOfReports (reports : List Ab) : List UdpPullHistoryItem :=
  reports.flatMap (fun r => [.above (.call (.inr ())), .up (.answer (.inr (.Up r)))])

/-- The `setSizes` call of `runUdpSyncCall` keeps the invariant, whatever is queued. -/
theorem udpDynamicSizeInv_setSizes_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {h : List UdpPullHistoryItem} {z4 z6 : Usize}
    (inv : UdpDynamicSizeInv mem c₀ facts₀ n s h)
    (run : runUdpSyncCall mem s (.setSizes z4 z6) = ok s') :
    UdpDynamicSizeInv mem c₀ facts₀ n s' h := by
  obtain ⟨_, _, _, rel⟩ := inv
  cases Library.ok_inj (run.symm.trans (udp_set_sizes_run mem s z4 z6))
  exact ⟨_, _, _, rel.set_sizes_step z4 z6⟩

private theorem check_sources_loop_keeps_normal_body
    {mem : memory.Memory UM U P Rows Addr}
    (hM : UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRows mem)) (hRows : RowsOk (uRows mem))
    {c : Cfg} {n : Usize} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)} (base : UdpState) :
    ∀ t i out, Udp.check_sources_loop mem t c.s4 c.s6 base.addresses n i = ok out →
      UdpSizeNormalBody mem c { base with rows := t } q ups n tagged →
      UdpSizeNormalBody mem c { base with rows := out } q ups n tagged := by
  apply Udp.check_sources_loop.fixpoint_induct mem c.s4 c.s6 base.addresses n
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      UdpSizeNormalBody mem c { base with rows := t } q ups n tagged →
      UdpSizeNormalBody mem c { base with rows := out } q ups n tagged)
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run b; dsimp only at run; split at run
    · rename_i hlt; obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
      obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run; obtain ⟨i1, _, run⟩ := Library.bind_ok_inv run
      apply ih t2 i1 out run
      cases o with
      | none => cases Library.ok_inj hupd; rw [hRows.none_back t i back hrm]; exact b
      | some sock =>
        obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
        obtain ⟨g, hgEq, rowView⟩ := b.row_witness; obtain ⟨_, _, hread, hmut⟩ := hRowsLaw.1 t i
        cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        obtain ⟨sockSim, hckSim, hsim', hwait', hrows'⟩ :=
          UdpLayerSim.sim_check_source_from_rows mem hM hRows b.sim rowView hlt hread hrm
        have hsockEq : sock' = sockSim := Library.ok_inj (hck.symm.trans hckSim); subst hsockEq
        have hlenEq : sock'.tx.len = sock.tx.len := PrefixUdp.checked_source_keeps_tx (mem := mem) hck
        have hwrite := (hRows.law.write t i sock back hrm sock').rows
        refine ⟨hsim', b.agrees, b.queueMap, ?_, (fun j sj hj hrowj => by rw [← hgEq j]; exact hrows'.1 j sj hj hrowj),
          b.tailsReady, ?_, ?_⟩
        · intro j sj hj hrowj hne; change (uRows mem).row (back (some sock')) j = ok (some sj) at hrowj
          rw [hwrite] at hrowj; by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hwait']; exact b.heads j sock hj hread (by rwa [← hlenEq])
          · rw [ite_eq_right e] at hrowj; exact b.heads j sj hj hrowj hne
        · intro entry hmem; obtain ⟨hltE, sk, hsk⟩ := b.tagPresent entry hmem; refine ⟨hltE, ?_⟩
          by_cases e : entry.1 = i
          · exact ⟨sock', by change (uRows mem).row (back (some sock')) entry.1 = _; rw [hwrite, ite_eq_left e]⟩
          · exact ⟨sk, by change (uRows mem).row (back (some sock')) entry.1 = _; rw [hwrite, ite_eq_right e]; exact hsk⟩
        · intro j sj hj hrowj hzero; change (uRows mem).row (back (some sock')) j = ok (some sj) at hrowj
          rw [hwrite] at hrowj; by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hwait']; exact b.emptyReady j sock hj hread (hlenEq.symm.trans hzero)
          · rw [ite_eq_right e] at hrowj; exact b.emptyReady j sj hj hrowj hzero
    · cases Library.ok_inj run; exact b

private theorem source4_of_cfg_ok_replay {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {ad : Addr} (reads : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) (okCfg : CfgOk c) :
    fictionet_layer_udp.source4_of mem.AddressListInst c.s4 ad = ok c.s4 := by
  rw [UdpEffect.source4_of_eq reads c.s4]; unfold UdpEffect.source4Of
  by_cases nz : c.s4 = 0#u32
  · have hcond : (c.s4 != 0#u32) = false := by simp [nz]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : c.addrs.v4.val.find? UdpEffect.source4Test = none := by
      rw [List.find?_eq_none]; intro x hx; have hx0 := (okCfg.addrs4 x hx).2 nz; simp [UdpEffect.source4Test, hx0]
    rw [hnone, nz]; rfl
  · simp [bne_iff_ne.mpr nz]

/-- Under fixed addresses/sources, `Udp.check_sources` preserves `UdpSizeStateRel`
(for arbitrary queued datagrams and any applied size limits). -/
theorem udp_size_state_rel_check_sources
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRows mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpSizeEvent} {h : List UdpPullHistoryItem}
    {q : RunWithSizes} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpSizeStateRel mem c₀ facts₀ n s l h q tagged)
    (run : Udp.check_sources mem s = ok s') :
    UdpSizeStateRel mem c₀ facts₀ n s' l h q tagged := by
  have body := rel.body
  unfold Udp.check_sources at run
  obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hs4eq : s4' = (cfgWithSizes c₀ q.appliedSizes).s4 := by
    rw [body.sim.config.source4] at hs4'
    exact Library.ok_inj (hs4'.symm.trans (source4_of_cfg_ok_replay body.sim.config.addresses body.sim.config.cfg_ok))
  have hcntEq : cnt = n := Library.ok_inj (hcnt.symm.trans body.sim.count)
  subst s4'; subst cnt; rw [body.sim.config.source6] at hloop
  have body' := check_sources_loop_keeps_normal_body (UdpLayerRfc.Lawful.of_chain hM) hRows (rowsOkOfLawful hRows) s s.rows 0#usize out hloop body
  have huEq : ({ s with rows := out, source4 := (cfgWithSizes c₀ q.appliedSizes).s4 } : UdpState) = { s with rows := out } := by
    have h4 := body.sim.config.source4; cases s; dsimp only at h4; rw [← h4]
  rw [huEq]; exact ⟨rel.run, rel.kept, body'⟩

/-- Whole-call replay of `InterfaceOf.sync_sockets_slow` under fixed addresses and unchanged
TCP MTU, whatever is queued: joined `PollReach`, `PrefixLive.sync`, and UDP after its check of the
sources at the new sizes. UDP's boundary history stays `h`: nothing is refused in the sync. -/
theorem sync_sockets_slow_udp_size_change_replay
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Layers} {s : iface.InterfaceOf R MB}
    {ss ss' : Socks} {control : Control} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (hM : SliceLawful (uMem udp).coreconvertAsRefSelf_MetaSliceMetaInst (uMem udp).coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRows (uMem udp)))
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss control joined)
    (rel : UdpReportPullRel (uMem udp) c₀ facts₀ n ss.udp.udp l h)
    (sameSrc4 : s.stack.sources.1 = ss.udp.udp.source4) (sameSrc6 : s.stack.sources.2 = ss.udp.udp.source6)
    (sameAddrs : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok ss.udp.udp.addresses)
    (sameMtu : s.cx.device_ip_mtu = ss.tcp.host.device_mtu)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss' control j' ∧
    ∃ uChecked q tagged,
      UdpSizeStateRel (uMem udp) c₀ facts₀ n uChecked
        (l.map UdpSizeEvent.pull ++ [.setSizes s.stack.sizes.1 s.stack.sizes.2]) h
        { res := q, appliedSizes := some s.stack.sizes } tagged ∧
      q.ReportSlotSound ∧
      (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst (uMem udp)).LayerInst.unblocked
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩ =
        ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
          s.stack.turn, control.holder⟩ := by
  have ⟨hReach', _, _, _, _, _, hLive'⟩ := sync_sockets_slow_prefix_step hRows prior related live run
  obtain ⟨addrs', uChecked, tMtu, haddr, hchk, hmtu, hunb⟩ := sync_sockets_slow_factor run
  obtain ⟨q, tagged, rel0, hSlot⟩ := UdpSizeStateRel.of_udpReportPullRel rel
  have told : syncedUdp s ss.udp.udp addrs' =
      { ss.udp.udp with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 } := by
    unfold syncedUdp; rw [sameSrc4, sameSrc6, Library.ok_inj (haddr.symm.trans sameAddrs)]
  rw [told] at hchk
  exact ⟨hReach', hLive', uChecked, q, tagged,
    udp_size_state_rel_check_sources hM hRows (rel0.set_sizes_step _ _) hchk, hSlot,
    by rw [(Library.ok_inj ((TcpTop.set_device_mtu_same sameMtu.symm).symm.trans hmtu))]; exact hunb s.stack.turn control.holder⟩

#print axioms udpDynamicSizeInv_setSizes_step
#print axioms udp_size_state_rel_check_sources
#print axioms sync_sockets_slow_udp_size_change_replay

end StackGlue.Poll
