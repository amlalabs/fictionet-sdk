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

#print axioms udp_size_state_rel_check_sources

end StackGlue.Poll
