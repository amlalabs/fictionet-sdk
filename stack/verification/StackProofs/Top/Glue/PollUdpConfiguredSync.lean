import StackProofs.Top.Glue.PollUdpConfiguredCheck

/-! `Udp.check_sources` `.pendingCheck → .synced` discharge, empty-send source
reconfiguration, guarded `ValidUdpSyncStep`, and whole-call
`InterfaceOf.sync_sockets_slow` evolving UDP replay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section SyncReplayAndGuardedStep

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSync (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Discharge a staged `HasPendingSources` state via `Udp.check_sources`, landing cleanly
in `.synced (.normal ...)` at the exact normalized live config `(source4Of raw4 ta, raw6, ta, z4, z6)`. -/
theorem UdpConfiguredRel.check_sources_pending_step
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hPend : HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs)
    (compatible : QueueSourcesCompatible { cfgWithLive c₀ q.live with
      s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs } q.res.udp)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.check_sources mem s = ok s') :
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := (cfgWithLive c₀ q.live).z4, z6 := (cfgWithLive c₀ q.live).z6 }
    UdpConfiguredRel mem c₀ facts₀ n s' (l ++ [.configure lvNew]) h { q with live := some lvNew } tagged ∧
    UdpSizeMode mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged ∧
    (s'.send_error = none ∨ s'.send_error_at ≠ UNFIT) := by
  intro lvNew
  obtain ⟨p, rfl, rfl, rfl, sm⟩ := hPend
  have rows := udpRowsOkOfLawful hRows; have hM' := UdpLayerRfc.Lawful.of_chain hM
  let sOld : UdpState := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
  have body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) sOld q.res (ups (projectUdpHistory h)) n tagged := by
    cases sm with
    | normal _ b => exact b
    | unfit _ err atU _ _ _ _ => cases notUnfit with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
  unfold Udp.check_sources at run
  obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hs4eq : s4' = UdpEffect.source4Of p.raw4 p.targetAddrs := by
    rw [p.src4Eq, p.addrsEq, UdpEffect.source4_of_eq p.readsTarget] at hs4'; exact (Library.ok_inj hs4').symm
  obtain rfl := Library.ok_inj (hcnt.symm.trans body.sim.count); subst s4'
  have hCNewEq : cfgWithLive c₀ (some lvNew) =
      { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of p.raw4 p.targetAddrs, s6 := p.raw6, addrs := p.targetAddrs } := by
    cases hql : q.live <;> simp only [lvNew, hql, cfgWithLive]
  let cNew := cfgWithLive c₀ (some lvNew)
  let base : UdpState := { s with source4 := cNew.s4 }
  obtain ⟨g, hCan, rowView⟩ := body.row_witness
  have hPerm' : ((List.range cnt.val).flatMap (fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm q.res.udp.sending := by
    have hEqList : (List.range cnt.val).flatMap (fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none) =
        (List.range cnt.val).flatMap g := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun k hk => by
        rw [List.mem_range] at hk
        let j : Usize := UScalar.ofNatCore k (Nat.lt_trans hk cnt.hBounds)
        have hjv : j.val = k := UScalar.ofNatCore_val_eq _
        rw [← hjv, filterMap_row_eq_pendingAtRow, hCan j])
    rw [hEqList]; exact rowView.2.2
  have hBody' := check_sources_loop_reconfig_body hM' hRows rows base (hCNewEq ▸ p.targetOk)
    (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq])
    rfl (by dsimp only [base]; rw [p.src6Eq, hCNewEq]) (by dsimp only [base]; exact body.sim.config.size4_max)
    (by dsimp only [base]; exact body.sim.config.size6_max) (by dsimp only [base]; rw [p.addrsEq, hCNewEq]; exact p.readsTarget)
    (hCNewEq ▸ compatible) notUnfit s.rows 0#usize out
    (by dsimp only [base, cNew, lvNew]; rw [hCNewEq]; dsimp only; rw [← p.src6Eq]; exact hloop)
    (fun j sj hj hr => by
      have h0 : ¬ j.val < (0#usize).val := by scalar_tac
      simpa only [h0, ↓reduceIte] using body.fifo j sj hj hr)
    (fun j hj hr => by have h0 := rowView.2.1 j hj hr; rw [hCan j] at h0; exact h0)
    body.sim.count body.sim.slots body.sim.ports body.sim.nodup body.sim.apart body.sim.heldPorts
    body.sim.errs body.sim.sentBound hPerm' body.sim.far body.sim.boot body.sim.bootstrapMode
    body.sim.ephemeral body.sim.config.cfg_ok body.agrees body.queueMap body.heads body.tailsReady body.tagPresent body.emptyReady
  obtain ⟨hRun', hKept'⟩ := udpConfiguredForm_configure_step lvNew rel.run rel.kept
  have hOutEq : ({ base with rows := out } : UdpState) = { s with rows := out, source4 := UdpEffect.source4Of p.raw4 p.targetAddrs } := by
    dsimp only [base, cNew, lvNew]; rw [hCNewEq]
  rw [hOutEq] at hBody'
  have hNU' : ({ s with rows := out, source4 := UdpEffect.source4Of p.raw4 p.targetAddrs } : UdpState).send_error = none ∨
      ({ s with rows := out, source4 := UdpEffect.source4Of p.raw4 p.targetAddrs } : UdpState).send_error_at ≠ UNFIT := notUnfit
  exact ⟨⟨hRun', hKept', .synced (.normal hNU' hBody')⟩, .normal hNU' hBody', notUnfit⟩

/-- Exact `Udp.check_sources` step on `UdpConfiguredRel` from `notUnfit` (both `.synced` and `.pendingCheck`). -/
theorem UdpConfiguredRel.check_sources_step
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (compatible : ∀ raw4 raw6 targetAddrs,
      HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs →
      QueueSourcesCompatible { cfgWithLive c₀ q.live with
        s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs } q.res.udp)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.check_sources mem s = ok s') :
    ∃ es q',
      UdpConfiguredRel mem c₀ facts₀ n s' (l ++ es) h q' tagged ∧
      UdpSizeMode mem (cfgWithLive c₀ q'.live) s' q'.res (ups (projectUdpHistory h)) n tagged ∧
      q'.res = q.res ∧ (s'.send_error = none ∨ s'.send_error_at ≠ UNFIT) := by
  have rows := udpRowsOkOfLawful hRows; have hM' := UdpLayerRfc.Lawful.of_chain hM
  cases rel.mode with
  | pendingCheck p sm =>
    obtain ⟨rel', sm', hNU'⟩ := rel.check_sources_pending_step hM hRows ⟨p, rfl, rfl, rfl, sm⟩
      (compatible _ _ _ ⟨p, rfl, rfl, rfl, sm⟩) notUnfit run
    exact ⟨_, _, rel', sm', rfl, hNU'⟩
  | synced sm =>
    have body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged := by
      cases sm with
      | normal _ b => exact b
      | unfit _ err atU _ _ _ _ => cases notUnfit with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
    unfold Udp.check_sources at run
    obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
    obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
    have hs4eq : s4' = (cfgWithLive c₀ q.live).s4 := by
      rw [body.sim.config.source4, UdpEffect.source4_of_eq body.sim.config.addresses] at hs4'
      have hS4Same : UdpEffect.source4Of (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).addrs = (cfgWithLive c₀ q.live).s4 := by
        unfold UdpEffect.source4Of; by_cases nz : (cfgWithLive c₀ q.live).s4 = 0#u32
        · have hnone : (cfgWithLive c₀ q.live).addrs.v4.val.find? UdpEffect.source4Test = none := by
            rw [List.find?_eq_none]; intro x hx; have hx0 := (body.sim.config.cfg_ok.addrs4 x hx).2 nz; simp [UdpEffect.source4Test, hx0]
          simp [nz, hnone]
        · simp [bne_iff_ne.mpr nz]
      exact (Library.ok_inj hs4').symm.trans hS4Same
    obtain rfl := Library.ok_inj (hcnt.symm.trans body.sim.count); subst s4'
    let c := cfgWithLive c₀ q.live
    have hCompatSelf : QueueSourcesCompatible c q.res.udp := by
      intro p hp; obtain ⟨g, hgVal, rowView⟩ := body.row_witness
      have hp' := rowView.2.2.mem_iff.mpr hp; rw [List.mem_flatMap] at hp'
      obtain ⟨k, hk, hpk⟩ := hp'; rw [List.mem_range] at hk
      let j : Usize := UScalar.ofNatCore k (Nat.lt_trans hk cnt.hBounds)
      have hjv : j.val = k := UScalar.ofNatCore_val_eq _
      obtain ⟨o, _, hacc⟩ := rows.law.agree s.rows j
      cases o with
      | none => rw [← hjv] at hpk; rw [(rowView.2.1 j (by omega) hacc.row).1] at hpk; cases hpk
      | some sock =>
        obtain ⟨es, met, pay, htx⟩ := (rowView.1 j sock (by omega) hacc.row).tx
        rw [← hjv] at hpk
        have memR : ∀ {xs : List Meta} {ys : List Udp.Host.Taken}, List.Forall₂ (SendOf c pay.val) xs ys →
            ∀ y ∈ ys, ∃ x, SendOf c pay.val x y := by
          intro xs ys hf; induction hf with
          | nil => intro y hy; cases hy
          | cons h1 _ ih => intro y hy; rcases List.mem_cons.mp hy with rfl | hy'; exact ⟨_, h1⟩; exact ih y hy'
        obtain ⟨m, hSend⟩ := memR htx.sends p hpk
        refine ⟨toAddress m.local, hSend.reported, ?_⟩
        obtain ⟨o, ho⟩ := hSend.outbound
        rcases ho.source with hcs | hbs | hrv
        · obtain ⟨_, hsfOld⟩ := src_facts body.sim.config.cfg_ok (hcs.held.imp id And.left) hcs.resolved
          exact Or.inr ⟨hsfOld.host, hSend.source⟩
        · exact Or.inl ⟨hbs.asked, hbs.v4, hbs.zero⟩
        · exact Or.inl ⟨hrv.boot.asked, hrv.boot.v4, hrv.boot.zero⟩
    obtain ⟨g, hCan, rowView⟩ := body.row_witness
    have hPerm' : ((List.range cnt.val).flatMap (fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm q.res.udp.sending := by
      have hEqList : (List.range cnt.val).flatMap (fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none) =
          (List.range cnt.val).flatMap g := by
        simp only [List.flatMap]
        exact congrArg List.flatten (List.map_congr_left fun k hk => by
          rw [List.mem_range] at hk
          let j : Usize := UScalar.ofNatCore k (Nat.lt_trans hk cnt.hBounds)
          have hjv : j.val = k := UScalar.ofNatCore_val_eq _
          rw [← hjv, filterMap_row_eq_pendingAtRow, hCan j])
      rw [hEqList]; exact rowView.2.2
    have hBody' := check_sources_loop_reconfig_body hM' hRows rows s body.sim.config.cfg_ok rfl rfl rfl rfl
      body.sim.config.source4 body.sim.config.source6 body.sim.config.size4_max body.sim.config.size6_max
      body.sim.config.addresses hCompatSelf notUnfit s.rows 0#usize out (by rw [body.sim.config.source6] at hloop; exact hloop)
      (fun j sj hj hr => by
      have h0 : ¬ j.val < (0#usize).val := by scalar_tac
      simpa only [h0, ↓reduceIte] using body.fifo j sj hj hr)
      (fun j hj hr => by have h0 := rowView.2.1 j hj hr; rw [hCan j] at h0; exact h0)
      body.sim.count body.sim.slots body.sim.ports body.sim.nodup body.sim.apart body.sim.heldPorts
      body.sim.errs body.sim.sentBound hPerm' body.sim.far body.sim.boot body.sim.bootstrapMode
      body.sim.ephemeral body.sim.config.cfg_ok body.agrees body.queueMap body.heads body.tailsReady body.tagPresent body.emptyReady
    have huEq : ({ s with rows := out, source4 := c.s4 } : UdpState) = { s with rows := out } := by
      have h4 := body.sim.config.source4; cases s; dsimp only at h4 ⊢; rw [← h4]
    rw [huEq]
    have hNU' : ({ s with rows := out } : UdpState).send_error = none ∨ ({ s with rows := out } : UdpState).send_error_at ≠ UNFIT := notUnfit
    exact ⟨[], q, by simpa using UdpConfiguredRel.mk rel.run rel.kept (.synced (.normal hNU' hBody')),
      .normal hNU' hBody', rfl, notUnfit⟩

/-- Empty-send specialization of `.setSources` staging: any valid `CfgOk` source/address update
needs zero queue-compatibility obligations when `q.res.udp.sending = []`. -/
theorem UdpConfiguredRel.set_sources_empty_send
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {v4 : U32} {v6 : U128} {addrs : Addr} {targetAddrs : UdpEffect.AddressLists}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hSynced : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (_hEmpty : q.res.udp.sending = [])
    (hReads : UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs }) :
    UdpConfiguredRel mem c₀ facts₀ n { s with source4 := v4, source6 := v6, addresses := addrs } l h q tagged :=
  rel.set_sources_pending hSynced hReads hOk

/-- Guarded UDP sync call validity predicate isolating the exact obligations needed for
`LayerSyncStep` over `UdpConfiguredInv` (paralleling `ValidDeviceMtu` on TCP). -/
def ValidUdpSyncCall (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (s : UdpState) (h : List UdpPullHistoryItem) : UdpSyncCall Addr → Prop
  | .setSources v4 v6 addrs =>
      ∃ l q tagged, UdpConfiguredRel mem c₀ facts₀ n s l h q tagged ∧
        UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged ∧
        ((v4 = (cfgWithLive c₀ q.live).s4 ∧ v6 = (cfgWithLive c₀ q.live).s6 ∧
          UdpEffect.ReadsAs mem.AddressListInst addrs (cfgWithLive c₀ q.live).addrs) ∨
         ∃ targetAddrs, UdpEffect.ReadsAs mem.AddressListInst addrs targetAddrs ∧
          CfgOk { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of v4 targetAddrs, s6 := v6, addrs := targetAddrs })
  | .setSizes _ _ => s.send_error = none ∨ s.send_error_at ≠ UNFIT
  | .checkSources =>
      (s.send_error = none ∨ s.send_error_at ≠ UNFIT) ∧
      ∃ l q tagged, UdpConfiguredRel mem c₀ facts₀ n s l h q tagged ∧
        ∀ raw4 raw6 targetAddrs,
          HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs →
          QueueSourcesCompatible { cfgWithLive c₀ q.live with
            s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs } q.res.udp

/-- Unified guarded `LayerSyncStep` discharging all three `UdpSyncCall` arms
(`.setSources`, `.setSizes`, `.checkSources`) over `UdpConfiguredInv`. -/
theorem udpConfiguredInv_valid_sync_step
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {h : List UdpPullHistoryItem} {req : UdpSyncCall Addr}
    (inv : UdpConfiguredInv mem c₀ facts₀ n s h)
    (valid : ValidUdpSyncCall mem c₀ facts₀ n s h req)
    (run : runUdpSyncCall mem s req = ok s') :
    UdpConfiguredInv mem c₀ facts₀ n s' h := by
  cases req with
  | setSources v4 v6 addrs =>
    cases Library.ok_inj run
    obtain ⟨l, q, tagged, rel, hSynced, hValid⟩ := valid
    rcases hValid with ⟨hv4, hv6, had⟩ | ⟨ta, hReads, hOk⟩
    · exact ⟨l, q, tagged, rel.set_sources_same hSynced hv4 hv6 had⟩
    · exact ⟨l, q, tagged, rel.set_sources_pending hSynced hReads hOk⟩
  | setSizes z4 z6 =>
    obtain ⟨l, q, tagged, rel⟩ := inv
    obtain ⟨rel', _, _⟩ := rel.set_sizes_step z4 z6 (udpRowsOkOfLawful hRows) valid run
    exact ⟨_, _, tagged, rel'⟩
  | checkSources =>
    obtain ⟨notUnfit, l, q, tagged, rel, compatible⟩ := valid
    obtain ⟨es, q', rel', _, _, _⟩ := rel.check_sources_step hM hRows compatible notUnfit run
    exact ⟨l ++ es, q', tagged, rel'⟩

/-- The two UDP drains, source check, and transport unblock extend the
existing configured ledger, including after earlier configurations. -/
theorem udpConfiguredRel_sync_steps
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {addrs' : Addr} {uPre uSized uDrained uChecked : UdpState}
    {tMtu : fictionet_layer_tcp.Tcp TM B G C O}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {l : List UdpConfiguredEvent}
    {h : List UdpPullHistoryItem} {q0 : RunWithConfig}
    {tagged0 : List (Usize × Udp.Host.PendingSend)} {targetAddrs : UdpEffect.AddressLists}
    (hM : SliceLawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync udp.fictionet_layer_udpmemoryMemoryInst))
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel0 : UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (sm0 : UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ q0.live)
      ss.udp.udp q0.res (ups (projectUdpHistory h)) n tagged0)
    (hSlot0 : q0.res.ReportSlotSound)
    (hReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs' targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q0.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs })
    (control : Control)
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu)
    (compatible : ∀ {log history q tagged},
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
        uDrained log history q tagged →
      HasPendingSources udp.fictionet_layer_udpmemoryMemoryInst c₀ uDrained q
        (ups (projectUdpHistory history)) n tagged s.stack.sources.1 s.stack.sources.2 targetAddrs →
      (∀ p ∈ q.res.udp.sending, p ∈ q0.res.udp.sending) →
      QueueSourcesCompatible { cfgWithLive c₀ q.live with
        s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
        s6 := s.stack.sources.2, addrs := targetAddrs } q.res.udp) :
    let lv : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2,
        addrs := targetAddrs, z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
    ∃ es q tagged preReports postReports k ipReports,
      let history := h ++ pullHistoryOfReports (preReports ++ postReports)
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uChecked (l ++ es) history q tagged ∧
      UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ (some lv))
        uChecked q.res (ups (projectUdpHistory history)) n tagged ∧
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ es) history q tagged ∧
      UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ (some lv))
        ss'.udp.udp q.res (ups (projectUdpHistory history)) n tagged ∧
      q.live = some lv ∧ uChecked.send_error = none ∧ ss'.udp.udp.send_error = none ∧ q.res.ReportSlotSound ∧
      postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
      (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) := by
  have pair := steps.unblocked s.stack.turn control.holder
  obtain ⟨_, hpre, hpreNone, hset, hpost, hpostNone, hchk, _, _⟩ := steps
  have relSrc := rel0.set_sources_pending sm0 hReads hOk
  have hPendSrc : HasPendingSources udp.fictionet_layer_udpmemoryMemoryInst c₀
      { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      q0 (ups (projectUdpHistory h)) n tagged0
      s.stack.sources.1 s.stack.sources.2 targetAddrs :=
    ⟨⟨s.stack.sources.1, s.stack.sources.2, addrs', ss.udp.udp.source4, ss.udp.udp.source6, ss.udp.udp.addresses,
      targetAddrs, rfl, rfl, rfl, hReads, hOk⟩, rfl, rfl, rfl,
      by
        have hsId : ({ ({ ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' } : UdpState) with
            source4 := ss.udp.udp.source4, source6 := ss.udp.udp.source6, addresses := ss.udp.udp.addresses } : UdpState) = ss.udp.udp := by
          cases ss.udp.udp; rfl
        rw [hsId]; exact sm0⟩
  obtain ⟨esPre, qPre, taggedPre, preRep, relPre, hPendPreFn, _, hLvPre, hIdlePre, hSlotPreFn, _, _, _, _, _, subsetPre⟩ :=
    udp_send_error_drain_preserves_configured_rel hRows hSendFacts relSrc hpre
  have hPendPre := hPendPreFn _ _ _ hPendSrc
  have hSlotPre : qPre.res.ReportSlotSound := by
    cases hErr0 : ss.udp.udp.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePre hErr0; rw [hQEq]; exact hSlot0
    | some _ => exact hSlotPreFn (by rw [hErr0]; simp)
  obtain ⟨relSized, hPendSizedFn, _⟩ :=
    relPre.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 (udpRowsOkOfLawful hRows) (Or.inl hpreNone) hset
  have hPendSized := hPendSizedFn _ _ _ hPendPre
  obtain ⟨esPost, qDrained, taggedDrained, postRep, relDrained, hPendDrainedFn, _, hLvDrained, hIdlePost,
    hSlotDrainedFn, k, ipR, hPostEq, hIpAll, _, subsetPost⟩ :=
    udp_send_error_drain_preserves_configured_rel hRows hSendFacts relSized hpost
  have hPendDrained := hPendDrainedFn _ _ _ hPendSized
  have hSlotDrained : qDrained.res.ReportSlotSound := by
    cases hErrS : uSized.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePost hErrS; rw [hQEq]; exact hSlotPre
    | some _ => exact hSlotDrainedFn (by rw [hErrS]; simp)
  obtain ⟨relChecked, smChecked, _⟩ :=
    relDrained.check_sources_pending_step hM hRows hPendDrained
      (compatible relDrained hPendDrained (fun p member => subsetPre p (subsetPost p member)))
      (Or.inl hpostNone) hchk
  have hChkNone : uChecked.send_error = none := by
    unfold Udp.check_sources at hchk; obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk; obtain ⟨_, _, hchk⟩ := Library.bind_ok_inv hchk
    cases Library.ok_inj hchk; exact hpostNone
  have hZ4 : (cfgWithLive c₀ qDrained.live).z4 = s.stack.sizes.1 := by rw [hLvDrained]; rfl
  have hZ6 : (cfgWithLive c₀ qDrained.live).z6 = s.stack.sizes.2 := by rw [hLvDrained]; rfl
  let lvFinal : UdpLiveCfg :=
    { s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
      s6 := s.stack.sources.2,
      addrs := targetAddrs,
      z4 := s.stack.sizes.1,
      z6 := s.stack.sizes.2 }
  have hLvEq : ({
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
      s6 := s.stack.sources.2,
      addrs := targetAddrs,
      z4 := (cfgWithLive c₀ qDrained.live).z4,
      z6 := (cfgWithLive c₀ qDrained.live).z6 } : UdpLiveCfg) = lvFinal := by
    rw [hZ4, hZ6]
  rw [hLvEq] at relChecked smChecked
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, control.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨t, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨u, udpUnblocked, pair⟩ := Library.bind_ok_inv pair
  have sameUdp : u = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  obtain ⟨released, unblock, relReleased, modeReleased, errReleased⟩ :=
    relChecked.unblocked_normal_step hRows smChecked (.inl hChkNone)
  have sameReleased : released = u := Library.ok_inj (unblock.symm.trans udpUnblocked)
  rw [sameReleased, sameUdp] at relReleased modeReleased errReleased
  refine ⟨esPre ++ .configure ((UdpLiveCfg.ofCfg (cfgWithLive c₀ qPre.live)).withSizes s.stack.sizes.1 s.stack.sizes.2) ::
      esPost ++ [.configure lvFinal],
    { qDrained with live := some lvFinal }, taggedDrained, preRep, postRep, k, ipR, ?_, ?_, ?_, ?_, rfl,
    hChkNone, errReleased.trans hChkNone, hSlotDrained, hPostEq, hIpAll⟩
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using relChecked
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc] using smChecked
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using relReleased
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc] using modeReleased

/-- A successful native socket sync returns a normal configured UDP state
at the new effective configuration, extending its pre-existing ledger. -/
theorem sync_sockets_slow_udp_configured_survivors
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {l : List UdpConfiguredEvent}
    {h : List UdpPullHistoryItem} {before : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {targetAddrs : UdpEffect.AddressLists}
    (hM : SliceLawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync udp.fictionet_layer_udpmemoryMemoryInst))
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h before tagged)
    (mode : UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ before.live)
      ss.udp.udp before.res (ups (projectUdpHistory h)) n tagged)
    (sound : before.res.ReportSlotSound)
    (reads : ∀ addrs, udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs targetAddrs)
    (okCfg : CfgOk { cfgWithLive c₀ before.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs })
    (compatible : ∀ {addrs uPre uSized uDrained uChecked tMtu log history q pending},
      SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
        uDrained log history q pending →
      HasPendingSources udp.fictionet_layer_udpmemoryMemoryInst c₀ uDrained q
        (ups (projectUdpHistory history)) n pending s.stack.sources.1 s.stack.sources.2 targetAddrs →
      (∀ p ∈ q.res.udp.sending, p ∈ before.res.udp.sending) →
      QueueSourcesCompatible { cfgWithLive c₀ q.live with
        s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
        s6 := s.stack.sources.2, addrs := targetAddrs } q.res.udp)
    (control : Control)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let lv : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2,
        addrs := targetAddrs, z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
    ∃ es after tagged' preReports postReports,
      let history := h ++ pullHistoryOfReports (preReports ++ postReports)
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ es) history after tagged' ∧
      UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ (some lv))
        ss'.udp.udp after.res (ups (projectUdpHistory history)) n tagged' ∧
      after.live = some lv ∧ ss'.udp.udp.send_error = none ∧ after.res.ReportSlotSound := by
  obtain ⟨addrs, _, _, _, _, _, steps⟩ := sync_sockets_slow_factor run
  obtain ⟨es, after, tagged', preReports, postReports, _, _, _, _, recovered, synced, live, _, quiet, slot, _, _⟩ :=
    udpConfiguredRel_sync_steps hM hRows hSendFacts rel mode sound (reads addrs steps.setAddresses)
      okCfg control steps (compatible steps)
  exact ⟨es, after, tagged', preReports, postReports, recovered, synced, live, quiet, slot⟩

theorem sync_sockets_slow_udp_configured_return
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {l : List UdpConfiguredEvent}
    {h : List UdpPullHistoryItem} {before : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {targetAddrs : UdpEffect.AddressLists}
    (hM : SliceLawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync udp.fictionet_layer_udpmemoryMemoryInst))
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel : UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h before tagged)
    (mode : UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ before.live)
      ss.udp.udp before.res (ups (projectUdpHistory h)) n tagged)
    (sound : before.res.ReportSlotSound)
    (reads : ∀ addrs, udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs targetAddrs)
    (okCfg : CfgOk { cfgWithLive c₀ before.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs })
    (compat : QueueSourcesCompatible { cfgWithLive c₀ before.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs }
      before.res.udp)
    (control : Control)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let lv : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2,
        addrs := targetAddrs, z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
    ∃ es after tagged' preReports postReports,
      let history := h ++ pullHistoryOfReports (preReports ++ postReports)
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ es) history after tagged' ∧
      UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ (some lv))
        ss'.udp.udp after.res (ups (projectUdpHistory history)) n tagged' ∧
      after.live = some lv ∧ ss'.udp.udp.send_error = none ∧ after.res.ReportSlotSound :=
  sync_sockets_slow_udp_configured_survivors hM hRows hSendFacts rel mode sound reads okCfg
    (fun _ _ _ subset => queueSourcesCompatible_of_subset subset
      (queueSourcesCompatible_of_same_sources rfl rfl rfl compat)) control run

/-- Whole-call replay of the exact native `InterfaceOf.sync_sockets_slow` order
(`setSources → set_sizes_loop0 → Udp.set_sizes → set_sizes_loop1 → Udp.check_sources`)
for evolving UDP sources, addresses, and size limits on arbitrary queued datagrams. -/
theorem sync_sockets_slow_udp_configured_replay
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial joined : Joined R MB TM UM B G C O U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {control : Control} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List UdpPullEvent} {h : List UdpPullHistoryItem} {targetAddrs : UdpEffect.AddressLists}
    (hM : SliceLawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsSync udp.fictionet_layer_udpmemoryMemoryInst))
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (prior : PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial joined)
    (related : Related s ss control joined)
    (live : PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss control joined)
    (rel : UdpReportPullRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (hReads : ∀ addrs', udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs' →
      UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs' targetAddrs)
    (hOk : CfgOk { c₀ with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
      s6 := s.stack.sources.2,
      addrs := targetAddrs })
    (hCompat : ∀ q tagged, StableCallRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp
      (udpPullLog l) (projectUdpHistory h) q tagged →
      QueueSourcesCompatible { c₀ with
        s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
        s6 := s.stack.sources.2,
        addrs := targetAddrs } q.udp)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    let j' := joinedView s ss' control
    let lvFinal : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs,
        s6 := s.stack.sources.2,
        addrs := targetAddrs,
        z4 := s.stack.sizes.1,
        z6 := s.stack.sizes.2 }
    PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial j' ∧
    PrefixLive tcp udp (PollReach tcp udp (openPollSocketSyncApi tcp udp deviceMtu) initial) s ss' control j' ∧
    ∃ uChecked es q' tagged' preReports postReports k ipReports,
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uChecked
        (l.map UdpConfiguredEvent.pull ++ es) (h ++ pullHistoryOfReports (preReports ++ postReports)) q' tagged' ∧
      UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ (some lvFinal))
        uChecked q'.res (ups (projectUdpHistory (h ++ pullHistoryOfReports (preReports ++ postReports)))) n tagged' ∧
      q'.live = some lvFinal ∧ uChecked.send_error = none ∧ q'.res.ReportSlotSound ∧
      postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
      (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) := by
  have ⟨hReach', _, _, _, _, hLive'⟩ := sync_sockets_slow_prefix_step hRows prior related live run
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, _, steps⟩ := sync_sockets_slow_factor run
  obtain ⟨kept0, q0, tagged0, rcr0, hSlot0⟩ := rel
  have hCompat0 := hCompat q0 tagged0 ⟨rcr0, hSlot0⟩
  obtain ⟨liftedRun, liftedKept⟩ := udpConfiguredForm_lift_pull (c₀ := c₀) rcr0.run kept0
  let sm0 : UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst c₀ ss.udp.udp q0 (ups (projectUdpHistory h)) n tagged0 :=
    .normal rcr0.sim.config.send_error ⟨rcr0.sim, rcr0.agrees, rcr0.queueMap, rcr0.heads, rcr0.fifo,
      rcr0.tailsReady, rcr0.tagPresent, rcr0.emptyReady⟩
  let rel0 : UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp
      (l.map UdpConfiguredEvent.pull) h { res := q0, live := none } tagged0 := ⟨liftedRun, liftedKept, .synced sm0⟩
  obtain ⟨es, q', tagged', preReports, postReports, k, ipReports, checked, sized, _, _, live, quiet, _, sound,
    reports, refused⟩ :=
    udpConfiguredRel_sync_steps hM hRows hSendFacts rel0 sm0 hSlot0
      (hReads addrs' steps.setAddresses) hOk control steps
      (fun _ _ subset => queueSourcesCompatible_of_subset subset
        (queueSourcesCompatible_of_same_sources rfl rfl rfl hCompat0))
  exact ⟨hReach', hLive', uChecked, es, q', tagged', preReports, postReports, k, ipReports,
    checked, sized, live, quiet, sound, reports, refused⟩

end SyncReplayAndGuardedStep

#print axioms UdpConfiguredRel.check_sources_pending_step
#print axioms UdpConfiguredRel.check_sources_step
#print axioms UdpConfiguredRel.set_sources_empty_send
#print axioms udpConfiguredInv_valid_sync_step
#print axioms udpConfiguredRel_sync_steps
#print axioms sync_sockets_slow_udp_configured_return
#print axioms sync_sockets_slow_udp_configured_replay

end StackGlue.Poll
