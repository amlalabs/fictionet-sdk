import StackProofs.Top.Glue.PollUdpRetainedBundleDrain
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpSync

/-! Unconditional two-mode `Udp.check_sources`, `Layer.unblocked`, whole-call
`InterfaceOf.sync_sockets_slow` preservation on `RetainedUdpBundleRel`, and
`StagedUdpSyncBatchStepWhen` / `StagedUdpSyncBatchStepWhenSocket` discharges
with ZERO `AllFrontsFitBelow` and ZERO source-exclusion / `QueueSourcesCompatible`
premise (covering Location 1, Location 2, and bootstrap). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedLiveBundleSync

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSy (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native source recheck keeps every queued payload and its position while
updating the actual metadata ring and its source evidence. -/
theorem RetainedTxQueue.check_sources {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {cOld cNew : Cfg} (hOkNew : CfgOk cNew) (hBoot : cNew.boot = cOld.boot)
    {tx : Queue U P} {ports boots : List Udp.Host.ReceivePort} {pending : List Udp.Host.PendingSend}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (ht : RetainedTxQueue mem cOld ports boots tx pending es met pay)
    (ad : Addr) (reads : UdpEffect.ReadsAs mem.AddressListInst ad cNew.addrs) :
    ∃ tx' es' met',
      Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst tx cNew.s4 cNew.s6 ad = ok tx' ∧ tx'.len = tx.len ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx' es' met' pay ∧
      List.Forall₂ (RetainedSendOf cNew ports boots pay.val) es' pending := by
  obtain ⟨t', met', hCheck⟩ :=
    check_sources_loop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.AddressListInst hM cNew.s4 cNew.s6 ad cNew.addrs reads tx.start tx.len (Slice.len met)
      (by rw [slice_len_val]; exact ht.view.entries) (by rw [slice_len_val]; exact ht.view.room)
      (by rw [slice_len_val]; exact ht.view.start) (by rw [slice_len_val]; exact ht.view.fitsM)
      es ht.view.len.symm tx.len.val 0#usize tx.meta met (by simp) (by scalar_tac) ht.view.hmeta
      (by rw [slice_len_val]) (fun k hk _ => by rw [slice_len_val]; exact ht.view.slots k hk)
  have hex : ∀ k (hk : k < es.length), ∃ m', met'.val[(tx.start.val + k) % met.length]? = some m' ∧
      StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] m' := fun k hk => by
    have := hCheck.after k hk (Nat.zero_le _); rwa [slice_len_val] at this
  choose gM hgSlot hgRec using hex
  let es' := List.ofFn (fun i : Fin es.length => gM i.val i.isLt)
  have hEsLen : es'.length = es.length := by simp [es']
  have hLayout : UdpRing.Layout pay.length tx.tail.val (es'.map UdpQueue.run) := by
    have hRuns : es'.map UdpQueue.run = es.map UdpQueue.run := by
      apply List.ext_getElem (by simp [hEsLen])
      intro k hk1 _; simp only [List.getElem_map, es', List.getElem_ofFn]
      have ⟨hR, _⟩ := hgRec k (by simpa [hEsLen] using hk1); unfold UdpQueue.run; rw [hR]
    rw [hRuns]; exact ht.view.layout
  have hView' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      { tx with «meta» := t' } es' met' pay :=
    ⟨hCheck.metas, ht.view.hpay, hCheck.length ▸ ht.view.entries, (by rw [hEsLen]; exact ht.view.len),
      hCheck.length ▸ ht.view.room, hCheck.length ▸ ht.view.start,
      (fun k hk => by rw [hCheck.length]; simp only [es', List.getElem_ofFn]; exact hgSlot k (hEsLen ▸ hk)),
      hLayout, ht.view.fitsP, hCheck.length ▸ ht.view.fitsM⟩
  have hQCall : Queue.check_sources mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      mem.AddressListInst tx cNew.s4 cNew.s6 ad = ok { tx with «meta» := t' } := by
    unfold Queue.check_sources; simp only [ht.view.hmeta, bind_ok, hCheck.call]
  have hSends' : List.Forall₂ (RetainedSendOf cNew ports boots pay.val) es' pending := by
    rw [List.forall₂_iff_get]
    refine ⟨hEsLen.trans (List.Forall₂.length_eq ht.sends), fun k hk1 hk2 => ?_⟩
    have hkOld : k < es.length := hEsLen ▸ hk1
    have hOld := (List.forall₂_iff_get.mp ht.sends).2 k hkOld hk2
    have hRecK : StrictRechecked cNew.s4 cNew.s6 cNew.addrs es[k] (es'[k]'hk1) := by
      simpa only [es', List.getElem_ofFn] using hgRec k hkOld
    exact hOld.recheck hOkNew hBoot hRecK
  exact ⟨_, es', met', hQCall, rfl, hView', hSends'⟩

/-- Per-row `Socket.check_source` update on a live `RetainedRow`: rechecks all
entries via `check_sources_loop_spec` and `RetainedSendOf.recheck` without any
`QueueSourcesCompatible` hypothesis. -/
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
  obtain ⟨es, met, pay, ht⟩ := hRow.tx
  obtain ⟨tx', es', met', hQCall, hLength, hView', hSends'⟩ :=
    ht.check_sources hM hOkNew hBoot ad reads
  obtain ⟨esR, metR, payR, hrq⟩ := hRow.rx
  have build : ∀ (sOut : Socket U P),
      sOut.port = sock.port → sOut.address = sock.address → sOut.remote = sock.remote →
      sOut.rx = sock.rx → sOut.deferred = sock.deferred → sOut.bootstrap = sock.bootstrap →
      sOut.wait_v6 = sock.wait_v6 → sOut.tx = tx' →
      sOut.port = sock.port ∧ sOut.address = sock.address ∧ sOut.remote = sock.remote ∧
      sOut.rx = sock.rx ∧ sOut.deferred = sock.deferred ∧ sOut.bootstrap = sock.bootstrap ∧
      sOut.wait_v6 = sock.wait_v6 ∧ sOut.tx.len = sock.tx.len ∧
      RetainedRow mem cNew q ups j sOut pending := by
    intro sOut hp ha hr hrx hd hb hw htxEq
    have hpo : portOfSock sOut = portOfSock sock := by simp [portOfSock, hp, ha, hr]
    have hent : heldOfEntry sOut payR.val = heldOfEntry sock payR.val := by
      funext m; simp [heldOfEntry, hpo, hp]
    exact ⟨hp, ha, hr, hrx, hd, hb, hw, htxEq ▸ hLength,
      ⟨by rw [hRow.handle, hp, hpo],
       ⟨esR, metR, payR, ⟨by rw [hrx]; exact hrq.view, hCap ▸ hrq.cap, hrq.datagrams,
         fun e => hrq.unbound (by rw [← hp]; exact e),
         fun e => by rw [hent, hpo]; exact hrq.held (by rw [← hp]; exact e)⟩⟩,
       ⟨es', met', pay, ⟨by rw [htxEq]; exact hView', hCap ▸ ht.cap, hSends'⟩⟩⟩⟩
  rcases ha : sock.address with _ | a'
  · let sOut : Socket U P :=
      { sock with
        address := none,
        checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 (Array.repeat 4#usize 0#u8)),
        checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 (Array.repeat 16#usize 0#u8)),
        tx := tx' }
    exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut],
      by simpa [ha] using build sOut rfl ha.symm rfl rfl rfl rfl rfl rfl⟩
  · rcases a' with o | o
    · let sOut : Socket U P :=
        { sock with
          checked4 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V4 o),
          checked6 := .Unchecked,
          tx := tx' }
      exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut],
        by simpa [ha] using build sOut rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · let sOut : Socket U P :=
        { sock with
          checked4 := .Unchecked,
          checked6 := UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs (.V6 o),
          tx := tx' }
      exact ⟨sOut, by unfold Socket.check_source; simp [ha, UdpEffect.check_eq reads, hQCall, sOut],
        by simpa [ha] using build sOut rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- Fixpoint loop replay of `Udp.check_sources_loop` lifting
`RetainedUdpNormalBody` directly from `cOld` to `cNew` with ZERO
`QueueSourcesCompatible` hypothesis. -/
private theorem check_sources_loop_retained_body {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRowsSy mem)) (hRows : RowsOk (uRowsSy mem))
    {cOld cNew : Cfg} {n : Usize} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)} (base : UdpState)
    (hOkNew : CfgOk cNew) (hCap : cNew.cap = cOld.cap) (hEph : cNew.ephemeralKey = cOld.ephemeralKey)
    (hSlots : cNew.slotCount = cOld.slotCount) (hBoot : cNew.boot = cOld.boot)
    (hS4 : base.source4 = cNew.s4) (hS6 : base.source6 = cNew.s6) (hZ4 : base.size4_max = cNew.z4)
    (hZ6 : base.size6_max = cNew.z6) (hReads : UdpEffect.ReadsAs mem.AddressListInst base.addresses cNew.addrs)
    (hNotUnfit : base.send_error = none ∨ base.send_error_at ≠ UNFIT) :
    ∀ t i out, Udp.check_sources_loop mem t cNew.s4 cNew.s6 base.addresses n i = ok out →
      (∀ j sock, j.val < n.val → (uRowsSy mem).row t j = ok (some sock) →
        RetainedRow mem (if j.val < i.val then cNew else cOld) q.udp ups j sock (pendingAtRow j tagged)) →
      (∀ j, j.val < n.val → (uRowsSy mem).row t j = ok none →
        pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (uRowsSy mem).count t = ok n → Udp.Host.udpSlotCount (uRowsSy mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsSy mem).row t j = ok (some sj) →
        (uRowsSy mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k => (tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none))).Perm q.udp.sending →
      (∀ j : Usize, n.val ≤ j.val → handlePort ups j = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      q.agrees → tagged.map Prod.snd = q.pending →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsSy mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsSy mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      RetainedUdpNormalBody mem cNew { base with rows := out } q ups n tagged := by
  apply Udp.check_sources_loop.fixpoint_induct mem cNew.s4 cNew.s6 base.addresses n
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      (∀ j sock, j.val < n.val → (uRowsSy mem).row t j = ok (some sock) →
        RetainedRow mem (if j.val < i.val then cNew else cOld) q.udp ups j sock (pendingAtRow j tagged)) →
      (∀ j, j.val < n.val → (uRowsSy mem).row t j = ok none →
        pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (uRowsSy mem).count t = ok n → Udp.Host.udpSlotCount (uRowsSy mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsSy mem).row t j = ok (some sj) →
        (uRowsSy mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k => (tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none))).Perm q.udp.sending →
      (∀ j : Usize, n.val ≤ j.val → handlePort ups j = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      q.agrees → tagged.map Prod.snd = q.pending →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsSy mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsSy mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      RetainedUdpNormalBody mem cNew { base with rows := out } q ups n tagged)
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run hFifo hNone hCnt hSlotsT hPorts hNodup hApart hHeld hErrs hSent hPerm hFar hBootT hBootM hEphT hAg hQm hHeads hTails hTagP hEmptyR
    dsimp only at run; split at run
    · rename_i hlt
      obtain ⟨⟨o, back⟩, hrm, run⟩ := Library.bind_ok_inv run
      obtain ⟨t2, hupd, run⟩ := Library.bind_ok_inv run; obtain ⟨i1, hi1, run⟩ := Library.bind_ok_inv run
      obtain ⟨v1, hv1, hv1Val⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (hv1.symm.trans hi1)
      have hi1Val : i1.val = i.val + 1 := by rw [hv1Val]; rfl
      cases o with
      | none =>
        cases Library.ok_inj hupd; rw [hRows.none_back t i back hrm] at run
        obtain ⟨_, _, hreadI, hmutI⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmutI.symm.trans hrm)).1
        refine ih t i1 out run (fun j sj hj hrowj => ?_) hNone hCnt hSlotsT hPorts hNodup hApart hHeld hErrs hSent hPerm hFar hBootT hBootM hEphT hAg hQm hHeads hTails hTagP hEmptyR
        by_cases hjlt : j.val < i.val
        · have hjlt1 : j.val < i1.val := by omega
          simpa only [hjlt1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
        · by_cases hjeq : j = i
          · subst hjeq; rw [hreadI] at hrowj; cases Library.ok_inj hrowj
          · have hnot1 : ¬ j.val < i1.val := by intro h; exact hjeq (UScalar.eq_of_val_eq (by omega))
            simpa only [hnot1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
      | some sock =>
        obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
        obtain ⟨_, _, hread, hmut⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        have hRowI := hFifo i sock hlt hread; simp only [lt_irrefl, ↓reduceIte] at hRowI
        obtain ⟨sockSim, hckSim, hPt, hAd, hRm, _, _, hBs, hW6, hTxL, hRowNew⟩ :=
          socket_check_source_retained_live hM hOkNew hCap hBoot hRowI base.addresses hReads
        obtain rfl := Library.ok_inj (hck.symm.trans hckSim)
        have hwrit := hRows.law.write t i sock back hrm sock'
        have hpo : portOfSock sock' = portOfSock sock := by simp [portOfSock, hPt, hAd, hRm]
        refine ih (back (some sock')) i1 out run ?_ ?_ (hwrit.count.trans hCnt)
          ((udpSlotCount_row_mut (uRowsSy mem) hRows hCnt hread hrm).trans hSlotsT) ?_ hNodup ?_ hHeld hErrs hSent hPerm hFar ?_ hBootM hEphT hAg hQm ?_ hTails ?_ ?_
        · intro j sj hj hrowj; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj
            have hj1 : j.val < i1.val := by omega
            simpa only [hj1, ↓reduceIte] using hRowNew
          · rw [ite_eq_right e] at hrowj
            by_cases hjlt : j.val < i.val
            · have hj1 : j.val < i1.val := by omega
              simpa only [hj1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
            · have hnot1 : ¬ j.val < i1.val := by intro h; exact e (UScalar.eq_of_val_eq (by omega))
              simpa only [hnot1, ↓reduceIte] using (by simpa only [hjlt, ↓reduceIte] using hFifo j sj hj hrowj)
        · intro j hj hrowj; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; simp at hrowj
          · rw [ite_eq_right e] at hrowj; exact hNone j hj hrowj
        · intro p; rw [hPorts p]; constructor
          · rintro ⟨j, sj, hb, rfl⟩; by_cases e : j = i
            · subst e; have hbr := hb.row; rw [hread, ok.injEq, Option.some.injEq] at hbr; subst sj
              exact ⟨j, sock', ⟨hb.lt, by rw [hwrit.rows j]; simp, by rw [hPt]; exact hb.bound⟩, hpo.symm⟩
            · exact ⟨j, sj, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right e]; exact hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨j, sj, hb, rfl⟩; have hr := hb.row; rw [hwrit.rows j] at hr
            by_cases e : j = i
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
              exact ⟨j, sock, ⟨hb.lt, hread, by rw [← hPt]; exact hb.bound⟩, hpo⟩
            · rw [ite_eq_right e] at hr; exact ⟨j, sj, ⟨hb.lt, hr, hb.bound⟩, rfl⟩
        · intro j k sj sk hj hk hsj hsk hpj hpk hjk; rw [hwrit.rows j] at hsj; rw [hwrit.rows k] at hsk
          by_cases ej : j = i <;> by_cases ek : k = i
          · exact absurd (ej.trans ek.symm) hjk
          · subst ej; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsj; subst sj; rw [ite_eq_right ek] at hsk; rw [hpo]
            exact hApart j k sock sk hj hk hread hsk (by rw [← hPt]; exact hpj) hpk hjk
          · subst ek; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsk; subst sk; rw [ite_eq_right ej] at hsj; rw [hpo]
            exact hApart j k sj sock hj hk hsj hread hpj (by rw [← hPt]; exact hpk) hjk
          · rw [ite_eq_right ej] at hsj; rw [ite_eq_right ek] at hsk; exact hApart j k sj sk hj hk hsj hsk hpj hpk hjk
        · refine ⟨hBootT.mode, fun p => ⟨fun hp => ?_, fun ⟨j, sj, hb, hp⟩ => ?_⟩, fun j sj hj hrowj hAcq => ?_⟩
          · obtain ⟨j, sj, hb, rfl⟩ := (hBootT.ports p).mp hp; by_cases e : j = i
            · subst e; have hbr := hb.row; rw [hread, ok.injEq, Option.some.injEq] at hbr; subst sj
              exact ⟨j, sock', ⟨hb.lt, by rw [hwrit.rows j]; simp, by rw [hPt]; exact hb.bound, by rw [hBs]; exact hb.acquiring, hb.boot⟩, hpo.symm⟩
            · exact ⟨j, sj, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right e]; exact hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · subst hp; have hr := hb.row; rw [hwrit.rows j] at hr; by_cases e : j = i
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
              exact (hBootT.ports (portOfSock sock')).mpr ⟨j, sock, ⟨hb.lt, hread, by rw [← hPt]; exact hb.bound, by rw [← hBs]; exact hb.acquiring, hb.boot⟩, hpo⟩
            · rw [ite_eq_right e] at hr; exact (hBootT.ports (portOfSock sj)).mpr ⟨j, sj, ⟨hb.lt, hr, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rw [hwrit.rows j] at hrowj; by_cases e : j = i
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hrowj; subst sj
              have hb := hBootT.acquiring j sock hj hread (by rw [← hBs]; exact hAcq)
              exact ⟨by rw [hPt]; exact hb.port_ne, by rw [hAd]; exact hb.address, by rw [hRm]; exact hb.remote⟩
            · rw [ite_eq_right e] at hrowj; exact hBootT.acquiring j sj hj hrowj hAcq
        · intro j sj hj hrowj hne; rw [hwrit.rows j] at hrowj; by_cases e : j = i
          · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hW6]; exact hHeads j sock hj hread (by rw [← hTxL]; exact hne)
          · rw [ite_eq_right e] at hrowj; exact hHeads j sj hj hrowj hne
        · intro e he; obtain ⟨hlt', s0, hr0⟩ := hTagP e he; refine ⟨hlt', ?_⟩; rw [hwrit.rows e.1]
          by_cases hE : e.1 = i
          · rw [ite_eq_left hE]; exact ⟨sock', rfl⟩
          · rw [ite_eq_right hE]; exact ⟨s0, hr0⟩
        · intro j sj hj hrowj h0; rw [hwrit.rows j] at hrowj; by_cases e : j = i
          · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hrowj; subst sj
            rw [hW6]; exact hEmptyR j sock hj hread (by rw [← hTxL]; exact h0)
          · rw [ite_eq_right e] at hrowj; exact hEmptyR j sj hj hrowj h0
    · rename_i hge; cases Library.ok_inj run
      have hAll : ∀ j : Usize, j.val < n.val → j.val < i.val := by intro j hj; scalar_tac
      exact
        { config := ⟨hS4, hS6, hZ4, hZ6, hReads, hNotUnfit, hOkNew⟩
          bootstrapMode := hBootM.trans hBoot.symm
          ephemeral := ⟨hEphT.1.trans hEph.symm, hEphT.2⟩
          count := hCnt, slots := hSlotsT.trans hSlots.symm, ports := hPorts, nodup := hNodup,
          apart := hApart, heldPorts := hHeld, errs := hErrs, sentBound := hSent, perm := hPerm,
          far := hFar,
          boot := ⟨hBoot.symm ▸ hBootT.mode, fun p => by
              have hp := hBootT.ports p
              exact ⟨fun hIn => let ⟨j, sk, hb, heq⟩ := hp.mp hIn
                       ⟨j, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hBoot.symm ▸ hb.boot⟩, heq⟩,
                     fun ⟨j, sk, hb, heq⟩ => hp.mpr ⟨j, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hBoot ▸ hb.boot⟩, heq⟩⟩,
            fun j sk hj hR hAcq => hBootT.acquiring j sk hj hR hAcq⟩,
          agrees := hAg, queueMap := hQm, heads := hHeads, emptyRow := hNone,
          fifo := fun j sock hj hR => by have h := hFifo j sock hj hR; simpa only [hAll j hj, ↓reduceIte] using h,
          tailsReady := hTails, tagPresent := hTagP, emptyReady := hEmptyR }

/-- Unconditional `Udp.check_sources` discharge from `HasRetainedPendingSources`
and `notUnfit`: lands in `.synced (.normal ...)` at `lvNew` with `[.refresh lvNew]`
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
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.check_sources mem s = ok s') :
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := (cfgWithLive c₀ q.live).z4, z6 := (cfgWithLive c₀ q.live).z6 }
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [.refresh lvNew]) { q with live := some lvNew } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh lvNew]) h ∧
    RetainedUdpNormalBody mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged ∧
    (s'.send_error = none ∨ s'.send_error_at ≠ UNFIT) ∧
    s'.send_error = s.send_error := by
  intro lvNew
  obtain ⟨p, rfl, rfl, rfl, sm⟩ := hPend
  have rows := udpRowsOkOfLawful hRows; have hM' := UdpLayerRfc.Lawful.of_chain hM
  let sOld : UdpState := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
  have body : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) sOld q.res (ups (projectUdpHistory h)) n tagged := by
    cases sm with
    | normal _ b => exact b
    | unfit _ err atU _ _ _ _ => cases notUnfit with | inl h0 => rw [err] at h0; cases h0 | inr hne => exact (hne atU).elim
  unfold Udp.check_sources at run
  obtain ⟨s4', hs4', run⟩ := Library.bind_ok_inv run; obtain ⟨cnt, hcnt, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hloop, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run
  have hs4eq : s4' = UdpEffect.source4Of p.raw4 p.targetAddrs := by
    rw [p.src4Eq, p.addrsEq, UdpEffect.source4_of_eq p.readsTarget] at hs4'; exact (Library.ok_inj hs4').symm
  obtain rfl := Library.ok_inj (hcnt.symm.trans body.count); subst s4'
  have hCNewEq : cfgWithLive c₀ (some lvNew) =
      { cfgWithLive c₀ q.live with s4 := UdpEffect.source4Of p.raw4 p.targetAddrs, s6 := p.raw6, addrs := p.targetAddrs } := by
    cases hql : q.live <;> simp only [lvNew, hql, cfgWithLive]
  let cNew := cfgWithLive c₀ (some lvNew)
  let base : UdpState := { s with source4 := cNew.s4 }
  have hBody' := check_sources_loop_retained_body hM' hRows rows base (hCNewEq ▸ p.targetOk)
    (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq])
    rfl (by dsimp only [base]; rw [p.src6Eq, hCNewEq]) (by dsimp only [base]; exact body.config.size4_max)
    (by dsimp only [base]; exact body.config.size6_max) (by dsimp only [base]; rw [p.addrsEq, hCNewEq]; exact p.readsTarget)
    notUnfit s.rows 0#usize out
    (by dsimp only [base, cNew, lvNew]; rw [hCNewEq]; dsimp only; rw [← p.src6Eq]; exact hloop)
    (fun j sj hj hr => by
      have h0 : ¬ j.val < (0#usize).val := by scalar_tac
      simpa only [h0, ↓reduceIte] using body.fifo j sj hj hr)
    body.emptyRow body.count body.slots body.ports body.nodup body.apart body.heldPorts
    body.errs body.sentBound body.perm body.far body.boot body.bootstrapMode
    body.ephemeral body.agrees body.queueMap body.heads body.tailsReady body.tagPresent body.emptyReady
  obtain ⟨hRun', hKept'⟩ := retainedUdpForm_refresh_step lvNew rel.run rel.kept
  have hOutEq : ({ base with rows := out } : UdpState) = { s with rows := out, source4 := UdpEffect.source4Of p.raw4 p.targetAddrs } := by
    dsimp only [base, cNew, lvNew]; rw [hCNewEq]
  rw [hOutEq] at hBody'
  exact ⟨hRun', hKept', hBody', notUnfit, rfl⟩

/-- Native `Layer.unblocked` preserves `RetainedUdpBundleState` directly via
`clear_deferred_loop_spec`. -/
theorem RetainedUdpBundleState.unblocked_step
    {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (hRows : RowsLawful (uRowsSy mem))
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' ∧
      RetainedUdpBundleState mem c₀ facts₀ n s' l h q tagged ∧
      s'.send_error = s.send_error := by
  have rows := udpRowsOkOfLawful hRows
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], st, rfl⟩
  · obtain ⟨rows', cl⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows (by simp) (by scalar_tac) st.body.count
    let next : UdpState := { s with rows := rows', deferred_at := core.num.U64.MAX }
    have hClear : Udp.clear_deferred mem s = ok next := by
      unfold Udp.clear_deferred; simp [st.body.count, cl.loop, next]
    have hRowSome : ∀ {i sk}, i.val < n.val → (uRowsSy mem).row rows' i = ok (some sk) →
        ∃ sock, (uRowsSy mem).row s.rows i = ok (some sock) ∧ sk = { sock with deferred := false } := by
      intro i sk hi hR
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      cases old with
      | none => rw [(cl.after i (by scalar_tac) hi).1 acc.row] at hR; cases Library.ok_inj hR
      | some sock =>
        rw [(cl.after i (by scalar_tac) hi).2 sock acc.row] at hR
        exact ⟨sock, acc.row, (Option.some.inj (Library.ok_inj hR)).symm⟩
    have hRowNone : ∀ {i}, i.val < n.val → (uRowsSy mem).row rows' i = ok none →
        (uRowsSy mem).row s.rows i = ok none := by
      intro i hi hR
      obtain ⟨old, _, acc⟩ := rows.law.agree s.rows i
      cases old with
      | none => exact acc.row
      | some sock => rw [(cl.after i (by scalar_tac) hi).2 sock acc.row] at hR; cases Library.ok_inj hR
    have body' : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) next q.res (ups (projectUdpHistory h)) n tagged :=
      { config := st.body.config, bootstrapMode := st.body.bootstrapMode, ephemeral := st.body.ephemeral,
        count := cl.row_count, slots := cl.slots.trans st.body.slots,
        ports := fun p => by
          rw [st.body.ports p]; constructor
          · rintro ⟨i, sk, hb, rfl⟩
            exact ⟨i, { sk with deferred := false },
              ⟨hb.lt, (cl.after i (by scalar_tac) hb.lt).2 sk hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨i, sk, hb, rfl⟩
            obtain ⟨orig, hOrig, rfl⟩ := hRowSome hb.lt hb.row
            exact ⟨i, orig, ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩
        nodup := st.body.nodup,
        apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
          obtain ⟨oi, hOi, rfl⟩ := hRowSome hi hRi
          obtain ⟨oj, hOj, rfl⟩ := hRowSome hj hRj
          exact st.body.apart i j oi oj hi hj hOi hOj hPi hPj hNe
        heldPorts := st.body.heldPorts, errs := st.body.errs, sentBound := st.body.sentBound,
        perm := st.body.perm, far := st.body.far,
        boot := ⟨st.body.boot.mode, fun p => by
            rw [st.body.boot.ports p]; constructor
            · rintro ⟨i, sk, hb, rfl⟩
              exact ⟨i, { sk with deferred := false },
                ⟨hb.lt, (cl.after i (by scalar_tac) hb.lt).2 sk hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
            · rintro ⟨i, sk, hb, rfl⟩
              obtain ⟨orig, hOrig, rfl⟩ := hRowSome hb.lt hb.row
              exact ⟨i, orig, ⟨hb.lt, hOrig, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
          fun i sk hi hR hAcq => by
            obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR
            have hb := st.body.boot.acquiring i orig hi hOrig hAcq
            exact ⟨hb.port_ne, hb.address, hb.remote⟩⟩,
        agrees := st.body.agrees, queueMap := st.body.queueMap,
        heads := fun i sk hi hR hNe => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR; exact st.body.heads i orig hi hOrig hNe
        emptyRow := fun i hi hN => st.body.emptyRow i hi (hRowNone hi hN),
        fifo := fun i sk hi hR => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR
          have r0 := st.body.fifo i orig hi hOrig
          obtain ⟨esR, metR, payR, hrq⟩ := r0.rx
          exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩, r0.tx⟩
        tailsReady := st.body.tailsReady,
        tagPresent := fun e he => by
          obtain ⟨hi, orig, hOrig⟩ := st.body.tagPresent e he
          exact ⟨hi, { orig with deferred := false }, (cl.after e.1 (by scalar_tac) hi).2 orig hOrig⟩
        emptyReady := fun i sk hi hR h0 => by
          obtain ⟨orig, hOrig, rfl⟩ := hRowSome hi hR; exact st.body.emptyReady i orig hi hOrig h0 }
    exact ⟨next, by simp [quiet, hClear], ⟨st.run, st.kept, st.notUnfit, body', st.slotSound⟩, rfl⟩

/-- The ordered UDP report traces from a single successful native slow socket
sync. Both drains share the same native factorization and the exact size
write separates them. -/
structure RetainedUdpSyncReportReceipt
    {R MB : Usize} {TM TE UE B G C O : Type}
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    (addrs' : Addr) (uPre uSized uDrained uChecked : UdpState)
    (tMtu : fictionet_layer_tcp.Tcp TM B G C O)
    (preReports postReports : List Ab) : Prop where
  ran : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss'
  steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
  readsAddresses : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst
    addrs' (addressListsOf s.stack.addresses)
  preDrain : UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
    { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
    uPre preReports
  postDrain : UdpSendErrorDrainReports udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now
    uSized uDrained postReports
  udpUnblocked : (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked = ok ss'.udp.udp

/-- Preserve the retained history through an actual slow socket sync and
expose its exact pre-size and post-size report traces. The lists in the native
receipt are the same lists appended to the retained pull history. -/
theorem retainedUdpBundleRel_sync_sockets_slow_ordered_reports
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ es preReports postReports addrs' uPre uSized uDrained uChecked tMtu,
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked
        tMtu preReports postReports ∧
      RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ es) (h ++ pullHistoryOfReports (preReports ++ postReports)) ∧
      ss'.udp.udp.send_error = none := by
  obtain ⟨q0, tagged0, st0⟩ := rel
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have hReads := addresses ss.udp.udp.addresses s.stack.addresses addrs' steps.setAddresses
  have hOk := sources.targetCfgOk st0.body.config.cfg_ok.min_receive_buffer
  have pair := steps.unblocked s.stack.turn initControl.holder
  obtain ⟨relSrc, hPendSrc⟩ := st0.toSyncRel.set_sources_pending (.normal st0.notUnfit st0.body) hReads hOk
  obtain ⟨esPre, qPre, taggedPre, preRep, preTrace, relPre, hPendPreFn, _, _, hIdlePre, hSlotPreFn⟩ :=
    relSrc.drain_send_errors_ordered storage.rows hSendFacts steps.preDrain
  have hPendPre := hPendPreFn _ _ _ hPendSrc
  have hSlotPre : qPre.res.ReportSlotSound := by
    cases hErr0 : ss.udp.udp.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePre hErr0; rw [hQEq]; exact st0.slotSound
    | some _ => exact hSlotPreFn (by rw [hErr0]; simp)
  obtain ⟨relSized, hPendSizedFn⟩ :=
    relPre.set_sizes_step s.stack.sizes.1 s.stack.sizes.2 (udpRowsOkOfLawful storage.rows) (Or.inl steps.preDrainEmpty) steps.setSizes
  have hPendSized := hPendSizedFn _ _ _ hPendPre
  obtain ⟨esPost, qDrained, taggedDrained, postRep, postTrace, relDrained, hPendDrainedFn, _, _, hIdlePost, hSlotDrainedFn⟩ :=
    relSized.drain_send_errors_ordered storage.rows hSendFacts steps.postDrain
  have hPendDrained := hPendDrainedFn _ _ _ hPendSized
  have hSlotDrained : qDrained.res.ReportSlotSound := by
    cases hErrS : uSized.send_error with
    | none => obtain ⟨_, _, hQEq, _, _⟩ := hIdlePost hErrS; rw [hQEq]; exact hSlotPre
    | some _ => exact hSlotDrainedFn (by rw [hErrS]; simp)
  obtain ⟨hRunChk, hKeptChk, bodyChk, hNUChk, hErrChk⟩ :=
    relDrained.check_sources_pending_step storage.metas storage.rows hPendDrained (Or.inl steps.postDrainEmpty) steps.checkSources
  have hChkNone : uChecked.send_error = none := hErrChk.trans steps.postDrainEmpty
  let stChk : RetainedUdpBundleState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uChecked _ _ _ taggedDrained :=
    ⟨hRunChk, hKeptChk, hNUChk, bodyChk, hSlotDrained⟩
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, initControl.holder⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨u, udpUnblocked, pair⟩ := Library.bind_ok_inv pair
  have sameUdp : u = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  obtain ⟨released, unblock, stRel, errRel⟩ := stChk.unblocked_step storage.rows
  have sameReleased : released = u := Library.ok_inj (unblock.symm.trans udpUnblocked)
  rw [sameReleased, sameUdp] at stRel errRel
  refine ⟨esPre ++ .configured (.configure ((UdpLiveCfg.ofCfg (cfgWithLive c₀ qPre.live)).withSizes s.stack.sizes.1 s.stack.sizes.2)) ::
      esPost ++ [.refresh
        { s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
          s6 := s.stack.sources.2, addrs := addressListsOf s.stack.addresses,
          z4 := (cfgWithLive c₀ qDrained.live).z4, z6 := (cfgWithLive c₀ qDrained.live).z6 }],
    preRep, postRep, addrs', uPre, uSized, uDrained, uChecked, tMtu,
    ⟨run, steps, hReads, preTrace, postTrace, sameUdp ▸ udpUnblocked⟩, ?_, errRel.trans hChkNone⟩
  exact ⟨_, taggedDrained, by
    simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using stRel⟩

/-- **Unconditional whole-call `InterfaceOf.sync_sockets_slow` preservation on
`RetainedUdpBundleRel`**: requires ONLY `storage`, `addresses`,
`hSendFacts : facts₀.sendFacts = sendFactsOf c₀`, `sources : StackUdpSourcesValid s.stack`,
and live `RetainedUdpBundleRel` — ZERO `AllFrontsFitBelow`, ZERO
`QueueSourcesCompatible`, and ZERO source-exclusion premise. -/
theorem retainedUdpBundleRel_sync_sockets_slow
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (sources : StackUdpSourcesValid s.stack)
    (rel : RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ es preReports postReports,
      RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss'.udp.udp
        (l ++ es) (h ++ pullHistoryOfReports (preReports ++ postReports)) ∧
      ss'.udp.udp.send_error = none := by
  obtain ⟨es, preReports, postReports, _, _, _, _, _, _, _, related, noError⟩ :=
    retainedUdpBundleRel_sync_sockets_slow_ordered_reports storage addresses hSendFacts sources rel run
  exact ⟨es, preReports, postReports, related, noError⟩

/-- **Unconditional `StagedUdpSyncBatchStepWhen` discharge** over
`RetainedUdpBundleRel`: needs ONLY `StackUdpSourcesValid` (ZERO `AllFrontsFitBelow`,
ZERO `QueueSourcesCompatible`, ZERO source-exclusion, ZERO socket-count restriction). -/
theorem stagedUdpSyncBatchStep_of_retained
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    StagedUdpSyncBatchStepWhen (R := R) (MB := MB) tcp udp StackUdpSourcesValid
      (RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) := by
  intro s ss ss' history _ _ sources ⟨log, rel⟩ ran
  obtain ⟨es, preRep, postRep, rel', _⟩ :=
    retainedUdpBundleRel_sync_sockets_slow storage addresses hSendFacts sources rel ran
  exact ⟨preRep ++ postRep, log ++ es, rel'⟩

/-- **Unconditional `StagedUdpSyncBatchStepWhenSocket` discharge** over
`RetainedUdpBundleRel` (feeds Location 1, Location 2, and bootstrap in
`RouteLifecycleBatchLaws.udpSyncBatch` directly). -/
theorem stagedUdpSyncBatchStepWhenSocket_of_retained
    {R MB : Usize} {TM TE UE B G C O : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (addresses : UdpAddressesLawful udp)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st _ => StackUdpSourcesValid st)
      (RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) :=
  StagedUdpSyncBatchStepWhen.toSocket (stagedUdpSyncBatchStep_of_retained storage addresses hSendFacts)

end RetainedLiveBundleSync

#print axioms RetainedUdpSyncRel.check_sources_pending_step
#print axioms RetainedUdpBundleState.unblocked_step
#print axioms retainedUdpBundleRel_sync_sockets_slow_ordered_reports
#print axioms retainedUdpBundleRel_sync_sockets_slow
#print axioms stagedUdpSyncBatchStep_of_retained
#print axioms stagedUdpSyncBatchStepWhenSocket_of_retained

end StackGlue.Poll
