import StackProofs.Top.Glue.PollUdpRetainedSourceNativeRow

/-! Whole-table native retained-source readback for `Udp.check_sources` at the
drained configured relation and at the drained `InterfaceOf.sync_sockets_slow`
boundary, without assuming `QueueSourcesCompatible` at the target. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSourceTableReadback

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRet (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Whole-table readback for `Udp.check_sources` at the drained configured
relation, carrying exact target configuration, preserved pending identity and
resolution, and per-row `RetainedRowReceipt` without `QueueSourcesCompatible`. -/
structure RetainedCheckSourcesReceipt (mem : memory.Memory UM U P Rows Addr)
    (cOld cNew : Cfg) (s s' : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  cNewCap : cNew.cap = cOld.cap
  cNewEph : cNew.ephemeralKey = cOld.ephemeralKey
  cNewSlots : cNew.slotCount = cOld.slotCount
  cNewBoot : cNew.boot = cOld.boot
  cNewZ4 : cNew.z4 = cOld.z4
  cNewZ6 : cNew.z6 = cOld.z6
  config : SimConfig mem cNew s'.source4 s'.source6 s'.size4_max s'.size6_max
    s'.addresses s'.send_error s'.send_error_at
  turnEq : s'.turn = s.turn
  chosenEq : s'.chosen = s.chosen
  deferredAtEq : s'.deferred_at = s.deferred_at
  sendErrorEq : s'.send_error = s.send_error
  sendErrorAtEq : s'.send_error_at = s.send_error_at
  bootstrapEq : s'.bootstrap = s.bootstrap
  bootstrapMode : s'.bootstrap.mode = cNew.boot
  tooBigEq : s'.too_big = s.too_big
  ephemeral : s'.ephemeral_key = cNew.ephemeralKey ∧ s'.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64
  count : (uRowsRet mem).count s'.rows = ok n
  slots : Udp.Host.udpSlotCount (uRowsRet mem) s'.rows = cNew.slotCount
  ports : ∀ p, p ∈ q.udp.host.ports ↔ ∃ j sock, BoundAt mem s'.rows n j sock ∧ p = portOfSock sock
  nodup : q.udp.host.ports.Nodup
  apart : ∀ j k sj sk, j.val < n.val → k.val < n.val →
    (uRowsRet mem).row s'.rows j = ok (some sj) → (uRowsRet mem).row s'.rows k = ok (some sk) →
    sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k → ¬ (portOfSock sj).Overlaps (portOfSock sk)
  heldPorts : ∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports
  errs : q.udp.errors = (match s'.send_error with | none => [] | some f => [ipSendRefusalOf f])
  sentBound : q.udp.errors.length ≤ q.udp.host.sent
  perm : ((List.range n.val).flatMap (fun k =>
    tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm q.udp.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem cNew s'.rows q.udp.host.bootstrap n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  heads : ResolutionHeads mem s'.rows n (fun j => (pendingAtRow j tagged).head?)
  tailsReady : ∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready
  tagPresent : ∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsRet mem).row s'.rows e.1 = ok (some sock)
  emptyReady : ∀ j sock, j.val < n.val → (uRowsRet mem).row s'.rows j = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None
  rowNone : ∀ j, j.val < n.val → (uRowsRet mem).row s'.rows j = ok none →
    (uRowsRet mem).row s.rows j = ok none ∧
    pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort
  rowSome : ∀ j sock', j.val < n.val → (uRowsRet mem).row s'.rows j = ok (some sock') →
    ∃ sock, (uRowsRet mem).row s.rows j = ok (some sock) ∧
      RetainedRowReceipt mem cOld cNew q.udp ups j sock sock' (pendingAtRow j tagged)

private theorem check_sources_loop_retained_receipt {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRowsRet mem)) (hRows : RowsOk (uRowsRet mem))
    {cOld cNew : Cfg} {n : Usize} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)} (base : UdpState)
    (hOkOld : CfgOk cOld) (hOkNew : CfgOk cNew)
    (hCap : cNew.cap = cOld.cap) (hEph : cNew.ephemeralKey = cOld.ephemeralKey)
    (hSlots : cNew.slotCount = cOld.slotCount) (hBoot : cNew.boot = cOld.boot)
    (hZ4Eq : cNew.z4 = cOld.z4) (hZ6Eq : cNew.z6 = cOld.z6)
    (hS4 : base.source4 = cNew.s4) (hS6 : base.source6 = cNew.s6)
    (hZ4 : base.size4_max = cNew.z4) (hZ6 : base.size6_max = cNew.z6)
    (hReads : UdpEffect.ReadsAs mem.AddressListInst base.addresses cNew.addrs)
    (hNotUnfit : base.send_error = none ∨ base.send_error_at ≠ UNFIT)
    (rows0 : Rows) :
    ∀ t i out, Udp.check_sources_loop mem t cNew.s4 cNew.s6 base.addresses n i = ok out →
      (∀ j, j.val < n.val → i.val ≤ j.val → (uRowsRet mem).row t j = (uRowsRet mem).row rows0 j) →
      (∀ j, j.val < n.val → j.val < i.val → (uRowsRet mem).row t j = ok none →
        (uRowsRet mem).row rows0 j = ok none ∧ pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (∀ j sock', j.val < n.val → j.val < i.val → (uRowsRet mem).row t j = ok (some sock') →
        ∃ sock, (uRowsRet mem).row rows0 j = ok (some sock) ∧
          RetainedRowReceipt mem cOld cNew q.udp ups j sock sock' (pendingAtRow j tagged)) →
      (∀ j sock, j.val < n.val → i.val ≤ j.val → (uRowsRet mem).row t j = ok (some sock) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          cOld q.udp ups j sock ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken)) →
      (∀ j, j.val < n.val → i.val ≤ j.val → (uRowsRet mem).row t j = ok none →
        pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (uRowsRet mem).count t = ok n → Udp.Host.udpSlotCount (uRowsRet mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsRet mem).row t j = ok (some sj) →
        (uRowsRet mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k =>
        tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm q.udp.sending →
      (∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      q.agrees → tagged.map Prod.snd = q.pending →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsRet mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsRet mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      RetainedCheckSourcesReceipt mem cOld cNew { base with rows := rows0 } { base with rows := out } q ups n tagged := by
  apply Udp.check_sources_loop.fixpoint_induct mem cNew.s4 cNew.s6 base.addresses n
    (motive := fun loop => ∀ t i out, loop t i = ok out →
      (∀ j, j.val < n.val → i.val ≤ j.val → (uRowsRet mem).row t j = (uRowsRet mem).row rows0 j) →
      (∀ j, j.val < n.val → j.val < i.val → (uRowsRet mem).row t j = ok none →
        (uRowsRet mem).row rows0 j = ok none ∧ pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (∀ j sock', j.val < n.val → j.val < i.val → (uRowsRet mem).row t j = ok (some sock') →
        ∃ sock, (uRowsRet mem).row rows0 j = ok (some sock) ∧
          RetainedRowReceipt mem cOld cNew q.udp ups j sock sock' (pendingAtRow j tagged)) →
      (∀ j sock, j.val < n.val → i.val ≤ j.val → (uRowsRet mem).row t j = ok (some sock) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          cOld q.udp ups j sock ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken)) →
      (∀ j, j.val < n.val → i.val ≤ j.val → (uRowsRet mem).row t j = ok none →
        pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (uRowsRet mem).count t = ok n → Udp.Host.udpSlotCount (uRowsRet mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsRet mem).row t j = ok (some sj) →
        (uRowsRet mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k =>
        tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm q.udp.sending →
      (∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      q.agrees → tagged.map Prod.snd = q.pending →
      ResolutionHeads mem t n (fun j => (pendingAtRow j tagged).head?) →
      (∀ j p, p ∈ (pendingAtRow j tagged).drop 1 → p.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsRet mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsRet mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      RetainedCheckSourcesReceipt mem cOld cNew { base with rows := rows0 } { base with rows := out } q ups n tagged)
  · exact Loop.answers_admissible2 _
  · intro loop ih t i out run hTailEq hDoneNone hDoneSome hTodoSome hTodoNone hCnt hSlotsT hPorts
      hNodup hApart hHeld hErrs hSent hPerm hFar hBootT hBootM hEphT hAg hQm hHeads hTails hTagP hEmptyR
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
        refine ih t i1 out run
          (fun j hj hge => hTailEq j hj (by omega))
          (fun j hj hj1 hr => by
            by_cases hji : j.val < i.val
            · exact hDoneNone j hj hji hr
            · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
              subst hjeq
              exact ⟨(hTailEq j hj (le_refl _)).symm.trans hr, hTodoNone j hj (le_refl _) hr⟩)
          (fun j sj hj hj1 hr => by
            by_cases hji : j.val < i.val
            · exact hDoneSome j sj hj hji hr
            · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
              subst hjeq; rw [hreadI] at hr; cases Library.ok_inj hr)
          (fun j sj hj hge hr => hTodoSome j sj hj (by omega) hr)
          (fun j hj hge hr => hTodoNone j hj (by omega) hr)
          hCnt hSlotsT hPorts hNodup hApart hHeld hErrs hSent hPerm hFar hBootT hBootM hEphT hAg hQm hHeads hTails hTagP hEmptyR
      | some sock =>
        obtain ⟨sock', hck, hupd⟩ := Library.bind_ok_inv hupd; cases Library.ok_inj hupd
        obtain ⟨_, _, hread, hmut⟩ := hRowsLaw.1 t i; cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        have hRowI := hTodoSome i sock hlt (le_refl _) hread
        obtain ⟨sockSim, hckSim, hrc⟩ := socket_check_source_retained_row hM hOkOld hOkNew hCap hBoot hRowI base.addresses hReads
        obtain rfl := Library.ok_inj (hck.symm.trans hckSim)
        have hwrit := hRows.law.write t i sock back hrm sock'
        have hpo : portOfSock sock' = portOfSock sock := by simp [portOfSock, hrc.port, hrc.address, hrc.remote]
        have hRead0 : (uRowsRet mem).row rows0 i = ok (some sock) := (hTailEq i hlt (le_refl _)).symm.trans hread
        refine ih (back (some sock')) i1 out run ?_ ?_ ?_ ?_ ?_ (hwrit.count.trans hCnt)
          ((udpSlotCount_row_mut (uRowsRet mem) hRows hCnt hread hrm).trans hSlotsT) ?_ hNodup ?_ hHeld hErrs hSent hPerm hFar ?_ hBootM hEphT hAg hQm ?_ hTails ?_ ?_
        · intro j hj hge
          have hne : j ≠ i := fun e => by subst e; omega
          rw [hwrit.rows j, ite_eq_right hne]; exact hTailEq j hj (by omega)
        · intro j hj hj1 hr; rw [hwrit.rows j] at hr
          by_cases e : j = i
          · subst e; simp at hr
          · rw [ite_eq_right e] at hr
            exact hDoneNone j hj (by have : j.val ≠ i.val := fun h => e (UScalar.eq_of_val_eq h); omega) hr
        · intro j sj hj hj1 hr; rw [hwrit.rows j] at hr
          by_cases e : j = i
          · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
            exact ⟨sock, hRead0, hrc⟩
          · rw [ite_eq_right e] at hr
            exact hDoneSome j sj hj (by have : j.val ≠ i.val := fun h => e (UScalar.eq_of_val_eq h); omega) hr
        · intro j sj hj hge hr
          have hne : j ≠ i := fun e => by subst e; omega
          rw [hwrit.rows j, ite_eq_right hne] at hr
          exact hTodoSome j sj hj (by omega) hr
        · intro j hj hge hr
          have hne : j ≠ i := fun e => by subst e; omega
          rw [hwrit.rows j, ite_eq_right hne] at hr
          exact hTodoNone j hj (by omega) hr
        · intro p; rw [hPorts p]; constructor
          · rintro ⟨j, sj, hb, rfl⟩; by_cases e : j = i
            · subst e; have hbr := hb.row; rw [hread, ok.injEq, Option.some.injEq] at hbr; subst sj
              exact ⟨j, sock', ⟨hb.lt, by rw [hwrit.rows j]; simp, by rw [hrc.port]; exact hb.bound⟩, hpo.symm⟩
            · exact ⟨j, sj, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right e]; exact hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨j, sj, hb, rfl⟩; have hr := hb.row; rw [hwrit.rows j] at hr
            by_cases e : j = i
            · subst e; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hr; subst sj
              exact ⟨j, sock, ⟨hb.lt, hread, by rw [← hrc.port]; exact hb.bound⟩, hpo⟩
            · rw [ite_eq_right e] at hr; exact ⟨j, sj, ⟨hb.lt, hr, hb.bound⟩, rfl⟩
        · intro j k sj sk hj hk hsj hsk hpj hpk hjk; rw [hwrit.rows j] at hsj; rw [hwrit.rows k] at hsk
          by_cases ej : j = i <;> by_cases ek : k = i
          · exact absurd (ej.trans ek.symm) hjk
          · subst ej; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsj; subst sj; rw [ite_eq_right ek] at hsk; rw [hpo]
            exact hApart j k sock sk hj hk hread hsk (by rw [← hrc.port]; exact hpj) hpk hjk
          · subst ek; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hsk; subst sk; rw [ite_eq_right ej] at hsj; rw [hpo]
            exact hApart j k sj sock hj hk hsj hread hpj (by rw [← hrc.port]; exact hpk) hjk
          · rw [ite_eq_right ej] at hsj; rw [ite_eq_right ek] at hsk; exact hApart j k sj sk hj hk hsj hsk hpj hpk hjk
        · exact boot_replace hBootT rfl i sock sock' hread hwrit.rows hrc.port hrc.bootstrap hrc.address hrc.remote
        · intro j sj hj hrowj hne; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj; rw [hrc.wait_v6]
            exact hHeads j sock hj hread (by rwa [← hrc.tx_len])
          · rw [ite_eq_right e] at hrowj; exact hHeads j sj hj hrowj hne
        · intro entry hmem; obtain ⟨hltE, sk, hsk⟩ := hTagP entry hmem; refine ⟨hltE, ?_⟩
          by_cases e : entry.1 = i
          · exact ⟨sock', by rw [hwrit.rows entry.1, ite_eq_left e]⟩
          · exact ⟨sk, by rw [hwrit.rows entry.1, ite_eq_right e]; exact hsk⟩
        · intro j sj hj hrowj hzero; rw [hwrit.rows j] at hrowj
          by_cases e : j = i
          · subst e; rw [ite_eq_left rfl, ok.injEq, Option.some.injEq] at hrowj; subst sj; rw [hrc.wait_v6]
            exact hEmptyR j sock hj hread (hrc.tx_len.symm.trans hzero)
          · rw [ite_eq_right e] at hrowj; exact hEmptyR j sj hj hrowj hzero
    · rename_i hge; cases Library.ok_inj run
      exact {
        cNewCap := hCap, cNewEph := hEph, cNewSlots := hSlots, cNewBoot := hBoot,
        cNewZ4 := hZ4Eq, cNewZ6 := hZ6Eq,
        config := ⟨hS4, hS6, hZ4, hZ6, hReads, hNotUnfit, hOkNew⟩,
        turnEq := rfl, chosenEq := rfl, deferredAtEq := rfl,
        sendErrorEq := rfl, sendErrorAtEq := rfl, bootstrapEq := rfl,
        bootstrapMode := hBoot ▸ hBootM, tooBigEq := rfl,
        ephemeral := ⟨hEph ▸ hEphT.1, hEphT.2⟩,
        count := hCnt, slots := hSlots ▸ hSlotsT, ports := hPorts, nodup := hNodup,
        apart := hApart, heldPorts := hHeld, errs := hErrs, sentBound := hSent,
        perm := hPerm, far := hFar,
        boot := ⟨hBoot ▸ hBootT.mode, (fun p => by
          rw [hBootT.ports p]
          exact ⟨fun ⟨j, sk, hb, hp⟩ => ⟨j, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hBoot.trans hb.boot⟩, hp⟩,
                 fun ⟨j, sk, hb, hp⟩ => ⟨j, sk, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hBoot.symm.trans hb.boot⟩, hp⟩⟩),
          hBootT.acquiring⟩,
        agrees := hAg, queueMap := hQm, heads := hHeads, tailsReady := hTails,
        tagPresent := hTagP, emptyReady := hEmptyR,
        rowNone := fun j hj hr => hDoneNone j hj (by scalar_tac) hr,
        rowSome := fun j sj hj hr => hDoneSome j sj hj (by scalar_tac) hr }

/-- Unconditional retained-source readback for `Udp.check_sources` at the
drained configured relation, without taking `QueueSourcesCompatible` at the
target configuration. -/
theorem udp_check_sources_retained_readback
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsRet mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (_rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (hPend : HasPendingSources mem c₀ s q (ups (projectUdpHistory h)) n tagged raw4 raw6 targetAddrs)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : Udp.check_sources mem s = ok s') :
    let cOld := cfgWithLive c₀ q.live
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := cOld.z4, z6 := cOld.z6 }
    RetainedCheckSourcesReceipt mem cOld (cfgWithLive c₀ (some lvNew)) s s' q.res
      (ups (projectUdpHistory h)) n tagged := by
  intro cOld lvNew
  obtain ⟨p, rfl, rfl, rfl, sm⟩ := hPend
  have rows := udpRowsOkOfLawful hRows; have hM' := UdpLayerRfc.Lawful.of_chain hM
  let sOld : UdpState := { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
  have body : UdpSizeNormalBody mem cOld sOld q.res (ups (projectUdpHistory h)) n tagged := by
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
      { cOld with s4 := UdpEffect.source4Of p.raw4 p.targetAddrs, s6 := p.raw6, addrs := p.targetAddrs } := by
    cases hql : q.live <;> simp only [cOld, lvNew, hql, cfgWithLive]
  let cNew := cfgWithLive c₀ (some lvNew)
  let base : UdpState := { s with source4 := cNew.s4 }
  obtain ⟨g, hCan, rowView⟩ := body.row_witness
  have hPerm' : ((List.range cnt.val).flatMap (fun k =>
      tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm q.res.udp.sending := by
    have hEqList : (List.range cnt.val).flatMap (fun k =>
        tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none) =
        (List.range cnt.val).flatMap g := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun k hk => by
        rw [List.mem_range] at hk
        let j : Usize := UScalar.ofNatCore k (Nat.lt_trans hk cnt.hBounds)
        have hjv : j.val = k := UScalar.ofNatCore_val_eq _
        rw [← hjv, filterMap_row_eq_pendingAtRow, hCan j])
    rw [hEqList]; exact rowView.2.2
  have hLoopRec := check_sources_loop_retained_receipt hM' hRows rows base
    body.sim.config.cfg_ok (hCNewEq ▸ p.targetOk)
    (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq])
    (by rw [hCNewEq]) (by rw [hCNewEq])
    rfl (by dsimp only [base]; rw [p.src6Eq, hCNewEq])
    (by dsimp only [base]; rw [hCNewEq]; exact body.sim.config.size4_max)
    (by dsimp only [base]; rw [hCNewEq]; exact body.sim.config.size6_max)
    (by dsimp only [base]; rw [p.addrsEq, hCNewEq]; exact p.readsTarget)
    notUnfit s.rows s.rows 0#usize out
    (by dsimp only [base, cNew, lvNew]; rw [hCNewEq]; dsimp only; rw [← p.src6Eq]; exact hloop)
    (fun _ _ _ => rfl) (fun _ _ h0 _ => by scalar_tac) (fun _ _ _ h0 _ => by scalar_tac)
    (fun j sj hj _ hr => body.fifo j sj hj hr)
    (fun j hj _ hr => by
      have h0 := rowView.2.1 j hj hr; rw [hCan j] at h0
      exact ⟨by simpa only [List.map_eq_nil_iff] using h0.1, h0.2⟩)
    body.sim.count body.sim.slots body.sim.ports body.sim.nodup body.sim.apart body.sim.heldPorts
    body.sim.errs body.sim.sentBound hPerm' body.sim.far body.sim.boot body.sim.bootstrapMode
    body.sim.ephemeral body.agrees body.queueMap body.heads body.tailsReady body.tagPresent body.emptyReady
  have hInEq : ({ base with rows := s.rows } : UdpState) = { s with source4 := cNew.s4 } := rfl
  have hOutEq : ({ base with rows := out } : UdpState) =
      { s with rows := out, source4 := UdpEffect.source4Of p.raw4 p.targetAddrs } := by
    dsimp only [base, cNew, lvNew]; rw [hCNewEq]
  rw [hInEq, hOutEq] at hLoopRec
  exact {
    cNewCap := hLoopRec.cNewCap, cNewEph := hLoopRec.cNewEph,
    cNewSlots := hLoopRec.cNewSlots, cNewBoot := hLoopRec.cNewBoot,
    cNewZ4 := hLoopRec.cNewZ4, cNewZ6 := hLoopRec.cNewZ6,
    config := hLoopRec.config,
    turnEq := hLoopRec.turnEq, chosenEq := hLoopRec.chosenEq,
    deferredAtEq := hLoopRec.deferredAtEq, sendErrorEq := hLoopRec.sendErrorEq,
    sendErrorAtEq := hLoopRec.sendErrorAtEq, bootstrapEq := hLoopRec.bootstrapEq,
    bootstrapMode := hLoopRec.bootstrapMode, tooBigEq := hLoopRec.tooBigEq,
    ephemeral := hLoopRec.ephemeral, count := hLoopRec.count, slots := hLoopRec.slots,
    ports := hLoopRec.ports, nodup := hLoopRec.nodup, apart := hLoopRec.apart,
    heldPorts := hLoopRec.heldPorts, errs := hLoopRec.errs, sentBound := hLoopRec.sentBound,
    perm := hLoopRec.perm, far := hLoopRec.far, boot := hLoopRec.boot,
    agrees := hLoopRec.agrees, queueMap := hLoopRec.queueMap, heads := hLoopRec.heads,
    tailsReady := hLoopRec.tailsReady, tagPresent := hLoopRec.tagPresent,
    emptyReady := hLoopRec.emptyReady, rowNone := hLoopRec.rowNone, rowSome := hLoopRec.rowSome }

/-- `AllFrontsFitBelow` is preserved verbatim across `Udp.check_sources`. -/
theorem RetainedCheckSourcesReceipt.allFrontsFitBelow
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hFit : AllFrontsFitBelow mem s.rows cNew.z4 cNew.z6 n) :
    AllFrontsFitBelow mem s'.rows cNew.z4 cNew.z6 n := by
  intro j sock' m' hj hrow' hNotFail hFront'
  obtain ⟨sock, hrow, hrc⟩ := rec.rowSome j sock' hj hrow'
  obtain ⟨es, es', met, met', pay, hV, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
  have hNe0 : sock'.tx.len ≠ 0#usize := by
    intro h0; unfold Queue.front at hFront'; simp [h0] at hFront'
  have hPos : 0 < (pendingAtRow j tagged).length := by
    have := hV'.len; rw [hL2] at this; scalar_tac
  cases es with
  | nil => rw [← hL1] at hPos; simp at hPos
  | cons m0 rest0 =>
    cases es' with
    | nil => rw [← hL2] at hPos; simp at hPos
    | cons m0' rest0' =>
      have hHead' : m' = m0' := by
        have hf := UdpQueue.front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hV'
        exact Option.some.inj (Library.ok_inj (hFront'.symm.trans hf))
      have hFront : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m0) :=
        UdpQueue.front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hV
      have hEnt0 := hEntries 0 (by simp) (by simp) hPos
      simp only [List.getElem_cons_zero] at hEnt0
      rw [hHead', hEnt0.remoteEq, hEnt0.lenEq]
      exact hFit j sock m0 hj hrow (by rwa [← hrc.wait_v6]) hFront

/-- Compatibility recovery: any `RetainedSendEntry` satisfying the per-send
`QueueSourcesCompatible` condition recovers full `SendOf cNew`. -/
theorem RetainedSendEntry.toSendOf_of_compatible {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (hCompat : ∃ a, ps.taken.source = some a ∧
      ((ps.taken.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf cNew ∧
         Udp.Host.sendSource (sendFactsOf cNew [] [] ps.taken.req) ps.taken.req = some a))) :
    SendOf cNew pay m' ps.taken := by
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf⟩ := ent.outbound
  rcases ent.status with
    ⟨o', hE, hB, _⟩ | ⟨o', hE, hR, _⟩ | ⟨o', hE, _, _, _, hChk, hSrc, _⟩ |
    ⟨o', hE, hNz, _, hNone, _, _, hDrift, _, _, _⟩ | ⟨o', hE, hNz, _, hAbs, _, _, _⟩
  · have hEq := Entry.Outbound.inj (hEnt.symm.trans hE)
    refine ⟨⟨{ o with check := .Unspecified }, by rw [hEnt, hEq.2.1], hSp, hTos, hTtl, hDf,
      Or.inr (Or.inl hB)⟩, ent.destination, ent.dst_port, ent.data, ent.no_options, ent.reported,
      by simp [Udp.Host.sendSource, Udp.Host.PendingSend.taken, hB.asked], ent.fits, ent.ended⟩
  · have hEq := Entry.Outbound.inj (hEnt.symm.trans hE)
    refine ⟨⟨{ o with check := .Revoked }, by rw [hEnt, hEq.2.1], hSp, hTos, hTtl, hDf,
      Or.inr (Or.inr hR)⟩, ent.destination, ent.dst_port, ent.data, ent.no_options, ent.reported,
      by simp [Udp.Host.sendSource, Udp.Host.PendingSend.taken, hR.boot.asked], ent.fits, ent.ended⟩
  · have hEq := Entry.Outbound.inj (hEnt.symm.trans hE)
    refine ⟨⟨{ o with check := .Held }, by rw [hEnt, hEq.2.1], hSp, hTos, hTtl, hDf,
      Or.inl hChk⟩, ent.destination, ent.dst_port, ent.data, ent.no_options, ent.reported,
      hSrc, ent.fits, ent.ended⟩
  · obtain ⟨a, hRep, hCase⟩ := hCompat
    have ha : a = toAddress m'.local := Option.some.inj (hRep.symm.trans ent.reported); subst ha
    rcases hCase with ⟨_, _, hZ⟩ | ⟨_, hSrc⟩
    · rw [hNz] at hZ; cases hZ
    · simp only [Udp.Host.sendSource, Udp.Host.PendingSend.taken, hNone] at hSrc; exact (hDrift hSrc).elim
  · obtain ⟨a, hRep, hCase⟩ := hCompat
    have ha : a = toAddress m'.local := Option.some.inj (hRep.symm.trans ent.reported); subst ha
    rcases hCase with ⟨_, _, hZ⟩ | ⟨hMem, _⟩
    · rw [hNz] at hZ; cases hZ
    · exact (hAbs hMem).elim

/-- Compatibility recovery on the whole table: if `QueueSourcesCompatible cNew q.udp`
holds for the surviving sends, `RetainedCheckSourcesReceipt` recovers full
`UdpSizeNormalBody mem cNew s' q ups n tagged`. -/
theorem RetainedCheckSourcesReceipt.toNormalBody_of_compatible
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hCompat : QueueSourcesCompatible cNew q.udp) :
    UdpSizeNormalBody mem cNew s' q ups n tagged := by
  have hAllNew : ∀ j sock', j.val < n.val → (uRowsRet mem).row s'.rows j = ok (some sock') →
      Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        cNew q.udp ups j sock' ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken) := by
    intro j sock' hj hr
    obtain ⟨sock, _, hrc⟩ := rec.rowSome j sock' hj hr
    obtain ⟨es, es', _, met', pay, _, hV', hCap, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
    have hSends : List.Forall₂ (SendOf cNew pay.val) es' ((pendingAtRow j tagged).map Udp.Host.PendingSend.taken) := by
      rw [List.forall₂_iff_get]
      refine ⟨by simpa using hL2, fun k hk2 hkp => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_map]
      have hkp' : k < (pendingAtRow j tagged).length := by simpa using hkp
      have hEnt := hEntries k (by omega) hk2 hkp'
      apply hEnt.toSendOf_of_compatible
      apply hCompat
      rw [← rec.agrees, ← rec.queueMap, List.map_map]
      have hMemRow : (pendingAtRow j tagged)[k]'hkp' ∈ pendingAtRow j tagged := List.getElem_mem hkp'
      obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hMemRow
      split at heEq
      · have hEq2 : e.2 = (pendingAtRow j tagged)[k]'hkp' := Option.some.inj heEq
        rw [← hEq2]; exact List.mem_map.mpr ⟨e, heMem, rfl⟩
      · cases heEq
    exact ⟨hrc.handle, hrc.rxQueue, ⟨es', met', pay, ⟨hV', hCap, hSends⟩⟩⟩
  exact ⟨{
    config := rec.config, ephemeral := rec.ephemeral, count := rec.count, slots := rec.slots,
    ports := rec.ports, nodup := rec.nodup, apart := rec.apart, heldPorts := rec.heldPorts,
    errs := rec.errs, sentBound := rec.sentBound,
    rows := ⟨fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none,
      fun j sj hj hr => by dsimp only; rw [filterMap_row_eq_pendingAtRow]; exact hAllNew j sj hj hr,
      fun j hj hr => by
        dsimp only; rw [filterMap_row_eq_pendingAtRow]
        obtain ⟨_, hP, hH⟩ := rec.rowNone j hj hr; exact ⟨by simp [hP], hH⟩,
      rec.perm⟩,
    far := rec.far, boot := rec.boot, bootstrapMode := rec.bootstrapMode },
    rec.agrees, rec.queueMap, rec.heads, hAllNew, rec.tailsReady, rec.tagPresent, rec.emptyReady⟩

/-- Whole-call `InterfaceOf.sync_sockets_slow` readback at the drained
`Udp.check_sources` boundary, producing exact survivor inclusion and
`RetainedCheckSourcesReceipt` without taking `QueueSourcesCompatible`. -/
theorem sync_sockets_slow_retained_check_sources_readback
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
    (hRows : RowsLawful (uRowsRet udp.fictionet_layer_udpmemoryMemoryInst))
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (rel0 : UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n ss.udp.udp l h q0 tagged0)
    (sm0 : UdpSizeMode udp.fictionet_layer_udpmemoryMemoryInst (cfgWithLive c₀ q0.live)
      ss.udp.udp q0.res (ups (projectUdpHistory h)) n tagged0)
    (hSlot0 : q0.res.ReportSlotSound)
    (hReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs' targetAddrs)
    (hOk : CfgOk { cfgWithLive c₀ q0.live with
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2, addrs := targetAddrs })
    (steps : SyncSocketsSlowSteps tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu) :
    let lvFinal : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2,
        addrs := targetAddrs, z4 := s.stack.sizes.1, z6 := s.stack.sizes.2 }
    ∃ es qDrained taggedDrained preReports postReports k ipReports,
      let history := h ++ pullHistoryOfReports (preReports ++ postReports)
      UdpConfiguredRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n uDrained
        (l ++ es) history qDrained taggedDrained ∧
      HasPendingSources udp.fictionet_layer_udpmemoryMemoryInst c₀ uDrained qDrained
        (ups (projectUdpHistory history)) n taggedDrained
        s.stack.sources.1 s.stack.sources.2 targetAddrs ∧
      RetainedCheckSourcesReceipt udp.fictionet_layer_udpmemoryMemoryInst
        (cfgWithLive c₀ qDrained.live) (cfgWithLive c₀ (some lvFinal))
        uDrained uChecked qDrained.res (ups (projectUdpHistory history)) n taggedDrained ∧
      uDrained.send_error = none ∧ uChecked.send_error = none ∧ qDrained.res.ReportSlotSound ∧
      (∀ p ∈ qDrained.res.udp.sending, p ∈ q0.res.udp.sending) ∧
      postReports = List.replicate k (.Sent (.Refused .DoesNotFit)) ++ ipReports ∧
      (∀ r ∈ ipReports, ∃ hd why, r = .IpResult (some hd) (.Refused why)) := by
  intro lvFinal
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
  obtain ⟨esPre, qPre, taggedPre, preRep, relPre, hPendPreFn, _, _, hIdlePre, hSlotPreFn, _, _, _, _, _, subsetPre⟩ :=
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
  have hRec := udp_check_sources_retained_readback hM hRows relDrained hPendDrained (Or.inl hpostNone) hchk
  have hZ4 : (cfgWithLive c₀ qDrained.live).z4 = s.stack.sizes.1 := by rw [hLvDrained]; rfl
  have hZ6 : (cfgWithLive c₀ qDrained.live).z6 = s.stack.sizes.2 := by rw [hLvDrained]; rfl
  have hLvEq : ({
      s4 := UdpEffect.source4Of s.stack.sources.1 targetAddrs, s6 := s.stack.sources.2,
      addrs := targetAddrs, z4 := (cfgWithLive c₀ qDrained.live).z4,
      z6 := (cfgWithLive c₀ qDrained.live).z6 } : UdpLiveCfg) = lvFinal := by
    rw [hZ4, hZ6]
  dsimp only at hRec
  rw [hLvEq] at hRec
  have hChkNone : uChecked.send_error = none := hRec.sendErrorEq.trans hpostNone
  refine ⟨esPre ++ .configure ((UdpLiveCfg.ofCfg (cfgWithLive c₀ qPre.live)).withSizes s.stack.sizes.1 s.stack.sizes.2) :: esPost,
    qDrained, taggedDrained, preRep, postRep, k, ipR, ?_, ?_, ?_,
    hpostNone, hChkNone, hSlotDrained, fun p hp => subsetPre p (subsetPost p hp), hPostEq, hIpAll⟩
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc, List.singleton_append] using relDrained
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc] using hPendDrained
  · simpa only [pullHistoryOfReports, List.flatMap_append, List.append_assoc] using hRec

end RetainedSourceTableReadback

#print axioms RetainedSendEntry.toSendOf_of_compatible
#print axioms udp_check_sources_retained_readback
#print axioms RetainedCheckSourcesReceipt.allFrontsFitBelow
#print axioms RetainedCheckSourcesReceipt.toNormalBody_of_compatible
#print axioms sync_sockets_slow_retained_check_sources_readback

end StackGlue.Poll
