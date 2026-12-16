import StackProofs.Top.Glue.PollUdpColdWildcardDrain
import StackProofs.Top.Glue.PollUdpColdWildcardRowCheck
import StackProofs.Top.Glue.PollUdpRetainedBundleSync

/-! # Cold UDP wildcard `InterfaceOf.sync_sockets_slow` continuation and drop elimination

Lifts whole-call `InterfaceOf.sync_sockets_slow` through a single tracked cold
wildcard occurrence (`ColdWildcardAdmissionRel` in `.unchecked` or `.syncedHeld`),
building `RetainedUdpSyncReportReceipt` directly from `sync_sockets_slow_factor`
and both native send-error drain runs (`preDrain` and `postDrain`):
- **Elimination (`droppedBeforePrepare`):** if `drop_unfit` pops the tracked
  wildcard before `prepare`, lower `Udp.pull` emits the exact report
  `.Sent (.Refused .DoesNotFit)` inside `preReports ++ postReports` (distinct
  from public `send_slice`'s `TooLarge`), and `ss'.udp.udp` enters
  `RetainedUdpBundleRel` directly;
- **Survived outcomes (`promotedHeld`, `stayedUnchecked`, `lostFallbackToUnchecked`):**
  every surviving ordinary row `j ≠ occ.slot` and ordinary entry on `occ.slot`
  rechecks via `RetainedSendOf.recheck`, while the tracked wildcard rechecks
  under the exact same-family check (nonzero & non-group fallback → `.Held`,
  otherwise `.Unchecked`, including loss of a previously held fallback, never
  classified as named `Withdrawn`) with unchanged family-zero `local`, `remote`,
  `port`, `offset`, `len`, and payload bytes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardCheck

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWcCk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Fixpoint loop replay of `Udp.check_sources_loop` lifting `ColdWildcardBody`
from `(cOld, phase)` to `(cNew, phaseNew)`. -/
private theorem check_sources_loop_cold_wildcard_body {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRowsLaw : RowsLawful (uRowsWcCk mem))
    {cOld cNew : Cfg} {n : Usize} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) (base : UdpState)
    (hOkNew : CfgOk cNew) (hCap : cNew.cap = cOld.cap) (hEph : cNew.ephemeralKey = cOld.ephemeralKey)
    (hSlots : cNew.slotCount = cOld.slotCount) (hBoot : cNew.boot = cOld.boot)
    (hS4 : base.source4 = cNew.s4) (hS6 : base.source6 = cNew.s6) (hZ4 : base.size4_max = cNew.z4)
    (hZ6 : base.size6_max = cNew.z6) (hReads : UdpEffect.ReadsAs mem.AddressListInst base.addresses cNew.addrs)
    (hNotUnfit : base.send_error = none ∨ base.send_error_at ≠ UNFIT)
    (hSlotLt : occ.slot.val < n.val) :
    let scOld := match phase with | .unchecked => SourceCheck.Unchecked | _ => .Held
    let phaseNew := if coldWildcardFallbackOk occ.family cNew.s4 cNew.s6 then ColdWildcardPhase.syncedHeld else .unchecked
    let scNew := if coldWildcardFallbackOk occ.family cNew.s4 cNew.s6 then SourceCheck.Held else .Unchecked
    ∀ t i out, Udp.check_sources_loop mem t cNew.s4 cNew.s6 base.addresses n i = ok out →
      (∀ j sock, j.val < n.val → j ≠ occ.slot → (uRowsWcCk mem).row t j = ok (some sock) →
        RetainedRow mem (if j.val < i.val then cNew else cOld) q.udp ups j sock (pendingAtRow j tagged)) →
      (∃ sock, (uRowsWcCk mem).row t occ.slot = ok (some sock) ∧
        ColdWildcardRow mem (if occ.slot.val < i.val then cNew else cOld) q.udp ups occ pos
          (if occ.slot.val < i.val then scNew else scOld) sock (pendingAtRow occ.slot tagged)) →
      (∀ j, j.val < n.val → (uRowsWcCk mem).row t j = ok none →
        j ≠ occ.slot ∧ pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (uRowsWcCk mem).count t = ok n → Udp.Host.udpSlotCount (uRowsWcCk mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      q.udp.host.ports.Nodup →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsWcCk mem).row t j = ok (some sj) →
        (uRowsWcCk mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      (∀ hd ∈ q.udp.host.held, hd.port ∈ q.udp.host.ports) →
      q.udp.errors = (match base.send_error with | none => [] | some f => [ipSendRefusalOf f]) →
      q.udp.errors.length ≤ q.udp.host.sent →
      ((List.range n.val).flatMap (fun k => (tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none))).Perm q.udp.sending →
      (∀ j : Usize, n.val ≤ j.val → handlePort ups j = nullPort) →
      BootOk mem cOld t q.udp.host.bootstrap n → base.bootstrap.mode = cOld.boot →
      (base.ephemeral_key = cOld.ephemeralKey ∧ base.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64) →
      q.agrees → tagged.map Prod.snd = q.pending →
      (∀ j sock, j.val < n.val → j ≠ occ.slot → (uRowsWcCk mem).row t j = ok (some sock) →
        sock.tx.len ≠ 0#usize → ∃ packet, (pendingAtRow j tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution) →
      (∀ sock, (uRowsWcCk mem).row t occ.slot = ok (some sock) →
        if pos = 0 then sock.wait_v6 = .None
        else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution) →
      (∀ j packet, packet ∈ (pendingAtRow j tagged).drop (if j = occ.slot ∧ pos = 0 then 0 else 1) → packet.resolution = .ready) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsWcCk mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsWcCk mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      ColdWildcardBody mem cNew { base with rows := out } q ups n tagged occ pos phaseNew := by
  intro scOld phaseNew scNew t i out hloop hFifoOther hFifoSlot hEmpty hCnt hSl hPorts hNodup
    hApart hHeld hErrs hSent hPerm hFar hBt hBm hEph' hAg hQm hHeadsOther hHeadSlot hTails hTag hER
  have hScOld : scOld = .Unchecked ∨ scOld = .Held := by rcases hPhase with rfl | rfl <;> simp [scOld]
  have hStep : ∀ k, ∀ t i, n.val - i.val = k →
      Udp.check_sources_loop mem t cNew.s4 cNew.s6 base.addresses n i = ok out →
      (∀ j sock, j.val < n.val → j ≠ occ.slot → (uRowsWcCk mem).row t j = ok (some sock) →
        RetainedRow mem (if j.val < i.val then cNew else cOld) q.udp ups j sock (pendingAtRow j tagged)) →
      (∃ sock, (uRowsWcCk mem).row t occ.slot = ok (some sock) ∧
        ColdWildcardRow mem (if occ.slot.val < i.val then cNew else cOld) q.udp ups occ pos
          (if occ.slot.val < i.val then scNew else scOld) sock (pendingAtRow occ.slot tagged)) →
      (∀ j, j.val < n.val → (uRowsWcCk mem).row t j = ok none →
        j ≠ occ.slot ∧ pendingAtRow j tagged = [] ∧ handlePort ups j = nullPort) →
      (uRowsWcCk mem).count t = ok n → Udp.Host.udpSlotCount (uRowsWcCk mem) t = cOld.slotCount →
      (∀ p, p ∈ q.udp.host.ports ↔ ∃ j s', BoundAt mem t n j s' ∧ p = portOfSock s') →
      (∀ j k sj sk, j.val < n.val → k.val < n.val → (uRowsWcCk mem).row t j = ok (some sj) →
        (uRowsWcCk mem).row t k = ok (some sk) → sj.port ≠ 0#u16 → sk.port ≠ 0#u16 → j ≠ k →
        ¬ (portOfSock sj).Overlaps (portOfSock sk)) →
      BootOk mem cOld t q.udp.host.bootstrap n →
      (∀ j sock, j.val < n.val → j ≠ occ.slot → (uRowsWcCk mem).row t j = ok (some sock) →
        sock.tx.len ≠ 0#usize → ∃ packet, (pendingAtRow j tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution) →
      (∀ sock, (uRowsWcCk mem).row t occ.slot = ok (some sock) →
        if pos = 0 then sock.wait_v6 = .None
        else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution) →
      (∀ e ∈ tagged, e.1.val < n.val ∧ ∃ sock, (uRowsWcCk mem).row t e.1 = ok (some sock)) →
      (∀ j sock, j.val < n.val → (uRowsWcCk mem).row t j = ok (some sock) → sock.tx.len = 0#usize → sock.wait_v6 = .None) →
      ColdWildcardBody mem cNew { base with rows := out } q ups n tagged occ pos phaseNew := by
    intro k
    induction k with
    | zero =>
      intro t i hk hlp hFO hFS hEm hC hS hP hA hB hHO hHS hT hE
      have hGe : ¬ i < n := by change ¬ i.val < n.val; omega
      rw [Udp.check_sources_loop, ite_eq_right hGe] at hlp
      obtain rfl := Library.ok_inj hlp
      have finish (phase : ColdWildcardPhase)
          (ordinaryPhase : phase = .unchecked ∨ phase = .syncedHeld)
          (fallback : phase = .syncedHeld → coldWildcardFallbackOk occ.family cNew.s4 cNew.s6 = true)
          (chosenRow : ∃ sk, (uRowsWcCk mem).row t occ.slot = ok (some sk) ∧
            ColdWildcardRow mem cNew q.udp ups occ pos
              (phase.queuedCheck.getD .Unchecked) sk (pendingAtRow occ.slot tagged)) :
          ColdWildcardBody mem cNew { base with rows := t } q ups n tagged occ pos phase := by
        have someCheck : phase.queuedCheck.isSome = true := by rcases ordinaryPhase with rfl | rfl <;> rfl
        exact
          { slotLt := hSlotLt, config := ⟨hS4, hS6, hZ4, hZ6, hReads, hNotUnfit, hOkNew⟩,
            bootstrapMode := hBm.trans hBoot.symm, ephemeral := ⟨hEph'.1.trans hEph.symm, hEph'.2⟩,
            count := hC, slots := hS.trans hSlots.symm, ports := hP, nodup := hNodup, apart := hA,
            heldPorts := hHeld,
            errs := by rcases ordinaryPhase with rfl | rfl <;> exact hErrs,
            sentBound := hSent, perm := hPerm, far := hFar,
            boot := ⟨hB.mode.trans (congrArg Result.ok hBoot.symm), fun p => by
              rw [hB.ports p]
              constructor
              · rintro ⟨j, sock, hAt, hPort⟩
                exact ⟨j, sock, ⟨hAt.lt, hAt.row, hAt.bound, hAt.acquiring, hBoot.trans hAt.boot⟩, hPort⟩
              · rintro ⟨j, sock, hAt, hPort⟩
                exact ⟨j, sock, ⟨hAt.lt, hAt.row, hAt.bound, hAt.acquiring, hBoot.symm.trans hAt.boot⟩, hPort⟩,
              hB.acquiring⟩,
            agrees := hAg, queueMap := hQm, headsOther := hHO,
            headAtSlot := fun sk hr => by
              rcases ordinaryPhase with rfl | rfl <;> exact hHS sk hr,
            emptyRow := hEm,
            fifoOther := fun j sj hj hne hr => by
              have hlt : j.val < i.val := by omega
              simpa only [hlt, ↓reduceIte] using hFO j sj hj hne hr,
            fifoAtSlot := by
              obtain ⟨sk, hR, hWR⟩ := chosenRow
              refine ⟨sk, hR, ?_⟩
              rcases ordinaryPhase with rfl | rfl
              · exact hWR
              · exact ⟨fallback rfl, hWR⟩,
            tailsReady := fun j p hp => by
              have hEq : (j = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome) ↔ (j = occ.slot ∧ pos = 0) := by
                simp [someCheck]
              exact hTails j p (by simpa [hEq] using hp),
            tagPresent := hT, emptyReady := hE }
      obtain ⟨sk, hR, hWR⟩ := hFS
      have visited : occ.slot.val < i.val := by omega
      simp only [visited, ↓reduceIte] at hWR
      by_cases held : coldWildcardFallbackOk occ.family cNew.s4 cNew.s6 = true
      · simp only [phaseNew, ite_eq_left held]
        exact finish .syncedHeld (Or.inr rfl) (fun _ => held) ⟨sk, hR, by
          change ColdWildcardRow mem cNew q.udp ups occ pos .Held sk (pendingAtRow occ.slot tagged)
          simpa only [scNew, ite_eq_left held] using hWR⟩
      · simp only [phaseNew, ite_eq_right held]
        exact finish .unchecked (Or.inl rfl) (fun impossible => by cases impossible) ⟨sk, hR, by
          change ColdWildcardRow mem cNew q.udp ups occ pos .Unchecked sk (pendingAtRow occ.slot tagged)
          simpa only [scNew, ite_eq_right held] using hWR⟩
    | succ k ih =>
      intro t i hk hlp hFO hFS hEm hC hS hP hA hB hHO hHS hT hE
      have hLt : i < n := by change i.val < n.val; omega
      rw [Udp.check_sources_loop, ite_eq_left hLt] at hlp
      obtain ⟨oRow, back, hRead, hMut⟩ := hRowsLaw.1 t i
      rw [hMut, Std.bind_ok] at hlp
      obtain ⟨nextRows, hRowsWrite, hlp⟩ := Library.bind_ok_inv hlp
      cases oRow with
      | none =>
        change ok (back none) = ok nextRows at hRowsWrite
        have rowsEq := Library.ok_inj hRowsWrite
        subst nextRows
        obtain ⟨i1, hAdd, hlp⟩ := Library.bind_ok_inv hlp
        have hI1 : i1.val = i.val + 1 := by
          obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          exact (congrArg UScalar.val (Library.ok_inj (hAdd.symm.trans hz))).trans hzv
        have hSame : back none = t := hRowsLaw.2.2.2 t i back hMut
        have hRowEq : ∀ j, (uRowsWcCk mem).row (back none) j = (uRowsWcCk mem).row t j :=
          fun j => by rw [hSame]
        have hNeSlot : i ≠ occ.slot := (hEm i hLt hRead).1
        apply ih (back none) i1 (by omega) hlp
        · intro j sj hj hne hr
          rw [hRowEq j] at hr
          have hNotEq : j.val ≠ i.val := fun heq => by
            have : j = i := UScalar.eq_of_val_eq heq; subst this; rw [hRead] at hr; cases Library.ok_inj hr
          have hIff : j.val < i1.val ↔ j.val < i.val := by omega
          simpa only [hIff] using hFO j sj hj hne hr
        · obtain ⟨sk, hR, hWR⟩ := hFS
          have hNotEq : occ.slot.val ≠ i.val := fun heq => hNeSlot (UScalar.eq_of_val_eq heq.symm)
          have hIff : occ.slot.val < i1.val ↔ occ.slot.val < i.val := by omega
          exact ⟨sk, (hRowEq occ.slot).symm ▸ hR, by simpa only [hIff] using hWR⟩
        · intro j hj hr; exact hEm j hj (hRowEq j ▸ hr)
        · rw [hSame]; exact hC
        · rw [hSame]; exact hS
        · intro p; rw [hP p]; constructor
          · rintro ⟨j, s', hb, rfl⟩; exact ⟨j, s', ⟨hb.lt, (hRowEq j).symm ▸ hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨j, s', hb, rfl⟩; exact ⟨j, s', ⟨hb.lt, hRowEq j ▸ hb.row, hb.bound⟩, rfl⟩
        · intro j k' sj sk hj hk' hrj hrk; exact hA j k' sj sk hj hk' (hRowEq j ▸ hrj) (hRowEq k' ▸ hrk)
        · exact ⟨hB.mode, fun p => by
            rw [hB.ports p]; constructor
            · rintro ⟨j, s', hb, rfl⟩; exact ⟨j, s', ⟨hb.lt, (hRowEq j).symm ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
            · rintro ⟨j, s', hb, rfl⟩; exact ⟨j, s', ⟨hb.lt, hRowEq j ▸ hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
            fun j sk hj hr => hB.acquiring j sk hj (hRowEq j ▸ hr)⟩
        · intro j sj hj hne hr; exact hHO j sj hj hne (hRowEq j ▸ hr)
        · intro sk hr; exact hHS sk (hRowEq occ.slot ▸ hr)
        · intro e he; obtain ⟨hj, sk, hSk⟩ := hT e he; exact ⟨hj, sk, (hRowEq e.1).symm ▸ hSk⟩
        · intro j sj hj hr; exact hE j sj hj (hRowEq j ▸ hr)
      | some sock =>
        have hNotLt : ¬ i.val < i.val := Nat.lt_irrefl _
        obtain ⟨sock', hChk, hPort, hAddr, hRem, hRx, hDef, hBtS, hWv6, hTxLen, hRowUpd⟩ :
            ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
                mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
                mem.AddressListInst sock cNew.s4 cNew.s6 base.addresses = ok sock' ∧
              sock'.port = sock.port ∧ sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
              sock'.rx = sock.rx ∧ sock'.deferred = sock.deferred ∧ sock'.bootstrap = sock.bootstrap ∧
              sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
              ((i ≠ occ.slot → RetainedRow mem cNew q.udp ups i sock' (pendingAtRow i tagged)) ∧
               (i = occ.slot → ColdWildcardRow mem cNew q.udp ups occ pos scNew sock' (pendingAtRow occ.slot tagged))) := by
          by_cases hi : i = occ.slot
          · subst hi
            obtain ⟨sk0, hR0, hWR0⟩ := hFS
            obtain rfl := Option.some.inj (Library.ok_inj (hR0.symm.trans hRead))
            simp only [hNotLt, ↓reduceIte] at hWR0
            obtain ⟨sock', hChk, hP', hA', hR', hRx', hD', hB', hW', hL', hWR'⟩ :=
              socket_check_source_cold_wildcard hM hOkNew hCap hBoot hScOld hWR0 base.addresses hReads
            exact ⟨sock', hChk, hP', hA', hR', hRx', hD', hB', hW', hL', fun h => (h rfl).elim, fun _ => hWR'⟩
          · have hR0 := hFO i sock hLt hi hRead
            simp only [hNotLt, ↓reduceIte] at hR0
            obtain ⟨sock', hChk, hP', hA', hR', hRx', hD', hB', hW', hL', hRR'⟩ :=
              socket_check_source_retained_live hM hOkNew hCap hBoot hR0 base.addresses hReads
            exact ⟨sock', hChk, hP', hA', hR', hRx', hD', hB', hW', hL', fun _ => hRR', fun h => (hi h).elim⟩
        change (do
          let next ← Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock cNew.s4 cNew.s6 base.addresses
          ok (back (some next))) = ok nextRows at hRowsWrite
        rw [hChk, Std.bind_ok] at hRowsWrite
        have rowsEq := Library.ok_inj hRowsWrite
        subst nextRows
        obtain ⟨i1, hAdd, hlp⟩ := Library.bind_ok_inv hlp
        have hI1 : i1.val = i.val + 1 := by
          obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          exact (congrArg UScalar.val (Library.ok_inj (hAdd.symm.trans hz))).trans hzv
        have hW := hRowsLaw.2.1 t i sock back hMut sock'
        have hRowAt : (uRowsWcCk mem).row (back (some sock')) i = ok (some sock') := by
          simpa using hW.2 i
        have hOther : ∀ j, j ≠ i → (uRowsWcCk mem).row (back (some sock')) j = (uRowsWcCk mem).row t j :=
          fun j hj => by simpa [hj] using hW.2 j
        have hPo : portOfSock sock' = portOfSock sock := by simp [portOfSock, hPort, hAddr, hRem]
        have hLkp : ∀ j sk, (uRowsWcCk mem).row (back (some sock')) j = ok (some sk) →
            (j = i ∧ sk = sock') ∨ (j ≠ i ∧ (uRowsWcCk mem).row t j = ok (some sk)) := fun j sk hr => by
          by_cases hj : j = i
          · subst hj; exact Or.inl ⟨rfl, Option.some.inj (Library.ok_inj (hr.symm.trans hRowAt))⟩
          · rw [hOther j hj] at hr; exact Or.inr ⟨hj, hr⟩
        have hNn : ∀ j, (uRowsWcCk mem).row (back (some sock')) j = ok none →
            j ≠ i ∧ (uRowsWcCk mem).row t j = ok none := fun j hr => by
          by_cases hj : j = i
          · subst hj; rw [hRowAt] at hr; cases Library.ok_inj hr
          · rw [hOther j hj] at hr; exact ⟨hj, hr⟩
        apply ih (back (some sock')) i1 (by omega) hlp
        · intro j sj hj hne hr
          rcases hLkp j sj hr with ⟨rfl, rfl⟩ | ⟨hNeI, hOrig⟩
          · have hlt1 : j.val < i1.val := by omega
            simpa only [hlt1, ↓reduceIte] using hRowUpd.1 hne
          · have hNeVal : j.val ≠ i.val := fun heq => hNeI (UScalar.eq_of_val_eq heq)
            have hIff : j.val < i1.val ↔ j.val < i.val := by omega
            simpa only [hIff] using hFO j sj hj hne hOrig
        · by_cases hi : i = occ.slot
          · subst hi
            have hlt1 : occ.slot.val < i1.val := by omega
            exact ⟨sock', hRowAt, by simpa only [hlt1, ↓reduceIte] using hRowUpd.2 rfl⟩
          · obtain ⟨sk0, hR0, hWR0⟩ := hFS
            have hNeVal : occ.slot.val ≠ i.val := fun heq => hi (UScalar.eq_of_val_eq heq.symm)
            have hIff : occ.slot.val < i1.val ↔ occ.slot.val < i.val := by omega
            exact ⟨sk0, (hOther occ.slot (Ne.symm hi)).trans hR0, by simpa only [hIff] using hWR0⟩
        · intro j hj hr; exact hEm j hj (hNn j hr).2
        · exact hW.1.trans hC
        · exact (udpSlotCount_replace (uRowsWcCk mem) hC (hW.1.trans hC) (fun j _ => by
            by_cases hj : j = i
            · subst hj; exact ⟨fun _ => ⟨sock, hRead⟩, fun _ => ⟨sock', hRowAt⟩⟩
            · simp only [hOther j hj])).trans hS
        · intro p; rw [hP p]; constructor
          · rintro ⟨j, s', hb, rfl⟩
            by_cases hj : j = i
            · subst j
              have sameSocket := Option.some.inj (Library.ok_inj (hb.row.symm.trans hRead))
              subst s'
              exact ⟨i, sock', ⟨hb.lt, hRowAt, by rw [hPort]; exact hb.bound⟩, hPo.symm⟩
            · exact ⟨j, s', ⟨hb.lt, (hOther j hj).symm ▸ hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨j, s', hb, rfl⟩
            rcases hLkp j s' hb.row with ⟨hJ, hS'⟩ | ⟨_, hOrig⟩
            · subst j; subst s'; exact ⟨i, sock, ⟨hb.lt, hRead, by rw [← hPort]; exact hb.bound⟩, hPo⟩
            · exact ⟨j, s', ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩
        · intro j k' sj sk hj hk' hrj hrk hpj hpk hne
          rcases hLkp j sj hrj with ⟨hJ, hSj⟩ | ⟨_, hOj⟩ <;>
          rcases hLkp k' sk hrk with ⟨hK, hSk⟩ | ⟨_, hOk⟩
          · exact (hne (hJ.trans hK.symm)).elim
          · subst j; subst sj
            rw [hPo]; exact hA i k' sock sk hj hk' hRead hOk (hPort ▸ hpj) hpk hne
          · subst k'; subst sk
            rw [hPo]; exact hA j i sj sock hj hk' hOj hRead hpj (hPort ▸ hpk) hne
          · exact hA j k' sj sk hj hk' hOj hOk hpj hpk hne
        · exact boot_replace hB rfl i sock sock' hRead hW.2 hPort hBtS hAddr hRem
        · intro j sj hj hne hr hTxNe
          rcases hLkp j sj hr with ⟨rfl, rfl⟩ | ⟨_, hOrig⟩
          · rw [hWv6]; exact hHO j sock hj hne hRead (hTxLen ▸ hTxNe)
          · exact hHO j sj hj hne hOrig hTxNe
        · intro sk hr
          rcases hLkp occ.slot sk hr with ⟨hEq, rfl⟩ | ⟨_, hOrig⟩
          · rw [hWv6]; exact hHS sock (hEq ▸ hRead)
          · exact hHS sk hOrig
        · intro e he; obtain ⟨hj, sk, hSk⟩ := hT e he
          by_cases hEq : e.1 = i
          · subst hEq; exact ⟨hj, sock', hRowAt⟩
          · exact ⟨hj, sk, (hOther e.1 hEq).trans hSk⟩
        · intro j sj hj hr h0
          rcases hLkp j sj hr with ⟨rfl, rfl⟩ | ⟨_, hOrig⟩
          · rw [hWv6]; exact hE j sock hj hRead (hTxLen ▸ h0)
          · exact hE j sj hj hOrig h0
  exact hStep (n.val - i.val) t i rfl hloop hFifoOther hFifoSlot hEmpty hCnt hSl hPorts hApart
    hBt hHeadsOther hHeadSlot hTag hER

/-- `Udp.check_sources` step on `ColdWildcardPendingSync` (with `s.send_error = none`). -/
theorem ColdWildcardPendingSync.check_sources_step
    {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsWcCk mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (ps : ColdWildcardPendingSync mem c₀ facts₀ n s l h q tagged occ pos phase raw4 raw6 targetAddrs)
    (hNoErr : s.send_error = none)
    (run : Udp.check_sources mem s = ok s') :
    let lvNew : UdpLiveCfg :=
      { s4 := UdpEffect.source4Of raw4 targetAddrs, s6 := raw6, addrs := targetAddrs,
        z4 := (cfgWithLive c₀ q.live).z4, z6 := (cfgWithLive c₀ q.live).z6 }
    let phaseNew := if coldWildcardFallbackOk occ.family lvNew.s4 lvNew.s6
      then ColdWildcardPhase.syncedHeld else .unchecked
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [.refresh lvNew]) { q with live := some lvNew } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.refresh lvNew]) h ∧
    ColdWildcardBody mem (cfgWithLive c₀ (some lvNew)) s' q.res (ups (projectUdpHistory h)) n tagged occ pos phaseNew ∧
    s'.send_error = none := by
  intro lvNew phaseNew
  obtain ⟨p, hR4, hR6, hTA, pendingMode⟩ := ps.pending
  subst hR4 hR6 hTA
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  have body : ColdWildcardBody mem (cfgWithLive c₀ q.live)
      { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs }
      q.res (ups (projectUdpHistory h)) n tagged occ pos phase := by
    cases pendingMode with
    | normal _ b => exact b
    | unfitOrdinary _ err _ _ _ _ _ => rw [hNoErr] at err; cases err
    | unfitWildcard _ _ err _ _ _ => rw [hNoErr] at err; cases err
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
  have hPhaseSome : phase.queuedCheck.isSome = true := by rcases hPhase with rfl | rfl <;> rfl
  have hBody' := check_sources_loop_cold_wildcard_body hM' hRows hPhase base (hCNewEq ▸ p.targetOk)
    (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq]) (by rw [hCNewEq])
    rfl (by dsimp only [base]; rw [p.src6Eq, hCNewEq]) (by dsimp only [base]; exact body.config.size4_max)
    (by dsimp only [base]; exact body.config.size6_max) (by dsimp only [base]; rw [p.addrsEq, hCNewEq]; exact p.readsTarget)
    (Or.inl hNoErr) body.slotLt s.rows 0#usize out
    (by dsimp only [base, cNew, lvNew]; rw [hCNewEq]; dsimp only; rw [← p.src6Eq]; exact hloop)
    (fun j sj hj hne hr => by
      have h0 : ¬ j.val < (0#usize).val := Nat.not_lt_zero _
      simpa only [h0, ↓reduceIte] using body.fifoOther j sj hj hne hr)
    (by
      obtain ⟨sk, hR, hAt⟩ := body.fifoAtSlot
      have h0 : ¬ occ.slot.val < (0#usize).val := by scalar_tac
      refine ⟨sk, hR, ?_⟩
      simp only [h0, ↓reduceIte]
      rcases hPhase with rfl | rfl
      · exact hAt
      · exact hAt.2)
    body.emptyRow body.count body.slots body.ports body.nodup body.apart body.heldPorts
    (by rcases hPhase with rfl | rfl <;> exact body.errs) body.sentBound body.perm body.far
    body.boot body.bootstrapMode body.ephemeral body.agrees body.queueMap body.headsOther
    (fun sk hr => by rcases hPhase with rfl | rfl <;> exact body.headAtSlot sk hr)
    (fun j pk hp => by
      have ht := body.tailsReady j pk
      have hEq : (j = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome) ↔ (j = occ.slot ∧ pos = 0) := by simp [hPhaseSome]
      exact ht (by simpa [hEq] using hp))
    body.tagPresent body.emptyReady
  obtain ⟨hRun', hKept'⟩ := retainedUdpForm_refresh_step lvNew ps.run ps.kept
  have hOutEq : ({ base with rows := out } : UdpState) = { s with rows := out, source4 := UdpEffect.source4Of p.raw4 p.targetAddrs } := by
    dsimp only [base, cNew, lvNew]; rw [hCNewEq]
  have hPhEq : (if coldWildcardFallbackOk occ.family cNew.s4 cNew.s6 then ColdWildcardPhase.syncedHeld else .unchecked) = phaseNew := by
    rfl
  rw [hOutEq, hPhEq] at hBody'
  exact ⟨hRun', hKept', hBody', hNoErr⟩

end ColdWildcardCheck

#print axioms ColdWildcardPendingSync.check_sources_step

end StackGlue.Poll
