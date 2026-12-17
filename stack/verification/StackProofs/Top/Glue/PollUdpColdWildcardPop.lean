import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # Cold UDP wildcard row pop, `drop_unfit`, and `queue_failed_v6` steps

Provides the foundational table-level operations on `ColdWildcardBody` (in
`.unchecked` or `.syncedHeld`):
- `with_ups`, `with_sizes`, `with_sources` rewrappers;
- `pop_wildcard_at_head`: pops the tracked cold wildcard at `(occ.slot, 0)` via
  `Udp.refuse`, producing an ordinary `RetainedUdpNormalBody` on
  `{ uRef with send_error := none }`;
- `pop_ordinary_at_row`: pops an ordinary head on any row `i ≠ occ.slot`, or on
  row `occ.slot` when `pos > 0` (shifting `pos` to `pos - 1`);
- `ColdWildcardSizeMode` (`.normal`, `.unfitOrdinary`, `.unfitWildcard`),
  `drop_unfit_mode`, and `queue_failed_v6_step`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPop

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWcP (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `ColdWildcardBody` is invariant under extending `ups` when `handlePort` is
preserved at every row index. -/
theorem ColdWildcardBody.with_ups {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hSame : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    ColdWildcardBody mem c s q ups' n tagged occ pos phase :=
  { b with
    far := fun i hi => by rw [hSame]; exact b.far i hi,
    emptyRow := fun i hi hr => by
      obtain ⟨hne, hp, hh⟩ := b.emptyRow i hi hr
      exact ⟨hne, hp, by rw [hSame]; exact hh⟩,
    fifoOther := fun i sk hi hne hr =>
      let r := b.fifoOther i sk hi hne hr
      ⟨by rw [hSame]; exact r.handle, r.rx, r.tx⟩,
    fifoAtSlot := by
      obtain ⟨sk, hR, hAt⟩ := b.fifoAtSlot
      refine ⟨sk, hR, ?_⟩
      cases phase with
      | unchecked => exact ⟨by rw [hSame]; exact hAt.handle, hAt.rx, hAt.tx⟩
      | syncedHeld => exact ⟨hAt.1, ⟨by rw [hSame]; exact hAt.2.handle, hAt.2.rx, hAt.2.tx⟩⟩
      | prepared r =>
        exact ⟨hAt.1, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1, hAt.2.2.2.2.1,
          ⟨by rw [hSame]; exact hAt.2.2.2.2.2.handle, hAt.2.2.2.2.2.rx, hAt.2.2.2.2.2.tx⟩⟩
      | pendingUnsentRefusal _ => exact ⟨by rw [hSame]; exact hAt.handle, hAt.rx, hAt.tx⟩ }

/-- `ColdWildcardBody` updates cleanly when `size4_max`/`size6_max` change in
`c` and `s` simultaneously (in `.unchecked` or `.syncedHeld`). -/
theorem ColdWildcardBody.with_sizes {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (z4 z6 : Usize) :
    let c' : Cfg := { c with z4 := z4, z6 := z6 }
    ColdWildcardBody mem c' { s with size4_max := z4, size6_max := z6 } q ups n tagged occ pos phase := by
  intro c'
  have hCfg' : SimConfig mem c' s.source4 s.source6 z4 z6 s.addresses s.send_error s.send_error_at :=
    ⟨b.config.source4, b.config.source6, rfl, rfl, b.config.addresses, b.config.send_error,
      { b.config.cfg_ok with }⟩
  have hRowRet : ∀ {i sk pend}, RetainedRow mem c q.udp ups i sk pend → RetainedRow mem c' q.udp ups i sk pend := by
    intro i sk pend r
    obtain ⟨es, met, pay, hTx⟩ := r.tx
    obtain ⟨esR, metR, payR, rx⟩ := r.rx
    refine ⟨r.handle, ⟨esR, metR, payR, ⟨rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩⟩,
      ⟨es, met, pay, ⟨hTx.view, hTx.cap, ?_⟩⟩⟩
    exact hTx.sends.imp (fun _ _ hs => hs.with_sizes)
  have hRowWc : ∀ {sc sk pend}, ColdWildcardRow mem c q.udp ups occ pos sc sk pend →
      ColdWildcardRow mem c' q.udp ups occ pos sc sk pend := by
    intro sc sk pend r
    obtain ⟨esB, m, esA, met, pay, hTx⟩ := r.tx
    obtain ⟨esR, metR, payR, rx⟩ := r.rx
    refine ⟨r.handle, ⟨esR, metR, payR, ⟨rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩⟩,
      ⟨esB, m, esA, met, pay, ⟨hTx.view, hTx.cap, hTx.posEq, ?_, hTx.entry⟩⟩⟩
    exact hTx.ordinary.imp (fun _ _ hs => hs.with_sizes)
  exact
    { slotLt := b.slotLt, config := hCfg', bootstrapMode := b.bootstrapMode,
      ephemeral := b.ephemeral, count := b.count, slots := b.slots, ports := b.ports,
      nodup := b.nodup, apart := b.apart, heldPorts := b.heldPorts,
      errs := by rcases hPhase with rfl | rfl <;> exact b.errs,
      sentBound := b.sentBound, perm := b.perm, far := b.far,
      boot := ⟨b.boot.mode, fun p => by
        have ports := b.boot.ports p
        constructor
        · intro h
          obtain ⟨i, sock, hRow, hPort⟩ := ports.mp h
          exact ⟨i, sock, ⟨hRow.lt, hRow.row, hRow.bound, hRow.acquiring, hRow.boot⟩, hPort⟩
        · rintro ⟨i, sock, hRow, hPort⟩
          exact ports.mpr ⟨i, sock, ⟨hRow.lt, hRow.row, hRow.bound, hRow.acquiring, hRow.boot⟩, hPort⟩,
        b.boot.acquiring⟩,
      agrees := b.agrees, queueMap := b.queueMap, headsOther := b.headsOther,
      headAtSlot := fun sock hRow => by rcases hPhase with rfl | rfl <;> exact b.headAtSlot sock hRow,
      emptyRow := b.emptyRow,
      fifoOther := fun i sk hi hne hr => hRowRet (b.fifoOther i sk hi hne hr),
      fifoAtSlot := by
        rcases hPhase with rfl | rfl
        · obtain ⟨sk, hR, hAt⟩ := b.fifoAtSlot
          exact ⟨sk, hR, hRowWc hAt⟩
        · obtain ⟨sk, hR, hFb, hAt⟩ := b.fifoAtSlot
          exact ⟨sk, hR, hFb, hRowWc hAt⟩,
      tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

/-- Rewrap sources `(v4, v6, ad)` on `ColdWildcardBody` (used by `pendingCheck`). -/
theorem ColdWildcardBody.with_sources {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    {v4 : U32} {v6 : U128} {ad : Addr}
    (h4 : v4 = c.s4) (h6 : v6 = c.s6) (ha : UdpEffect.ReadsAs mem.AddressListInst ad c.addrs) :
    ColdWildcardBody mem c { s with source4 := v4, source6 := v6, addresses := ad } q ups n tagged occ pos phase :=
  { slotLt := b.slotLt,
    config := ⟨h4, h6, b.config.size4_max, b.config.size6_max, ha, b.config.send_error, b.config.cfg_ok⟩,
    bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral, count := b.count, slots := b.slots,
    ports := b.ports, nodup := b.nodup, apart := b.apart, heldPorts := b.heldPorts,
    errs := by rcases hPhase with rfl | rfl <;> exact b.errs,
    sentBound := b.sentBound, perm := b.perm, far := b.far, boot := b.boot,
    agrees := b.agrees, queueMap := b.queueMap, headsOther := b.headsOther,
    headAtSlot := fun sock hRow => by rcases hPhase with rfl | rfl <;> exact b.headAtSlot sock hRow,
    emptyRow := b.emptyRow, fifoOther := b.fifoOther,
    fifoAtSlot := by rcases hPhase with rfl | rfl <;> exact b.fifoAtSlot,
    tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

/-- Pop the tracked cold wildcard at `(occ.slot, 0)` via `Udp.refuse`: returns an
ordinary `RetainedUdpNormalBody` on `{ uRef with send_error := none }`! -/
theorem ColdWildcardBody.pop_wildcard_at_head {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s uRef : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {sock : Socket U P} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    (rows : RowsOk (uRowsWcP mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ 0 phase)
    (hNoErr : s.send_error = none)
    (hrow : (uRowsWcP mem).row s.rows occ.slot = ok (some sock))
    (href : Udp.refuse mem s occ.slot = ok uRef) :
    ∃ m, ∃ pay : Slice U8,
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        sock.tx = ok (some m) ∧
      ColdWildcardEntryMatch occ (match phase with | .unchecked => .Unchecked | _ => .Held) pay.val m ∧
      RetainedUdpNormalBody mem c { uRef with send_error := none } q ups n tagged := by
  have hWRow : ColdWildcardRow mem c q.udp ups occ 0
      (match phase with | .unchecked => .Unchecked | _ => .Held) sock (pendingAtRow occ.slot tagged) := by
    rcases hPhase with rfl | rfl
    · obtain ⟨sk0, hR0, hAt0⟩ := b.fifoAtSlot
      obtain rfl := Option.some.inj (Library.ok_inj (hrow.symm.trans hR0))
      exact hAt0
    · obtain ⟨sk0, hR0, _, hAt0⟩ := b.fifoAtSlot
      obtain rfl := Option.some.inj (Library.ok_inj (hrow.symm.trans hR0))
      exact hAt0
  obtain ⟨esBefore, m, esAfter, met, pay, hTx⟩ := hWRow.tx
  have hBeforeNil : esBefore = [] := List.eq_nil_of_length_eq_zero hTx.posEq
  subst hBeforeNil
  have hViewCons : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: esAfter) met pay := by
    simpa using hTx.view
  have hFront : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) :=
    front_view _ _ _ _ hViewCons
  unfold Udp.refuse at href
  obtain ⟨⟨o, back⟩, hrm, href⟩ := Library.bind_ok_inv href
  obtain ⟨_, _, hread, hmut⟩ := rows.law.agree s.rows occ.slot
  cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
  rw [hrow] at hread; obtain rfl := (Library.ok_inj hread).symm
  obtain ⟨qPop, hPop, href⟩ := Library.bind_ok_inv href
  cases Library.ok_inj href
  obtain ⟨qPopV, hPopV, hViewRest⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hViewCons
  have hNativePop := Library.ok_inj (hPopV.symm.trans hPop)
  subst qPopV
  let newSock : Socket U P := { sock with tx := qPop, wait_v6 := .None }
  have hwrit := rows.law.write s.rows occ.slot sock back hrm newSock
  have hRowAt : (uRowsWcP mem).row (back (some newSock)) occ.slot = ok (some newSock) := by
    simpa using hwrit.rows occ.slot
  have hRowOther : ∀ j, j ≠ occ.slot →
      (uRowsWcP mem).row (back (some newSock)) j = (uRowsWcP mem).row s.rows j :=
    fun j hj => by simpa [hj] using hwrit.rows j
  have hLookup : ∀ i sk, (uRowsWcP mem).row (back (some newSock)) i = ok (some sk) →
      (i = occ.slot ∧ sk = newSock) ∨ (i ≠ occ.slot ∧ (uRowsWcP mem).row s.rows i = ok (some sk)) := by
    intro i sk hRi
    by_cases hi : i = occ.slot
    · subst hi; exact Or.inl ⟨rfl, Option.some.inj (Library.ok_inj (hRi.symm.trans hRowAt))⟩
    · rw [hRowOther i hi] at hRi; exact Or.inr ⟨hi, hRi⟩
  have hNone : ∀ i, (uRowsWcP mem).row (back (some newSock)) i = ok none →
      i ≠ occ.slot ∧ (uRowsWcP mem).row s.rows i = ok none := by
    intro i hRi
    by_cases hi : i = occ.slot
    · subst hi; rw [hRowAt] at hRi; cases Library.ok_inj hRi
    · rw [hRowOther i hi] at hRi; exact ⟨hi, hRi⟩
  have hSlots : Udp.Host.udpSlotCount (uRowsWcP mem) (back (some newSock)) =
      Udp.Host.udpSlotCount (uRowsWcP mem) s.rows :=
    udpSlotCount_replace (uRowsWcP mem) b.count (hwrit.count.trans b.count) (fun j _ => by
      by_cases hj : j = occ.slot
      · subst hj; exact ⟨fun _ => ⟨sock, hrow⟩, fun _ => ⟨newSock, hRowAt⟩⟩
      · simp only [hRowOther j hj])
  have hSendsRest : List.Forall₂ (RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val)
      esAfter (pendingAtRow occ.slot tagged) := by simpa using hTx.ordinary
  have hErrsNil : q.udp.errors = [] := by
    have he := b.errs; rcases hPhase with rfl | rfl <;> (rw [hNoErr] at he; exact he)
  have hPhaseSome : phase.queuedCheck.isSome = true := by rcases hPhase with rfl | rfl <;> rfl
  have hAllReadyAt : ∀ p, p ∈ pendingAtRow occ.slot tagged → p.resolution = .ready := by
    intro p hp
    have ht := b.tailsReady occ.slot p
    have hc : occ.slot = occ.slot ∧ 0 = 0 ∧ phase.queuedCheck.isSome := ⟨rfl, rfl, hPhaseSome⟩
    rw [ite_eq_left hc, List.drop_zero] at ht
    exact ht hp
  have hHeads' : ResolutionHeads mem (back (some newSock)) n (fun i => (pendingAtRow i tagged).head?) := by
    intro i sk hi hRi hTxNe
    rcases hLookup i sk hRi with ⟨rfl, rfl⟩ | ⟨hNe, hOrig⟩
    · cases hPend : pendingAtRow occ.slot tagged with
      | nil =>
        rw [hPend] at hSendsRest
        cases hSendsRest
        have h0 : qPop.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hViewRest.len)
        exact (hTxNe h0).elim
      | cons p0 tl =>
        refine ⟨p0, by simp [hPend], ?_⟩
        have hr0 : p0.resolution = .ready := hAllReadyAt p0 (by rw [hPend]; simp)
        rw [hr0]; exact .ready
    · exact b.headsOther i sk hi hNe hOrig hTxNe
  have hTails' : ∀ i p, p ∈ (pendingAtRow i tagged).drop 1 → p.resolution = .ready := by
    intro i p hp
    by_cases hi : i = occ.slot
    · subst hi; exact hAllReadyAt p (List.mem_of_mem_drop hp)
    · have ht := b.tailsReady i p
      have hc : ¬ (i = occ.slot ∧ 0 = 0 ∧ phase.queuedCheck.isSome) := fun h => hi h.1
      rw [ite_eq_right hc] at ht
      exact ht hp
  refine ⟨m, pay, hFront, hTx.entry,
    { config := { b.config with send_error := Or.inl rfl },
      bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral,
      count := hwrit.count.trans b.count, slots := hSlots.trans b.slots,
      ports := fun p => by
        rw [b.ports p]; constructor
        · rintro ⟨i, s', hb, rfl⟩
          by_cases hi : i = occ.slot
          · subst hi; obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hrow))
            exact ⟨occ.slot, newSock, ⟨hb.lt, hRowAt, hb.bound⟩, rfl⟩
          · exact ⟨i, s', ⟨hb.lt, (hRowOther i hi).symm ▸ hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, s', hb, rfl⟩
          rcases hLookup i s' hb.row with ⟨rfl, rfl⟩ | ⟨_, hOrig⟩
          · exact ⟨occ.slot, sock, ⟨hb.lt, hrow, hb.bound⟩, rfl⟩
          · exact ⟨i, s', ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩,
      nodup := b.nodup,
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
        rcases hLookup i si hRi with ⟨rfl, rfl⟩ | ⟨_, hOi⟩ <;>
        rcases hLookup j sj hRj with ⟨rfl, rfl⟩ | ⟨_, hOj⟩
        · exact (hNe rfl).elim
        · exact b.apart occ.slot j sock sj hi hj hrow hOj hPi hPj hNe
        · exact b.apart i occ.slot si sock hi hj hOi hrow hPi hPj hNe
        · exact b.apart i j si sj hi hj hOi hOj hPi hPj hNe,
      heldPorts := b.heldPorts, errs := hErrsNil, sentBound := b.sentBound,
      perm := b.perm, far := b.far,
      boot := boot_replace b.boot rfl occ.slot sock newSock hrow hwrit.rows rfl rfl rfl rfl,
      agrees := b.agrees, queueMap := b.queueMap, heads := hHeads',
      emptyRow := fun i hi hRi => (b.emptyRow i hi (hNone i hRi).2).2,
      fifo := fun i sk hi hRi => by
        rcases hLookup i sk hRi with ⟨rfl, rfl⟩ | ⟨hNe, hOrig⟩
        · exact ⟨hWRow.handle, RxQueue.socket hWRow.rx rfl rfl rfl rfl, ⟨esAfter, met, pay, ⟨hViewRest, hTx.cap, hSendsRest⟩⟩⟩
        · exact b.fifoOther i sk hi hNe hOrig,
      tailsReady := hTails',
      tagPresent := fun e he => by
        obtain ⟨hi, sk, hSk⟩ := b.tagPresent e he
        by_cases hEq : e.1 = occ.slot
        · refine ⟨hi, newSock, ?_⟩
          change (uRowsWcP mem).row (back (some newSock)) e.1 = _
          rw [hEq]; exact hRowAt
        · exact ⟨hi, sk, by rw [hRowOther e.1 hEq]; exact hSk⟩,
      emptyReady := fun i sk hi hRi h0 => by
        rcases hLookup i sk hRi with ⟨rfl, rfl⟩ | ⟨_, hOrig⟩
        · rfl
        · exact b.emptyReady i sk hi hOrig h0 }⟩

/-- Pop an ordinary head entry at row `i` (`i ≠ occ.slot`, OR `i = occ.slot`
with `pos > 0`) via `Udp.refuse`, preserving the tracked cold wildcard
occurrence (shifting `pos` to `pos - 1` when `i = occ.slot`). -/
theorem ColdWildcardBody.pop_ordinary_at_row {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s uRef : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {sock : Socket U P} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (rows : RowsOk (uRowsWcP mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (inside : i.val < n.val) (hNotWc : i ≠ occ.slot ∨ 0 < pos)
    (hrow : (uRowsWcP mem).row s.rows i = ok (some sock))
    (hne : sock.tx.len ≠ 0#usize) (href : Udp.refuse mem s i = ok uRef)
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT) :
    let pos' := if i = occ.slot then pos - 1 else pos
    ∃ earlier packet later m, ∃ pay : Slice U8,
      tagged = earlier ++ (i, packet) :: later ∧
      pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
      RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧
      m.offset.val + m.len.val ≤ pay.length ∧
      let tagged' := earlier ++ later
      let q' : Udp.Host.RunWithResolution :=
        { udp := { q.udp with
            host := { q.udp.host with sent := sent' }
            sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
            errors := errs' }
          pending := tagged'.map Prod.snd }
      ColdWildcardBody mem c { uRef with send_error := se', send_error_at := sea' } q' ups n tagged'
        occ pos' phase := by
  intro pos'
  have hHeadI : ∃ packet, (pendingAtRow i tagged).head? = some packet ∧
      HeadResolution sock.wait_v6 packet.resolution := by
    by_cases hi : i = occ.slot
    · subst hi
      have hPos : pos ≠ 0 := by rcases hNotWc with h | h; exact (h rfl).elim; omega
      have hH := b.headAtSlot sock hrow
      rcases hPhase with rfl | rfl
      · change (if pos = 0 then _ else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution) at hH
        rw [ite_eq_right hPos] at hH; exact hH
      · change (if pos = 0 then _ else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution) at hH
        rw [ite_eq_right hPos] at hH; exact hH
    · exact b.headsOther i sock inside hi hrow hne
  obtain ⟨packet, hHeadEq, hHR⟩ := hHeadI
  cases hPend : pendingAtRow i tagged with
  | nil => rw [hPend] at hHeadEq; cases hHeadEq
  | cons p0 tl =>
    rw [hPend] at hHeadEq
    have sameHead := Option.some.inj hHeadEq
    subst p0
    obtain ⟨earlier, later, hSplit, hNoEarlier, _⟩ := pendingAtRow_head_position (by rw [hPend]; rfl)
    let tagged' := earlier ++ later
    have hDrop := fun j => pendingAtRow_drop_head (j := j) hSplit hNoEarlier
    -- Perform native `Udp.refuse` pop at `i`.
    unfold Udp.refuse at href
    obtain ⟨⟨o, back⟩, hrm, href⟩ := Library.bind_ok_inv href
    obtain ⟨_, _, hread, hmut⟩ := rows.law.agree s.rows i
    cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
    rw [hrow] at hread; obtain rfl := (Library.ok_inj hread).symm
    obtain ⟨qPop, hPop, href⟩ := Library.bind_ok_inv href
    cases Library.ok_inj href
    let newSock : Socket U P := { sock with tx := qPop, wait_v6 := .None }
    have hwrit := rows.law.write s.rows i sock back hrm newSock
    have hRowAt : (uRowsWcP mem).row (back (some newSock)) i = ok (some newSock) := by
      simpa using hwrit.rows i
    have hRowOther : ∀ j, j ≠ i →
        (uRowsWcP mem).row (back (some newSock)) j = (uRowsWcP mem).row s.rows j :=
      fun j hj => by simpa [hj] using hwrit.rows j
    have hLookup : ∀ j sk, (uRowsWcP mem).row (back (some newSock)) j = ok (some sk) →
        (j = i ∧ sk = newSock) ∨ (j ≠ i ∧ (uRowsWcP mem).row s.rows j = ok (some sk)) := by
      intro j sk hRj
      by_cases hj : j = i
      · subst hj; exact Or.inl ⟨rfl, Option.some.inj (Library.ok_inj (hRj.symm.trans hRowAt))⟩
      · rw [hRowOther j hj] at hRj; exact Or.inr ⟨hj, hRj⟩
    have hNone : ∀ j, (uRowsWcP mem).row (back (some newSock)) j = ok none →
        j ≠ i ∧ (uRowsWcP mem).row s.rows j = ok none := by
      intro j hRj
      by_cases hj : j = i
      · subst hj; rw [hRowAt] at hRj; cases Library.ok_inj hRj
      · rw [hRowOther j hj] at hRj; exact ⟨hj, hRj⟩
    have hSlots : Udp.Host.udpSlotCount (uRowsWcP mem) (back (some newSock)) =
        Udp.Host.udpSlotCount (uRowsWcP mem) s.rows :=
      udpSlotCount_replace (uRowsWcP mem) b.count (hwrit.count.trans b.count) (fun j _ => by
        by_cases hj : j = i
        · subst hj; exact ⟨fun _ => ⟨sock, hrow⟩, fun _ => ⟨newSock, hRowAt⟩⟩
        · simp only [hRowOther j hj])
    have hPerm' : ((List.range n.val).flatMap (fun k =>
        tagged'.filterMap fun e => if e.1.val = k then some e.2.taken else none)).Perm
        ((tagged'.map Prod.snd).map Udp.Host.PendingSend.taken) := by
      apply flatMap_filterMap_perm_map (n := n)
      intro e he
      have heOrig : e ∈ tagged := by
        rw [hSplit]
        rcases List.mem_append.mp he with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact (b.tagPresent e heOrig).1
    have hPhaseSome : phase.queuedCheck.isSome = true := by rcases hPhase with rfl | rfl <;> rfl
    have hPopReady : ∀ p, p ∈ pendingAtRow i tagged' → p.resolution = .ready := by
      intro p hp
      have hDropI : pendingAtRow i tagged' = (pendingAtRow i tagged).drop 1 := by
        rw [hDrop i, ite_eq_left rfl, hPend]
      rw [hDropI] at hp
      by_cases hC : i = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome
      · exact (hNotWc.elim (fun h => h hC.1) (fun h => by omega)).elim
      · have ht := b.tailsReady i p; rw [ite_eq_right hC] at ht; exact ht hp
    have hTails' : ∀ j p, p ∈ (pendingAtRow j tagged').drop
        (if j = occ.slot ∧ pos' = 0 ∧ phase.queuedCheck.isSome then 0 else 1) →
        p.resolution = .ready := by
      intro j p hp
      by_cases hj : j = i
      · subst hj; exact hPopReady p (List.mem_of_mem_drop hp)
      · have hSameP : pendingAtRow j tagged' = pendingAtRow j tagged := by
          rw [hDrop j, ite_eq_right hj]
        rw [hSameP] at hp
        have hSamePos : j = occ.slot → pos' = pos := fun heq => by
          have hNe : i ≠ occ.slot := fun h => hj (heq.trans h.symm)
          simp only [pos', ite_eq_right hNe]
        by_cases hC : j = occ.slot ∧ pos' = 0 ∧ phase.queuedCheck.isSome
        · have hC0 : j = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome :=
            ⟨hC.1, (hSamePos hC.1).symm.trans hC.2.1, hC.2.2⟩
          rw [ite_eq_left hC] at hp
          have ht := b.tailsReady j p; rw [ite_eq_left hC0] at ht; exact ht hp
        · have hC0 : ¬ (j = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome) := fun h =>
            hC ⟨h.1, (hSamePos h.1).trans h.2.1, h.2.2⟩
          rw [ite_eq_right hC] at hp
          have ht := b.tailsReady j p; rw [ite_eq_right hC0] at ht; exact ht hp
    -- Extract the popped head `(m, pay)` and updated row at `i` (splitting `i = occ.slot` vs `i ≠ occ.slot`).
    have hPopData : ∃ m, ∃ pay : Slice U8,
        Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
        RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧
        m.offset.val + m.len.val ≤ pay.length ∧
        (i ≠ occ.slot → RetainedRow mem c q.udp ups i newSock (pendingAtRow i tagged')) ∧
        (i = occ.slot → match phase with
          | .unchecked => ColdWildcardRow mem c q.udp ups occ pos' .Unchecked newSock (pendingAtRow i tagged')
          | .syncedHeld => coldWildcardFallbackOk occ.family c.s4 c.s6 = true ∧
              ColdWildcardRow mem c q.udp ups occ pos' .Held newSock (pendingAtRow i tagged')
          | _ => True) := by
      by_cases hi : i = occ.slot
      · subst hi
        have hPosGt : 0 < pos := hNotWc.elim (fun h => (h rfl).elim) id
        obtain ⟨sk0, hR0, hAt0⟩ := b.fifoAtSlot
        have sameSocket := Option.some.inj (Library.ok_inj (hR0.symm.trans hrow))
        subst sk0
        have extractWc : ∀ {sc : SourceCheck},
            ColdWildcardRow mem c q.udp ups occ pos sc sock (pendingAtRow occ.slot tagged) →
            ∃ m, ∃ pay : Slice U8,
              Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
                mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
              RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧
              m.offset.val + m.len.val ≤ pay.length ∧
              ColdWildcardRow mem c q.udp ups occ pos' sc newSock (pendingAtRow occ.slot tagged') := by
          intro sc hWR
          obtain ⟨esBefore, mWc, esAfter, met, pay, hTx⟩ := hWR.tx
          cases esBefore with
          | nil => have := hTx.posEq; simp at this; omega
          | cons m0 esB =>
            have hViewCons : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
                mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m0 :: (esB ++ [mWc] ++ esAfter)) met pay := by
              simpa [List.cons_append] using hTx.view
            have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst hViewCons
            obtain ⟨qPopV, hPopV, hViewRest⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst hViewCons
            obtain rfl := Library.ok_inj (hPop.symm.trans hPopV)
            have hBounds : m0.offset.val + m0.len.val ≤ pay.length :=
              UdpRing.layout_bounds hViewCons.layout (UdpQueue.run m0) (List.mem_map.2 ⟨m0, List.mem_cons_self, rfl⟩)
            have hOrd := hTx.ordinary
            rw [hPend, List.cons_append] at hOrd
            cases hOrd with
            | cons hSendM0 hSendRest =>
              have hDropAt : pendingAtRow occ.slot tagged' = tl := by
                rw [hDrop occ.slot, ite_eq_left rfl, hPend]; rfl
              have hPos'Eq : esB.length = pos' := by
                have := hTx.posEq; simp [pos'] at this ⊢; omega
              exact ⟨m0, pay, hFront, hSendM0, hBounds,
                ⟨hWR.handle, RxQueue.socket hWR.rx rfl rfl rfl rfl, ⟨esB, mWc, esAfter, met, pay,
                  ⟨hViewRest, hTx.cap, hPos'Eq, hDropAt ▸ hSendRest, hTx.entry⟩⟩⟩⟩
        rcases hPhase with rfl | rfl
        · obtain ⟨m0, pay, hFr, hSm, hBd, hRow'⟩ := extractWc hAt0
          exact ⟨m0, pay, hFr, hSm, hBd, fun h => (h rfl).elim, fun _ => hRow'⟩
        · obtain ⟨m0, pay, hFr, hSm, hBd, hRow'⟩ := extractWc hAt0.2
          exact ⟨m0, pay, hFr, hSm, hBd, fun h => (h rfl).elim, fun _ => ⟨hAt0.1, hRow'⟩⟩
      · have hR := b.fifoOther i sock inside hi hrow
        obtain ⟨es, met, pay, hTx⟩ := hR.tx
        cases es with
        | nil =>
          have h0 : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hTx.view.len)
          exact (hne h0).elim
        | cons m0 esRest =>
          have hFront := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
          obtain ⟨qPopV, hPopV, hViewRest⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
          obtain rfl := Library.ok_inj (hPop.symm.trans hPopV)
          have hBounds : m0.offset.val + m0.len.val ≤ pay.length :=
            UdpRing.layout_bounds hTx.view.layout (UdpQueue.run m0) (List.mem_map.2 ⟨m0, List.mem_cons_self, rfl⟩)
          have hSends := hTx.sends; rw [hPend] at hSends
          cases hSends with
          | cons hSendM0 hSendRest =>
            have hDropAt : pendingAtRow i tagged' = tl := by rw [hDrop i, ite_eq_left rfl, hPend]; rfl
            exact ⟨m0, pay, hFront, hSendM0, hBounds,
              fun _ => ⟨hR.handle, RxQueue.socket hR.rx rfl rfl rfl rfl, ⟨esRest, met, pay, ⟨hViewRest, hTx.cap, hDropAt ▸ hSendRest⟩⟩⟩,
              fun h => (hi h).elim⟩
    obtain ⟨m0, pay, hFront, hSendM0, hBounds, hRowOtherUpd, hRowSlotUpd⟩ := hPopData
    let q' : Udp.Host.RunWithResolution :=
      { udp := { q.udp with
          host := { q.udp.host with sent := sent' }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := errs' }
        pending := tagged'.map Prod.snd }
    refine ⟨earlier, packet, later, m0, pay, hSplit, hNoEarlier, hHR, hFront, hSendM0, hBounds,
      { slotLt := b.slotLt,
        config := { b.config with send_error := hsea' },
        bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral,
        count := hwrit.count.trans b.count, slots := hSlots.trans b.slots,
        ports := fun p => by
          rw [b.ports p]; constructor
          · rintro ⟨j, s', hb, rfl⟩
            by_cases hj : j = i
            · subst j
              have sameSocket := Option.some.inj (Library.ok_inj (hb.row.symm.trans hrow))
              subst s'
              exact ⟨i, newSock, ⟨hb.lt, hRowAt, hb.bound⟩, rfl⟩
            · exact ⟨j, s', ⟨hb.lt, (hRowOther j hj).symm ▸ hb.row, hb.bound⟩, rfl⟩
          · rintro ⟨j, s', hb, rfl⟩
            rcases hLookup j s' hb.row with ⟨hJ, hS⟩ | ⟨_, hOrig⟩
            · subst j; subst s'; exact ⟨i, sock, ⟨hb.lt, hrow, hb.bound⟩, rfl⟩
            · exact ⟨j, s', ⟨hb.lt, hOrig, hb.bound⟩, rfl⟩,
        nodup := b.nodup,
        apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => by
          rcases hLookup j sj hRj with ⟨hJ, hSj⟩ | ⟨_, hOj⟩ <;>
          rcases hLookup k sk hRk with ⟨hK, hSk⟩ | ⟨_, hOk⟩
          · exact (hNe (hJ.trans hK.symm)).elim
          · subst j; subst sj; exact b.apart i k sock sk hj hk hrow hOk hPj hPk hNe
          · subst k; subst sk; exact b.apart j i sj sock hj hk hOj hrow hPj hPk hNe
          · exact b.apart j k sj sk hj hk hOj hOk hPj hPk hNe,
        heldPorts := b.heldPorts,
        errs := by rcases hPhase with rfl | rfl <;> exact herrs',
        sentBound := hbound', perm := hPerm', far := b.far,
        boot := boot_replace b.boot rfl i sock newSock hrow hwrit.rows rfl rfl rfl rfl,
        agrees := rfl, queueMap := rfl,
        headsOther := fun j sk hj hNeSlot hRj hTxNe => by
          rcases hLookup j sk hRj with ⟨rfl, rfl⟩ | ⟨hNeI, hOrig⟩
          · have hR := hRowOtherUpd hNeSlot
            obtain ⟨es, met, pay', hTx'⟩ := hR.tx
            cases hP : pendingAtRow j tagged' with
            | nil =>
              rw [hP] at hTx'; cases hTx'.sends
              have h0 : qPop.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hTx'.view.len)
              exact (hTxNe h0).elim
            | cons px _ =>
              exact ⟨px, rfl, by rw [hPopReady px (by rw [hP]; simp)]; exact .ready⟩
          · rw [hDrop j, ite_eq_right hNeI]
            exact b.headsOther j sk hj hNeSlot hOrig hTxNe,
        headAtSlot := fun sk hRsk => by
          rcases hLookup occ.slot sk hRsk with ⟨hEq, rfl⟩ | ⟨hNeI, hOrig⟩
          · subst i
            have knownHead (check : SourceCheck)
                (row : ColdWildcardRow mem c q.udp ups occ pos' check newSock
                  (pendingAtRow occ.slot tagged')) :
                if pos' = 0 then newSock.wait_v6 = .None else
                  ∃ packet, (pendingAtRow occ.slot tagged').head? = some packet ∧
                    HeadResolution newSock.wait_v6 packet.resolution := by
              by_cases hp0 : pos' = 0
              · rw [ite_eq_left hp0]
              · rw [ite_eq_right hp0]
                obtain ⟨esB, _, _, _, _, hTx'⟩ := row.tx
                cases hP : pendingAtRow occ.slot tagged' with
                | nil =>
                  have hOrd := hTx'.ordinary
                  rw [hP] at hOrd
                  have hL := List.Forall₂.length_eq hOrd
                  simp only [List.length_append, List.length_nil] at hL
                  exact (hp0 (hTx'.posEq.symm.trans (Nat.eq_zero_of_add_eq_zero_right hL))).elim
                | cons px _ =>
                  refine ⟨px, rfl, ?_⟩
                  rw [hPopReady px (by rw [hP]; simp)]
                  exact .ready
            rcases hPhase with rfl | rfl
            · exact knownHead .Unchecked (hRowSlotUpd rfl)
            · exact knownHead .Held (hRowSlotUpd rfl).2
          · have hPosSame : pos' = pos := by simp only [pos', ite_eq_right (Ne.symm hNeI)]
            have hP := hDrop occ.slot; rw [ite_eq_right hNeI] at hP
            have previous := b.headAtSlot sk hOrig
            rcases hPhase with rfl | rfl <;>
              change (if pos' = 0 then sk.wait_v6 = .None else
                ∃ packet, (pendingAtRow occ.slot tagged').head? = some packet ∧ HeadResolution sk.wait_v6 packet.resolution) <;>
              rw [hPosSame, hP] <;> exact previous,
        emptyRow := fun j hj hRj => by
          obtain ⟨hNeI, hOrig⟩ := hNone j hRj
          obtain ⟨hNeS, hP0, hH0⟩ := b.emptyRow j hj hOrig
          exact ⟨hNeS, by rw [hDrop j, ite_eq_right hNeI]; exact hP0, hH0⟩,
        fifoOther := fun j sk hj hNeSlot hRj => by
          rcases hLookup j sk hRj with ⟨rfl, rfl⟩ | ⟨hNeI, hOrig⟩
          · have r := hRowOtherUpd hNeSlot
            exact ⟨r.handle, r.rx, r.tx⟩
          · rw [hDrop j, ite_eq_right hNeI]
            have r := b.fifoOther j sk hj hNeSlot hOrig
            exact ⟨r.handle, r.rx, r.tx⟩,
        fifoAtSlot := by
          by_cases hEq : i = occ.slot
          · subst hEq
            refine ⟨newSock, hRowAt, ?_⟩
            rcases hPhase with rfl | rfl
            · have row := hRowSlotUpd rfl
              change ColdWildcardRow mem c q'.udp ups occ pos' .Unchecked newSock (pendingAtRow occ.slot tagged')
              exact ⟨row.handle, row.rx, row.tx⟩
            · obtain ⟨fallback, row⟩ := hRowSlotUpd rfl
              change coldWildcardFallbackOk occ.family c.s4 c.s6 = true ∧
                ColdWildcardRow mem c q'.udp ups occ pos' .Held newSock (pendingAtRow occ.slot tagged')
              exact ⟨fallback, row.handle, row.rx, row.tx⟩
          · obtain ⟨sk0, hR0, hAt0⟩ := b.fifoAtSlot
            have hPosSame : pos' = pos := by simp only [pos', ite_eq_right hEq]
            have hP := hDrop occ.slot; rw [ite_eq_right (Ne.symm hEq)] at hP
            refine ⟨sk0, (hRowOther occ.slot (Ne.symm hEq)).trans hR0, ?_⟩
            rcases hPhase with rfl | rfl
            · change ColdWildcardRow mem c q'.udp ups occ pos' .Unchecked sk0 (pendingAtRow occ.slot tagged')
              rw [hPosSame, hP]
              exact ⟨hAt0.handle, hAt0.rx, hAt0.tx⟩
            · change coldWildcardFallbackOk occ.family c.s4 c.s6 = true ∧
                ColdWildcardRow mem c q'.udp ups occ pos' .Held sk0 (pendingAtRow occ.slot tagged')
              rw [hPosSame, hP]
              exact ⟨hAt0.1, hAt0.2.handle, hAt0.2.rx, hAt0.2.tx⟩,
        tailsReady := hTails',
        tagPresent := fun e he => by
          have hMem0 : e ∈ tagged := by
            rw [hSplit]
            rcases List.mem_append.mp he with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
          obtain ⟨hj, sk, hSk⟩ := b.tagPresent e hMem0
          by_cases hEq : e.1 = i
          · refine ⟨hj, newSock, ?_⟩
            change (uRowsWcP mem).row (back (some newSock)) e.1 = _
            rw [hEq]; exact hRowAt
          · exact ⟨hj, sk, by rw [hRowOther e.1 hEq]; exact hSk⟩,
        emptyReady := fun j sk hj hRj h0 => by
          rcases hLookup j sk hRj with ⟨rfl, rfl⟩ | ⟨_, hOrig⟩
          · rfl
          · exact b.emptyReady j sk hj hOrig h0 }⟩

end ColdWildcardPop

#print axioms ColdWildcardBody.with_ups
#print axioms ColdWildcardBody.with_sizes
#print axioms ColdWildcardBody.with_sources
#print axioms ColdWildcardBody.pop_wildcard_at_head
#print axioms ColdWildcardBody.pop_ordinary_at_row

end StackGlue.Poll
