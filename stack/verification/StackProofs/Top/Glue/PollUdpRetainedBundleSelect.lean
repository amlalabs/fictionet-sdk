import StackProofs.Top.Glue.PollUdpRetainedBundleRecovery
import UdpLayer.Step.Pull
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit

/-! Retained-source sender selection, single-row recheck, `queue_failed_v6`
totality, and raw `Takes.pull` (`MeetsRfc.pull`) on `RetainedUdpBundleState` /
`RetainedUdpBundleRel` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSelectAndPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsSel (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- IPv4 packets never acquire an IPv6 resolution marker in any
`retainedUdpForm` run. -/
theorem ipv4SendsReady_of_retained_run {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q) :
    Udp.Host.Ipv4SendsReady q.res.pending := by
  induction run with
  | nil hinit =>
    rw [hinit.2]; intro _ hm; cases hm
  | snoc _ hstep ih =>
    rename_i l' q1 ev q2
    cases ev with
    | configured ce =>
      cases ce with
      | pull pe =>
        cases pe with
        | base _ => exact Udp.Host.ResolutionEvent.ipv4_ready hstep.2 ih
        | reportPull _ => dsimp only [RetainedUdpEvent.step, UdpConfiguredEvent.step] at hstep; subst hstep; exact ih
      | configure _ => dsimp only [RetainedUdpEvent.step, UdpConfiguredEvent.step] at hstep; subst hstep; exact ih
    | refresh _ =>
      dsimp only [RetainedUdpEvent.step] at hstep; subst hstep; exact ih
    | retainedSend _ _ _ _ =>
      obtain ⟨_, _, _, _, earlier, packet, later, hPend, _, _, _, _, hPend', _⟩ := hstep
      intro p hp hv4
      rw [hPend'] at hp
      apply ih p _ hv4
      rw [hPend]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
    | retainedRefuse _ _ _ _ _ =>
      obtain ⟨_, _, _, _, earlier, packet, later, hPend, _, _, _, _, hPend', _⟩ := hstep
      intro p hp hv4
      rw [hPend'] at hp
      apply ih p _ hv4
      rw [hPend]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)

/-- Any sendable (`Held` or `Unspecified`) `RetainedSendOf` entry satisfies
`SendOf` on `committedReq ps.request ps.taken.source` with `ended = false`,
letting `sendable_ipSend` produce `RetainedSendAllowed` and `downRel` directly. -/
theorem RetainedSendOf.toSendOf_committed {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports boots pay m ps)
    (hLive : ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
      o.check ≠ .Withdrawn ∧ o.check ≠ .Revoked) :
    ps.taken.ended = false ∧
    SendOf c pay m ⟨committedReq ps.request ps.taken.source, some (toAddress m.local), false⟩ := by
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  obtain ⟨hNotW, hNotR⟩ := hLive o hEnt
  have hReq : committedReq ps.request ps.taken.source = { ps.request with source := some (toAddress m.local) } := by
    rw [h.reported]; rfl
  have hEnd : ps.taken.ended = false := by
    rw [h.ended]
    rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
    · simp [revokedEntry, hEnt, hbs.unspecified]
    · exact (hNotR hrv.revoked).elim
    · simp [revokedEntry, hEnt, hH]
    · exact (hNotW hW).elim
  refine ⟨hEnd, ?_⟩
  refine
    { outbound := ⟨o, hEnt, by rw [hReq]; exact hSp, by rw [hReq]; exact hTos,
        by rw [hReq]; exact hTtl, by rw [hReq]; exact hDf, ?_⟩
      destination := by rw [hReq]; exact h.destination
      dst_port := by rw [hReq]; exact h.dst_port
      data := by rw [hReq]; exact h.data
      no_options := by rw [hReq]; exact h.no_options
      source := by
        change Udp.Host.sendSource (sendFactsOf c [] [] (committedReq ps.request ps.taken.source))
          (committedReq ps.request ps.taken.source) = some (toAddress m.local)
        rw [hReq]; rfl
      reported := rfl
      fits := h.fits
      ended := by
        rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
        · simp [revokedEntry, hEnt, hbs.unspecified]
        · exact (hNotR hrv.revoked).elim
        · simp [revokedEntry, hEnt, hH]
        · exact (hNotW hW).elim }
  rcases hKind with hbs | hrv | ⟨hH, hcs, _, _⟩ | ⟨hW, _, _, _⟩
  · exact Or.inr (Or.inl ⟨hbs.unspecified, hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, by rw [hReq]⟩)
  · exact (hNotR hrv.revoked).elim
  · exact Or.inl (hH ▸ hcs)
  · exact (hNotW hW).elim

theorem RetainedUdpNormalBody.with_chosen {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n chosen' : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    RetainedUdpNormalBody mem c { s with chosen := chosen' } q ups n tagged := by
  cases b; constructor <;> assumption

theorem RetainedUdpNormalBody.with_deferred_clear {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {rows' : Rows} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRowsSel mem))
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (hcl : ClearDeferredLoopOut mem s.rows n 0#usize rows') :
    RetainedUdpNormalBody mem c { s with rows := rows', deferred_at := core.num.U64.MAX } q ups n tagged := by
  have hrel : ∀ i, i.val < n.val →
      ((uRowsSel mem).row s.rows i = ok none → (uRowsSel mem).row rows' i = ok none) ∧
      (∀ sock, (uRowsSel mem).row s.rows i = ok (some sock) →
        (uRowsSel mem).row rows' i = ok (some { sock with deferred := false })) :=
    fun i hi => hcl.after i (Nat.zero_le _) hi
  have hback : ∀ i sk, i.val < n.val → (uRowsSel mem).row rows' i = ok (some sk) →
      ∃ s0, (uRowsSel mem).row s.rows i = ok (some s0) ∧ sk = { s0 with deferred := false } := by
    intro i sk hi hsi
    obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
    rcases o with _ | s0
    · rw [(hrel i hi).1 acc.row] at hsi; cases Library.ok_inj hsi
    · rw [(hrel i hi).2 s0 acc.row] at hsi
      exact ⟨s0, acc.row, (Option.some.inj (Library.ok_inj hsi)).symm⟩
  have hnoneBack : ∀ i, i.val < n.val → (uRowsSel mem).row rows' i = ok none →
      (uRowsSel mem).row s.rows i = ok none := by
    intro i hi hni
    obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
    rcases o with _ | s0
    · exact acc.row
    · rw [(hrel i hi).2 s0 acc.row] at hni; cases Library.ok_inj hni
  exact
    { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral,
      count := hcl.row_count, slots := hcl.slots.trans b.slots,
      ports := fun p => by
        rw [b.ports p]; constructor
        · rintro ⟨i, s0, hb, rfl⟩
          exact ⟨i, { s0 with deferred := false }, ⟨hb.lt, (hrel i hb.lt).2 s0 hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨i, sk, hb, rfl⟩
          obtain ⟨s0, h0, rfl⟩ := hback i sk hb.lt hb.row
          exact ⟨i, s0, ⟨hb.lt, h0, hb.bound⟩, rfl⟩
      nodup := b.nodup,
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
        obtain ⟨si0, h0i, rfl⟩ := hback i si hi hRi
        obtain ⟨sj0, h0j, rfl⟩ := hback j sj hj hRj
        exact b.apart i j si0 sj0 hi hj h0i h0j hPi hPj hNe
      heldPorts := b.heldPorts, errs := b.errs, sentBound := b.sentBound, perm := b.perm,
      far := b.far,
      boot := ⟨b.boot.mode, fun p => by
          rw [b.boot.ports p]; constructor
          · rintro ⟨i, s0, hb, rfl⟩
            exact ⟨i, { s0 with deferred := false }, ⟨hb.lt, (hrel i hb.lt).2 s0 hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rintro ⟨i, sk, hb, rfl⟩
            obtain ⟨s0, h0, rfl⟩ := hback i sk hb.lt hb.row
            exact ⟨i, s0, ⟨hb.lt, h0, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
        fun i sk hi hR hAcq => by
          obtain ⟨s0, h0, rfl⟩ := hback i sk hi hR
          have old := b.boot.acquiring i s0 hi h0 hAcq
          exact ⟨old.port_ne, old.address, old.remote⟩⟩,
      agrees := b.agrees, queueMap := b.queueMap,
      heads := fun i sk hi hR hNe => by
        obtain ⟨s0, h0, rfl⟩ := hback i sk hi hR
        exact b.heads i s0 hi h0 hNe
      emptyRow := fun i hi hN => b.emptyRow i hi (hnoneBack i hi hN)
      fifo := fun i sk hi hR => by
        obtain ⟨s0, h0, rfl⟩ := hback i sk hi hR
        have r0 := b.fifo i s0 hi h0
        obtain ⟨esR, metR, payR, hRxR⟩ := r0.rx
        exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hRxR.view, hRxR.cap, hRxR.datagrams, hRxR.unbound, hRxR.held⟩⟩, r0.tx⟩
      tailsReady := b.tailsReady,
      tagPresent := fun e he => by
        obtain ⟨hi, s0, h0⟩ := b.tagPresent e he
        exact ⟨hi, { s0 with deferred := false }, (hrel e.1 hi).2 s0 h0⟩
      emptyReady := fun i sk hi hR h0 => by
        obtain ⟨s0, hs0, rfl⟩ := hback i sk hi hR
        exact b.emptyReady i s0 hi hs0 h0 }

/-- Shared sender-selection receipt for `RetainedUdpNormalBody`. -/
structure RetainedSelectSenderOut (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution) (ups : List Up')
    (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) (now : U64)
    (s1 : UdpState) (r : Option Usize) : Prop where
  sel : (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
        ok (u2, at1)) = ok (s1, r)
  body : RetainedUdpNormalBody mem c s1 q ups n tagged
  send_error : s1.send_error = s.send_error
  send_error_at : s1.send_error_at = s.send_error_at
  turn : s1.turn = s.turn
  deferred_at : s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now
  cleared : s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at → s1.deferred_at = core.num.U64.MAX
  idem : ∀ u : UdpState, u.rows = s1.rows → u.turn = s1.turn → u.deferred_at = s1.deferred_at →
    (if u.deferred_at = core.num.U64.MAX then do
      let at1 ← Udp.next_sender mem u
      ok (u, at1)
    else do
      let (at1, u2) ← Udp.next_sender_maybe_deferred mem u now
      ok (u2, at1)) = ok (u, r)
  found : match r with
    | some at' => at'.val < n.val ∧ ∃ sock, (uRowsSel mem).row s1.rows at' = ok (some sock) ∧ sock.tx.len ≠ 0#usize
    | none => ∀ i sock, i.val < n.val → (uRowsSel mem).row s1.rows i = ok (some sock) →
        sock.tx.len = 0#usize ∨ (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
  kept : SelectKept mem s s1 n now
  fresh : ∀ at', r = some at' → ∀ sock,
    (uRowsSel mem).row s1.rows at' = ok (some sock) → sock.deferred = true → s1.deferred_at = core.num.U64.MAX

/-- Sender selection for `RetainedUdpNormalBody` (used by both `prepare` and `pull`). -/
theorem select_sender_retained {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSel mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) (now : U64) :
    ∃ s1 r, RetainedSelectSenderOut mem c s q ups n tagged now s1 r := by
  have hnext_of : ∀ (u : UdpState), (uRowsSel mem).count u.rows = ok n → ∃ r, NextSenderOut mem u n r := by
    intro u hucnt
    have hrow : ∀ i, ∃ o, (uRowsSel mem).row u.rows i = ok o := fun i =>
      let ⟨o, _, acc⟩ := rows.law.agree u.rows i; ⟨o, acc.row⟩
    set a0 : Usize := if u.turn < n then u.turn else 0#usize with ha0
    obtain ⟨r, hr, hm⟩ := next_sender_loop_spec mem u.rows n a0.val hrow n.val a0 0#usize
      (by simp) (by simp) (fun h => by
        simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
        rw [Nat.mod_eq_of_lt]; rw [ha0]; split
        · scalar_tac
        · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
    have hns : ∀ u' : UdpState, u'.rows = u.rows → u'.turn = u.turn → Udp.next_sender mem u' = ok r := by
      intro u' hr' ht'
      unfold Udp.next_sender; simp only [hr', ht', hucnt, bind_ok]
      rw [show (if u.turn < n then ok u.turn else ok 0#usize : Result Usize) = ok a0 by
        rw [ha0]; split <;> rfl, bind_ok]; exact hr
    refine ⟨r, ⟨hns u rfl rfl, hns, ?_⟩⟩
    rcases r with _ | at'
    · intro i sock hi hsi
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm sock hsi
    · exact ⟨hm.below, hm.queued⟩
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hno⟩ := hnext_of s b.count
    refine ⟨s, r, ⟨by simp [hdef, hno.answer], b, rfl, rfl, rfl, Or.inl hdef,
      fun h => absurd hdef h, fun u hr ht hd => by simp [hd, hdef, hno.stable u hr ht],
      ?_, Or.inl ⟨rfl, rfl⟩, fun _ _ _ _ _ => hdef⟩⟩
    rcases r with _ | at'
    · intro i sock hi hsi; exact Or.inl (hno.found i sock hi hsi)
    · exact hno.found
  · by_cases hnow : now = s.deferred_at
    · have hrow : ∀ i, ∃ o, (uRowsSel mem).row s.rows i = ok o := fun i =>
        let ⟨o, _, acc⟩ := rows.law.agree s.rows i; ⟨o, acc.row⟩
      set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
      obtain ⟨r, hr, hm⟩ := next_sender_deferred_loop_spec mem s.rows n a0.val hrow n.val a0 0#usize
        (by simp) (by simp) (fun h => by
          simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
          rw [Nat.mod_eq_of_lt]; rw [ha0]; split
          · scalar_tac
          · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
      have hnsd : ∀ u' : UdpState, u'.rows = s.rows → u'.turn = s.turn → Udp.next_sender_deferred mem u' = ok r := by
        intro u' hr' ht'
        unfold Udp.next_sender_deferred; simp only [hr', ht', b.count, bind_ok]
        rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
          rw [ha0]; split <;> rfl, bind_ok]; exact hr
      refine ⟨s, r, ⟨by simp [hdef, Udp.next_sender_maybe_deferred, hnow, hnsd s rfl rfl], b,
        rfl, rfl, rfl, Or.inr hnow.symm, fun _ hne => absurd hnow hne,
        fun u hr ht hd => by simp [hd, hdef, Udp.next_sender_maybe_deferred, hnow, hnsd u hr ht],
        ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩⟩
      · rcases r with _ | at'
        · intro i sock hi hsi
          obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
          exact (hm k (by simp) hk i hkv.symm sock hsi).imp id (fun h => ⟨hnow.symm, hdef, h⟩)
        · exact ⟨hm.1, let ⟨sk, hsk, hne, _⟩ := hm.2; ⟨sk, hsk, hne⟩⟩
      · intro at' hr' sock hsock hdt
        rw [hr'] at hm
        obtain ⟨sk, hsk, _, hfd⟩ := hm.2
        rw [hsock] at hsk; obtain rfl := Option.some.inj (Library.ok_inj hsk)
        rw [hdt] at hfd; cases hfd
    · obtain ⟨rows', hcl⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows (by simp) (by simp) b.count
      let sClr : UdpState := { s with rows := rows', deferred_at := core.num.U64.MAX }
      have hClr : Udp.clear_deferred mem s = ok sClr := by unfold Udp.clear_deferred; simp [b.count, hcl.loop, sClr]
      have bClr := b.with_deferred_clear rows hcl
      obtain ⟨r, hno⟩ := hnext_of sClr bClr.count
      have hSel : Udp.next_sender_maybe_deferred mem s now = ok (r, sClr) := by
        unfold Udp.next_sender_maybe_deferred
        simp only [show (now != s.deferred_at) = true from bne_iff_ne.mpr hnow, ↓reduceIte, hClr, bind_ok, hno.answer]
      refine ⟨sClr, r, ⟨by simp [hdef, hSel], bClr, rfl, rfl, rfl, Or.inl rfl, fun _ _ => rfl,
        fun u hr ht hd => by
          have hFresh : u.deferred_at = core.num.U64.MAX := hd
          simp only [hFresh, ↓reduceIte, hno.stable u hr ht, bind_ok], ?_,
        Or.inr ⟨hdef, hnow, rfl, fun i hi => hcl.after i (Nat.zero_le _) hi⟩,
        fun _ _ _ _ _ => rfl⟩⟩
      rcases r with _ | at'
      · intro i sock hi hsi; exact Or.inl (hno.found i sock hi hsi)
      · exact hno.found

/-- Recheck one row's `tx` queue via `Socket.check_source` at the same live
configuration `c`, preserving `RetainedUdpNormalBody`. -/
theorem RetainedUdpNormalBody.socket_check_source_row {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsSel mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize} {sock : Socket U P}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (inside : i.val < n.val) (hrow : (uRowsSel mem).row s.rows i = ok (some sock))
    {back : Option (Socket U P) → Rows}
    (hrm : (uRowsSel mem).row_mut s.rows i = ok (some sock, back)) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s.source4 s.source6
        s.addresses = ok sock' ∧
      sock'.port = sock.port ∧ sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
      sock'.rx = sock.rx ∧ sock'.deferred = sock.deferred ∧ sock'.bootstrap = sock.bootstrap ∧
      sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
      RetainedUdpNormalBody mem c { s with rows := back (some sock') } q ups n tagged := by
  have r0 := b.fifo i sock inside hrow
  obtain ⟨sock', hCheck, hPo, hAd, hRe, hRx, hDf, hBt, hW6, hTxLen, hRow'⟩ :=
    socket_check_source_retained_live hM b.config.cfg_ok rfl rfl r0 s.addresses b.config.addresses
  rw [← b.config.source4, ← b.config.source6] at hCheck
  have hwrit := rows.law.write s.rows i sock back hrm sock'
  have hSlots' := (udpSlotCount_row_mut (uRowsSel mem) rows (s1 := sock') b.count hrow hrm).trans b.slots
  have hPoEq : portOfSock sock' = portOfSock sock := by simp [portOfSock, hPo, hAd, hRe]
  refine ⟨sock', hCheck, hPo, hAd, hRe, hRx, hDf, hBt, hW6, hTxLen,
    { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral,
      count := hwrit.count.trans b.count, slots := hSlots',
      ports := fun p => by
        rw [b.ports p]; constructor
        · rintro ⟨j, sk, hb, rfl⟩
          by_cases hE : j = i
          · subst hE; obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hrow))
            exact ⟨j, sock', ⟨hb.lt, by rw [hwrit.rows j, ite_eq_left rfl], by rw [hPo]; exact hb.bound⟩, hPoEq.symm⟩
          · exact ⟨j, sk, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right hE]; exact hb.row, hb.bound⟩, rfl⟩
        · rintro ⟨j, sk, hb, rfl⟩
          have hrj := hb.row; rw [hwrit.rows j] at hrj
          by_cases hE : j = i
          · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hrj; subst sk
            exact ⟨j, sock, ⟨hb.lt, hrow, by rw [← hPo]; exact hb.bound⟩, hPoEq⟩
          · rw [ite_eq_right hE] at hrj; exact ⟨j, sk, ⟨hb.lt, hrj, hb.bound⟩, rfl⟩
      nodup := b.nodup,
      apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => by
        rw [hwrit.rows j] at hRj; rw [hwrit.rows k] at hRk
        by_cases hEj : j = i <;> by_cases hEk : k = i
        · exact (hNe (hEj.trans hEk.symm)).elim
        · subst hEj; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRj; subst sj
          rw [ite_eq_right hEk] at hRk; rw [hPoEq]
          exact b.apart j k sock sk hj hk hrow hRk (by rw [← hPo]; exact hPj) hPk hNe
        · subst hEk; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRk; subst sk
          rw [ite_eq_right hEj] at hRj; rw [hPoEq]
          exact b.apart j k sj sock hj hk hRj hrow hPj (by rw [← hPo]; exact hPk) hNe
        · rw [ite_eq_right hEj] at hRj; rw [ite_eq_right hEk] at hRk
          exact b.apart j k sj sk hj hk hRj hRk hPj hPk hNe
      heldPorts := b.heldPorts, errs := b.errs, sentBound := b.sentBound, perm := b.perm,
      far := b.far,
      boot := ⟨b.boot.mode, fun p => by
          rw [b.boot.ports p]; constructor
          · rintro ⟨j, sk, hb, rfl⟩
            by_cases hE : j = i
            · subst hE; obtain rfl := Option.some.inj (Library.ok_inj (hb.row.symm.trans hrow))
              exact ⟨j, sock', ⟨hb.lt, by rw [hwrit.rows j, ite_eq_left rfl], by rw [hPo]; exact hb.bound,
                by rw [hBt]; exact hb.acquiring, hb.boot⟩, hPoEq.symm⟩
            · exact ⟨j, sk, ⟨hb.lt, by rw [hwrit.rows j, ite_eq_right hE]; exact hb.row, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩
          · rintro ⟨j, sk, hb, rfl⟩
            have hrj := hb.row; rw [hwrit.rows j] at hrj
            by_cases hE : j = i
            · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hrj; subst sk
              exact ⟨j, sock, ⟨hb.lt, hrow, by rw [← hPo]; exact hb.bound, by rw [← hBt]; exact hb.acquiring, hb.boot⟩, hPoEq⟩
            · rw [ite_eq_right hE] at hrj; exact ⟨j, sk, ⟨hb.lt, hrj, hb.bound, hb.acquiring, hb.boot⟩, rfl⟩,
        fun j sk hj hR hAcq => by
          rw [hwrit.rows j] at hR
          by_cases hE : j = i
          · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
            have hb := b.boot.acquiring j sock hj hrow (by rw [← hBt]; exact hAcq)
            exact ⟨by rw [hPo]; exact hb.port_ne, by rw [hAd]; exact hb.address, by rw [hRe]; exact hb.remote⟩
          · rw [ite_eq_right hE] at hR; exact b.boot.acquiring j sk hj hR hAcq⟩,
      agrees := b.agrees, queueMap := b.queueMap,
      heads := fun j sk hj hR hNe => by
        rw [hwrit.rows j] at hR
        by_cases hE : j = i
        · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
          rw [hW6]; exact b.heads j sock hj hrow (by rw [← hTxLen]; exact hNe)
        · rw [ite_eq_right hE] at hR; exact b.heads j sk hj hR hNe
      emptyRow := fun j hj hN => by
        rw [hwrit.rows j] at hN
        by_cases hE : j = i
        · subst hE; simp only [↓reduceIte, ok.injEq] at hN; cases hN
        · rw [ite_eq_right hE] at hN; exact b.emptyRow j hj hN
      fifo := fun j sk hj hR => by
        rw [hwrit.rows j] at hR
        by_cases hE : j = i
        · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
          exact hRow'
        · rw [ite_eq_right hE] at hR; exact b.fifo j sk hj hR
      tailsReady := b.tailsReady,
      tagPresent := fun e he => by
        obtain ⟨hLt, sk, hR⟩ := b.tagPresent e he
        refine ⟨hLt, ?_⟩
        by_cases hE : e.1 = i
        · exact ⟨sock', by rw [hwrit.rows e.1, ite_eq_left hE]⟩
        · exact ⟨sk, by rw [hwrit.rows e.1, ite_eq_right hE]; exact hR⟩
      emptyReady := fun j sk hj hR h0 => by
        rw [hwrit.rows j] at hR
        by_cases hE : j = i
        · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
          rw [hW6]; exact b.emptyReady j sock hj hrow (by rw [← hTxLen]; exact h0)
        · rw [ite_eq_right hE] at hR; exact b.emptyReady j sk hj hR h0 }⟩

/-- `Udp.queue_failed_v6` always succeeds on a `RetainedUdpNormalBody` with
empty `send_error`. -/
theorem RetainedUdpNormalBody.queue_failed_v6_returns {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSel mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (hNoErr : s.send_error = none) :
    ∃ next, Udp.queue_failed_v6 mem s = ok next := by
  have loopRet : ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      ∃ out, Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6
        s.addresses s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key
        s.ephemeral_binds s.deferred_at s.bootstrap s.too_big s.config n at_ = ok out := by
    intro k
    induction k with
    | zero =>
      intro at_ hk hle
      have hge : ¬ at_ < n := by scalar_tac
      exact ⟨(s.rows, s.turn, s.chosen, s.source4, s.source6, s.addresses, s.size4_max,
        s.size6_max, s.send_error, s.send_error_at, s.ephemeral_key, s.ephemeral_binds,
        s.deferred_at, s.bootstrap, s.too_big, s.config), by rw [Udp.queue_failed_v6_loop]; simp [hge]⟩
    | succ k ih =>
      intro at_ hk hle
      have hlt : at_ < n := by scalar_tac
      have hltv : at_.val < n.val := by scalar_tac
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
      obtain ⟨o, back, acc⟩ := rows.law.agree s.rows at_
      cases o with
      | none =>
        obtain ⟨out, hout⟩ := ih at1 (by omega) (by omega)
        exact ⟨out, by rw [Udp.queue_failed_v6_loop]; simp only [hlt, ↓reduceIte, acc.row, bind_ok, hat1, hout]⟩
      | some sock =>
        cases hw : sock.wait_v6 with
        | None | Resolving _ =>
          obtain ⟨out, hout⟩ := ih at1 (by omega) (by omega)
          exact ⟨out, by rw [Udp.queue_failed_v6_loop]; simp only [hlt, ↓reduceIte, acc.row, hw, bind_ok,
            Bool.false_eq_true, ↓reduceIte, hat1, hout]⟩
        | Failed =>
          by_cases hne : (sock.tx.len != 0#usize) = true
          · have hne0 : sock.tx.len ≠ 0#usize := by simpa [bne_iff_ne] using hne
            obtain ⟨es, met, pay, hTx⟩ := (b.fifo at_ sock hltv acc.row).tx
            cases es with
            | nil => exact (hne0 (UScalar.eq_of_val_eq (by simpa using hTx.view.len))).elim
            | cons m rest =>
              obtain ⟨qPop, hPop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
                mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
              have href := refuse_spec mem s at_ sock back acc.row_mut qPop hPop
              rw [Udp.queue_failed_v6_loop]
              simp only [hlt, ↓reduceIte, acc.row, hw, bind_ok, hne, href]
              exact ⟨_, rfl⟩
          · obtain ⟨out, hout⟩ := ih at1 (by omega) (by omega)
            exact ⟨out, by rw [Udp.queue_failed_v6_loop]; simp only [hlt, ↓reduceIte, acc.row, hw, bind_ok,
              hne, Bool.false_eq_true, ↓reduceIte, hat1, hout]⟩
  obtain ⟨out, hout⟩ := loopRet n.val 0#usize (by simp) (by scalar_tac)
  rw [hNoErr] at hout
  unfold Udp.queue_failed_v6
  simp only [hNoErr, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    b.count, bind_ok, hout]
  rcases out with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨_, rfl⟩

end RetainedSelectAndPull

#print axioms ipv4SendsReady_of_retained_run
#print axioms RetainedSendOf.toSendOf_committed
#print axioms select_sender_retained
#print axioms RetainedUdpNormalBody.socket_check_source_row
#print axioms RetainedUdpNormalBody.queue_failed_v6_returns

end StackGlue.Poll
