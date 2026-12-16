import StackProofs.Top.Glue.PollUdpColdWildcardPop

/-! # Cold UDP wildcard `drop_unfit` and `queue_failed_v6` size-mode steps

Lifts `Udp.drop_unfit` (`drop_unfit_mode`) and `Udp.queue_failed_v6`
(`queue_failed_v6_step`) across `ColdWildcardBody`, classifying the three
distinct outcomes (`ColdWildcardSizeMode`: `.normal`, `.unfitOrdinary`,
`.unfitWildcard`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardSizeModeSec

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWcSM (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Size-staging mode during `set_sizes` / `drop_unfit` / `pull` starting from a
tracked cold wildcard occurrence:
- `.normal`: no `UNFIT` error staged; wildcard remains at `(occ.slot, pos)`.
- `.unfitOrdinary`: an ordinary entry was dropped by `drop_unfit` and staged at
  `UNFIT`; wildcard remains at `(occ.slot, pos)`.
- `.unfitWildcard`: the tracked cold wildcard ITSELF was popped at `(occ.slot, 0)`
  by `drop_unfit` and staged at `UNFIT` (`send_error = some (.TooLarge _)`),
  leaving an ordinary `RetainedUdpNormalBody` on `{ u with send_error := none }`! -/
inductive ColdWildcardSizeMode (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (u : UdpState) (q : Udp.Host.RunWithResolution) (ups : List Up')
    (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase) : Prop where
  | normal
      (notUnfit : u.send_error = none ∨ u.send_error_at ≠ UNFIT)
      (body : ColdWildcardBody mem c u q ups n tagged occ pos phase)
  | unfitOrdinary (st : StagedUnfit c q tagged)
      (err : u.send_error = some st.refusal)
      (atUnfit : u.send_error_at = UNFIT)
      (errsEmpty : q.udp.errors = [])
      (agrees : q.agrees)
      (queueMap : tagged.map Prod.snd = q.pending)
      (body : ColdWildcardBody mem c { u with send_error := none } st.poppedRun ups n
        (st.pre ++ st.post) occ pos phase)
  | unfitWildcard (lim : U32)
      (posZero : pos = 0)
      (err : u.send_error = some (.TooLarge lim))
      (atUnfit : u.send_error_at = UNFIT)
      (errsEmpty : q.udp.errors = [])
      (body : RetainedUdpNormalBody mem c { u with send_error := none } q ups n tagged)

/-- `Udp.drop_unfit` transitions `ColdWildcardBody` (in `.unchecked` or
`.syncedHeld`) into `ColdWildcardSizeMode`: either unchanged (`.normal`), an
ordinary head popped (`.unfitOrdinary`, shifting `pos` if ahead on `occ.slot`),
or the tracked wildcard itself popped at `(occ.slot, 0)` (`.unfitWildcard`). -/
theorem ColdWildcardBody.drop_unfit_mode {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (rows : RowsOk (uRowsWcSM mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (hNoErr : s.send_error = none)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (run : Udp.drop_unfit mem s = ok s') :
    ∃ pos', pos' ≤ pos ∧
      ColdWildcardSizeMode mem c s' q ups n tagged occ pos' phase ∧
      (s'.send_error = none → pos' = pos ∧ s' = s) := by
  have hErrsNil : q.udp.errors = [] := by
    have he := b.errs; rcases hPhase with rfl | rfl <;> (rw [hNoErr] at he; exact he)
  cases drop_unfit_exact mem b.count run with
  | none _ heq =>
    subst heq
    exact ⟨pos, le_rfl, .normal (Or.inl hNoErr) b, fun _ => ⟨rfl, rfl⟩⟩
  | dropped at_ sock m uRef lim lenLim within _ hunfit href _ _ hnextEq =>
    have hne : sock.tx.len ≠ 0#usize := by
      intro h0; have hf := hunfit.front; unfold Queue.front at hf
      simp only [h0, ↓reduceIte] at hf; cases Library.ok_inj hf
    by_cases hWcHead : at_ = occ.slot ∧ pos = 0
    · obtain ⟨rfl, rfl⟩ := hWcHead
      obtain ⟨_, _, _, _, bodyRet⟩ := b.pop_wildcard_at_head rows hPhase hNoErr hunfit.row href
      refine ⟨0, le_rfl, ?_, fun h0 => by rw [hnextEq] at h0; cases h0⟩
      rw [hnextEq]
      exact .unfitWildcard lenLim rfl rfl rfl hErrsNil
        { bodyRet with config := { bodyRet.config with send_error := Or.inl rfl } }
    · have hNotWc : at_ ≠ occ.slot ∨ 0 < pos := by
        by_cases hEq : at_ = occ.slot
        · right; by_contra hLe; exact hWcHead ⟨hEq, by omega⟩
        · exact Or.inl hEq
      obtain ⟨earlier, packet, later, m', pay, split, noEarlier, status, hfr', hSend, hbuf, body'⟩ :=
        b.pop_ordinary_at_row rows hPhase within hNotWc hunfit.row hne href none UNFIT
          q.udp.host.sent [] rfl (Nat.zero_le _) (Or.inl rfl)
      obtain rfl := Option.some.inj (Library.ok_inj (hfr'.symm.trans hunfit.front))
      have hnotFailed : packet.resolution.isFailed = false := by
        generalize hre : packet.resolution = r at status ⊢
        cases hw : sock.wait_v6 with
        | Failed => exact (hunfit.notFailed hw).elim
        | None | Resolving _ => rw [hw] at status; cases status; rfl
      have hUnfitRfc : ¬ Udp.Host.SendFits (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap packet.request) packet.request := by
        intro hFit
        have hTrue := (hSend.fits_family_iff hbuf).mpr hFit
        rw [← b.config.size4_max, ← b.config.size6_max] at hTrue
        rw [hunfit.unfit] at hTrue; cases Library.ok_inj hTrue
      let st : StagedUnfit c q tagged := ⟨at_, packet, earlier, later, split, noEarlier, hnotFailed, hUnfitRfc, .TooLarge lenLim⟩
      have hPopEq : st.poppedRun =
          { udp := { q.udp with
              host := { q.udp.host with sent := q.udp.host.sent }
              sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken
              errors := [] }
            pending := (earlier ++ later).map Prod.snd } := by
        rcases q with ⟨⟨⟨_, _, _, _⟩, _, errs, _⟩, _⟩; dsimp only at hErrsNil; subst hErrsNil; rfl
      refine ⟨if at_ = occ.slot then pos - 1 else pos, by split <;> omega, ?_,
        fun h0 => by rw [hnextEq] at h0; cases h0⟩
      rw [hnextEq]
      exact .unfitOrdinary st rfl rfl hErrsNil b.agrees b.queueMap (by rw [hPopEq]; exact body')

/-- `Udp.queue_failed_v6` on `ColdWildcardBody`: because a cold wildcard at
`(occ.slot, 0)` always has `wait_v6 = .None`, `queue_failed_v6` can only pop an
ordinary failed-IPv6 head (shifting `pos` if ahead on `occ.slot`). -/
theorem ColdWildcardBody.queue_failed_v6_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (rows : RowsOk (uRowsWcSM mem))
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (hRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (hKept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (hNoErr : s.send_error = none)
    (b : ColdWildcardBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged occ pos phase)
    (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ es q' tagged' pos',
      pos' ≤ pos ∧ q'.live = q.live ∧
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q' ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es) h ∧
      ColdWildcardSizeMode mem (cfgWithLive c₀ q'.live) s' q'.res (ups (projectUdpHistory h)) n tagged' occ pos' phase ∧
      (s'.send_error = none → q'.res.ReportSlotSound) := by
  have hrb := queue_failed_resolution_readback mem s s' n b.count run
  have hErrsNil : q.res.udp.errors = [] := by
    have he := b.errs; rcases hPhase with rfl | rfl <;> (rw [hNoErr] at he; exact he)
  have hNoDebt : (∀ i sock, i.val < n.val → (uRowsWcSM mem).row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) →
      q.res.ReportSlotSound := by
    intro hNoneFailed _ packet hMem
    have hMemT : ∃ e ∈ tagged, e.2 = packet := by
      rw [← b.queueMap] at hMem; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hMem; exact ⟨e, he, rfl⟩
    obtain ⟨⟨i, pk⟩, he, rfl⟩ := hMemT
    obtain ⟨hi, sock, hRow⟩ := b.tagPresent (i, pk) he
    have hInPend : pk ∈ pendingAtRow i tagged :=
      List.mem_filterMap.mpr ⟨(i, pk), he, by simp⟩
    have rowNonempty : sock.tx.len ≠ 0#usize := by
      by_cases atSlot : i = occ.slot
      · subst i
        have present := b.fifoAtSlot
        rcases hPhase with rfl | rfl
        · obtain ⟨row, native, queue⟩ := present
          have sameRow := Option.some.inj (Library.ok_inj (native.symm.trans hRow))
          subst row
          obtain ⟨before, entry, after, metas, bytes, tx⟩ := queue.tx
          intro empty
          have count := tx.view.len
          rw [empty] at count
          simp at count
        · obtain ⟨row, native, _, queue⟩ := present
          have sameRow := Option.some.inj (Library.ok_inj (native.symm.trans hRow))
          subst row
          obtain ⟨before, entry, after, metas, bytes, tx⟩ := queue.tx
          intro empty
          have count := tx.view.len
          rw [empty] at count
          simp at count
      · obtain ⟨es, _, _, tx⟩ := (b.fifoOther i sock hi atSlot hRow).tx
        have ready : 0 < es.length := by
          rw [List.Forall₂.length_eq tx.sends]
          exact List.length_pos_of_mem hInPend
        intro empty
        have count := tx.view.len
        rw [empty] at count
        exact (Nat.ne_of_gt ready) count.symm
    cases hPend : pendingAtRow i tagged with
    | nil => rw [hPend] at hInPend; cases hInPend
    | cons p0 tl =>
      rw [hPend, List.mem_cons] at hInPend
      rcases hInPend with rfl | hInTl
      · by_cases hC : i = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome
        · have ht := b.tailsReady i pk
          rw [ite_eq_left hC, List.drop_zero] at ht
          rw [ht (by rw [hPend]; simp)]; rfl
        · have hHeadI : ∃ p, (pendingAtRow i tagged).head? = some p ∧ HeadResolution sock.wait_v6 p.resolution := by
            by_cases hiS : i = occ.slot
            · subst hiS
              have hPosNz : pos ≠ 0 := fun hp0 => hC ⟨rfl, hp0, by rcases hPhase with rfl | rfl <;> rfl⟩
              have hh := b.headAtSlot sock hRow
              rcases hPhase with rfl | rfl <;> (rw [ite_eq_right hPosNz] at hh; exact hh)
            · exact b.headsOther i sock hi hiS hRow rowNonempty
          obtain ⟨p', hEq', hHR⟩ := hHeadI
          rw [hPend] at hEq'
          have sameHead := Option.some.inj hEq'
          subst p'
          generalize hh : pk.resolution = resolution at hHR ⊢
          cases hw : sock.wait_v6 with
          | Failed => exact (hNoneFailed i sock hi hRow rowNonempty hw).elim
          | None => rw [hw] at hHR; cases hHR; rfl
          | Resolving _ => rw [hw] at hHR; cases hHR; rfl
      · have hNotFailed : pk.resolution = .ready := by
          have ht := b.tailsReady i pk
          by_cases hC : i = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome
          · rw [ite_eq_left hC] at ht; exact ht (by rw [hPend]; simp [hInTl])
          · rw [ite_eq_right hC] at ht; exact ht (by rw [hPend]; exact hInTl)
        rw [hNotFailed]; rfl
  cases hrb.1 with
  | unchanged =>
    exact ⟨[], q, tagged, pos, le_rfl, rfl, by simpa using hRun, by simpa using hKept,
      .normal (Or.inl hNoErr) b,
      fun h0 => hNoDebt (fun i sock hi hR hne => hrb.2 h0 i sock hi hR hne)⟩
  | @queued i sock popped inside hrow hfail hne href =>
    have hNotWc : i ≠ occ.slot ∨ 0 < pos := by
      by_cases hEq : i = occ.slot
      · subst hEq; right
        by_contra hLe
        have hp0 : pos = 0 := by omega
        have hh := b.headAtSlot sock hrow
        rcases hPhase with rfl | rfl <;> (rw [ite_eq_left hp0] at hh; rw [hfail] at hh; cases hh)
      · exact Or.inl hEq
    obtain ⟨earlier, packet, later, _, _, split, noEarlier, status, _, _, _, body'⟩ :=
      b.pop_ordinary_at_row rows hPhase inside hNotWc hrow hne href (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (Or.inr (ne_unfit inside))
    rw [hfail] at status; obtain ⟨token, hdebt⟩ := status.failed_token
    let tagged' := earlier ++ later
    let qRes' : Udp.Host.RunWithResolution :=
      { udp := { q.res.udp with
          host := { q.res.udp.host with sent := q.res.udp.host.sent + 1 }
          sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
          errors := [.addressUnreachable6] }
        pending := tagged'.map Prod.snd }
    let q' : RunWithConfig := { res := qRes', live := q.live }
    have hpend : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have hstep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res .refill qRes' := by
      refine ⟨b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending qRes'.udp qRes'.pending; rw [hpend]
      have hsends : q.res.udp.sending = (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, hpend]
      simpa only [qRes', tagged', List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd)
          (later.map Prod.snd) token hdebt hErrsNil hsends
    let ev : RetainedUdpEvent := .configured (.pull (.base .refill))
    have hRun' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ [ev]) q' :=
      Rfc.Runs.snoc hRun ⟨rfl, hstep⟩
    have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [ev]) h := by
      simpa only [List.append_nil] using
        kept_append_retained_events (step := []) hKept ⟨_, hRun'⟩ rfl rfl .nil .nil
    exact ⟨[ev], q', tagged', if i = occ.slot then pos - 1 else pos, by split <;> omega, rfl,
      hRun', hKept', .normal (Or.inr (ne_unfit inside)) body', fun h0 => by cases h0⟩

end ColdWildcardSizeModeSec

#print axioms ColdWildcardBody.with_ups
#print axioms ColdWildcardBody.with_sizes
#print axioms ColdWildcardBody.with_sources
#print axioms ColdWildcardBody.pop_wildcard_at_head
#print axioms ColdWildcardBody.pop_ordinary_at_row
#print axioms ColdWildcardBody.drop_unfit_mode
#print axioms ColdWildcardBody.queue_failed_v6_step

end StackGlue.Poll
