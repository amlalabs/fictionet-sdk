import TcpLayerTopCloseArrivePeerFinInOrder
import TcpLayerTopCloseArrivePeerFinResidualTimers
import TcpLayerTopCloseArrivePeerFinResidualBareFields

/-! # Timers and row facts of a peer FIN taken in order (`TcpLayerTopCloseArrivePeerFinInOrderTimers`)

The case (A) versions (FIN taken in order, with or without text) of the bare-FIN stage lemmas
`peerFin_bare_in_order_timers`, `peerFin_bare_ts_and_probes` and
`peerFin_bare_early_and_outstanding`, from `peerFin_in_order_step`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest go_slice_trace_open_compatible)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs open_data_state_ne open_data_state6 open_data_has_four_tuple
   open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   finWait1_fin_closing finWait1_fin_timeWait activeClose_of_closeRequested)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
open TcpLayerTopCloseArrivePeerFinResidual
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinInOrder

section InOrderTimers
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Timer, clock, `ColdMaskSound` and `from_tw_clear` bundle for a peer FIN taken in order**
(other_fin case (A), `TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step`), with or
without text, on ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2: as
`TcpLayerTopCloseArrivePeerFinResidual.peerFin_bare_in_order_timers`, except that text may arm
the delayed-ACK timer and raise the unacknowledged count by one (RFC 9293 section 3.10.7.4,
seventh check; RFC 1122 4.2.3.2): outside TIME-WAIT the timer is the old one or the count is
positive, the count grows by at most one, and an armed timer has a positive count. -/
theorem peerFin_in_order_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true)
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧
    (c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    (c'.state = .TimeWait → TwEntered c c') ∧
    (c'.state ≠ .TimeWait →
      c'.timers.retransmit = c2.timers.retransmit ∧
      (c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val) ∧
      c'.timers.persist = c2.timers.persist ∧
      c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c') ∧
      KaOwedDue c') ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.recv.irs = c.recv.irs ∧ c'.recv.edge = c.recv.edge ∧
    c'.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 ∧
    (c'.state ≠ .TimeWait → c'.timers.ack ≠ seq.FAR → 0 < c'.recv.unacknowledged.val) ∧
    (c'.state = .TimeWait → c'.keep_alive_owed = .No) ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.probe_answered = c2.probe_answered := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o_kam, o_utm, o_iff, -, -, w_four⟩ := hwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge_lim, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := w_four hft
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · rw [h0] at hst2; exact Or.inl hst2
    · cases hsf : c.send.fin with
      | Sent at' =>
        simp only [h0, hsf] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inr (Or.inl hst2)
      | None | Queued => simp only [h0, hsf] at hst2; exact Or.inr (Or.inl hst2)
    · rw [h0] at hst2; exact Or.inr (Or.inr hst2)
  obtain ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, htw2, htwf2, hack2, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo hfw2_um
      (fun h => by rcases hst with h0 | h0 | h0 <;> rw [h0] at h <;> cases h) hclk
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  obtain ⟨c3, c4, c5, c0, y, c6, hc3, a2, a3, a4, a5, -, -, -, -, h5fin, -, -, -, -, -,
    hrun0, hpost0, -, hylt, -, hyfresh, -, hyT, hyK, -, hyU, hyfin, -, -, -, -, -, hc'eq, -⟩ :=
    TcpLayerTopCloseArrivePeerFinInOrder.peerFin_in_order_step hRows hslot hmatch0 env hst hfresh
      hnoKept hseg hrst hsyn hack hfin hverd hbytes hm hpass hgo hrun htaken
  obtain ⟨hc5shape, _, _, h5rt, h5ack, h5tw, h5pers, h5wake, _, _, h5off, h5on, -⟩ :=
    pre_text_shape_any (isAcc := true) (by rw [hrecv2]; exact env.next_lim) hc3 (fun _ => a2)
      (fun h => a3 (h rfl)) (fun _ => a4) (fun h => a5 (fun hc => h rfl hc))
  have hst5 : c5.state = c2.state := by rw [hc5shape]
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [hst5]; exact hst2_open
  -- `y`, the row the text stage leaves, is `c5` outside the receive side, its timers and reports.
  have hyst : y.state = c5.state := (TcpLayerTopCloseArriveFinTake.textFrame_state hyT).1
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst]; exact hst5_open
  have hy5 : y.now = c5.now ∧ y.idle = c5.idle ∧
      y.keep_alive_ms = c5.keep_alive_ms ∧ y.user_timeout_ms = c5.user_timeout_ms ∧
      y.keep_alive_owed = c5.keep_alive_owed ∧ y.keep_alive_from = c5.keep_alive_from ∧
      y.last_heard = c5.last_heard ∧ y.probes_unanswered = c5.probes_unanswered ∧
      y.rtt = c5.rtt ∧ y.retrans = c5.retrans ∧ y.outstanding_since = c5.outstanding_since ∧
      y.reopen = c5.reopen ∧ y.send = c5.send ∧ y.agreed = c5.agreed ∧
      y.ack_delay_ms = c5.ack_delay_ms ∧ y.challenge = c5.challenge ∧
      y.tx_base_sum = c5.tx_base_sum ∧ y.tx_max_len = c5.tx_max_len ∧
      y.nagle = c5.nagle ∧ y.opened = c5.opened ∧ y.tos = c5.tos ∧ y.hop_limit = c5.hop_limit ∧
      y.recv.irs = c5.recv.irs ∧ y.recv.edge = c5.recv.edge := by
    rw [hyT]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hytwf : y.incarnation.tw_at_far = c5.incarnation.tw_at_far := by rw [hyT]
  have hypa : y.probe_answered = c5.probe_answered := by rw [hyT]
  -- The delayed-ACK timer and the unacknowledged count after the text (`fin_tail_ack`'s way):
  -- the FIN-free run's (`arrive_text_unack_open`, `arrive_text_arm_open`), or the text taken whole.
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [h5ack, hack2, hrecv5]; exact hmatch0.ack_timer_unacked hft hnss
  have hyD : (y.timers.ack = c.timers.ack ∨ 0 < y.recv.unacknowledged.val) ∧
      (y.timers.ack ≠ seq.FAR → 0 < y.recv.unacknowledged.val) ∧
      y.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1 := by
    rcases hyU with ⟨hnk, er, et⟩ | ⟨eu, et⟩ | ⟨p0, p1⟩
    · have hnk5 : ¬ TcpLayerArrive.KeptFin c5 := by
        change ¬ (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
          c5.recv_cold.early_fin.val < c5.recv.edge.val)
        rw [hrecv5, h5fin]; exact hnk
      have hs0 : c0.state = c5.state := by
        have hp := hpost0 hnk
        dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hp
        rw [hp.1]
      have h0open : c0.state ≠ .Closed := by
        rw [hs0]; rcases hst5_open with h | h | h <;> rw [h] <;> intro h' <;> cases h'
      have hfF := TcpLayerTopCloseArriveFinTake.finFree_fin sg
      have u0 := TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        hst5_open hnk5 hfF (hrun0 hnk) h0open
      obtain ⟨-, -, -, t4, t5, -⟩ := TcpLayerTopDataGeneralGo.arrive_text_arm_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        hst5_open (Or.inl hnk5) hfF hU5 (hrun0 hnk) h0open
      rw [er, et]
      refine ⟨?_, t5, by rw [← hrecv5]; exact u0⟩
      rcases t4 with e | ⟨-, hne, -⟩
      · left; rw [e, h5ack, hack2]
      · right; exact t5 hne
    · -- a bare FIN or old text: the count and timers of `c5`
      rw [eu, et]
      refine ⟨Or.inl (by rw [h5ack, hack2]), fun h => ?_, Nat.le_succ_of_le (Nat.le_refl _)⟩
      have := hU5 h
      rwa [hrecv5] at this
    · exact ⟨Or.inr p0, fun _ => p0, p1⟩
  have hylim : y.recv.next.val < seq.LIMIT.val := by
    have := hedge_lim; omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨next1, _, cm, _, hcms1, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  let c1 : conn.Conn Bf Rn :=
    { y with
      incarnation.cold_mask := cm,
      incarnation.recv := { y.incarnation.recv with next := next1, fin := true },
      early := { y.early with len := 0#usize, dropped := 0#u64 } }
  -- Classify `c6` into two cases: (A) stays non-TW (`CloseWait` or `Closing`), or (B) enters `TimeWait`.
  have h6case :
      ((c6.state = .CloseWait ∨ c6.state = .Closing) ∧
        ((y.idle = .Off ∧ c6 = { c1 with incarnation.state := c6.state, incarnation.ack_owed := true, changed := true }) ∨
         (y.idle = .On ∧ ∃ idl w : U64,
           let c2f := { c1 with incarnation.state := c6.state, incarnation.ack_owed := true, changed := true }
           c6 = { c2f with
             incarnation.timers := { c1.incarnation.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal c2f,
             incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal c2f } ∧
           idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal c2f).val
             (TcpLayerTopCloseArriveSpec.userTimeoutVal c2f).val ∧
           w.val = min c1.incarnation.timers.retransmit.val
             (min c1.incarnation.timers.ack.val (min c1.incarnation.timers.time_wait.val
               (min c1.incarnation.timers.persist.val idl.val)))))) ∨
      (∃ tm : conn.Timers,
        c6 = { c1 with
          incarnation.state := .TimeWait, incarnation.ack_owed := true, changed := true,
          incarnation.timers := tm,
          incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
          incarnation.tw_at_far := decide (y.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (y.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      left; cases hid : y.idle with
      | Off => have e := hoff hid; exact ⟨Or.inl (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
      | On =>
        obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
        exact ⟨Or.inl (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
        left; cases hid : y.idle with
        | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
        | On =>
          obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
          exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
        left; cases hid : y.idle with
        | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
        | On =>
          obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
          exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : y.send.una.val > at0.val
        · exact Or.inr (hacked hgt)
        · obtain ⟨hoff, hon⟩ := hpend hgt
          left; cases hid : y.idle with
          | Off => have e := hoff hid; exact ⟨Or.inr (by rw [e]), Or.inl ⟨rfl, by rw [e]⟩⟩
          | On =>
            obtain ⟨idl, w, e, hidl, hw⟩ := hon hid
            exact ⟨Or.inr (by rw [e]), Or.inr ⟨rfl, idl, w, by rw [e], by rw [e]; exact hidl, hw⟩⟩
    · exact Or.inr (hfw2F h5)
  have hncl6 : c6.state ≠ .Closed := by
    rcases h6case with ⟨h0 | h0, _⟩ | ⟨_, e, _⟩
    · rw [h0]; intro h; cases h
    · rw [h0]; intro h; cases h
    · rw [e]; intro h; cases h
  -- Common fields kept from `c5` to `c6` and `c'`.
  have hkeep56 :
      ColdMaskSound c6 ∧ c6.now = c5.now ∧ c6.idle = c5.idle ∧
      c6.keep_alive_ms = c5.keep_alive_ms ∧ c6.user_timeout_ms = c5.user_timeout_ms ∧
      c6.keep_alive_owed = c5.keep_alive_owed ∧ c6.keep_alive_from = c5.keep_alive_from ∧
      c6.last_heard = c5.last_heard ∧ c6.probes_unanswered = c5.probes_unanswered ∧
      c6.rtt = c5.rtt ∧ c6.retrans = c5.retrans ∧ c6.outstanding_since = c5.outstanding_since ∧
      c6.reopen = c5.reopen ∧ c6.send = c5.send ∧ c6.agreed = c5.agreed ∧
      c6.ack_delay_ms = c5.ack_delay_ms ∧ c6.challenge = c5.challenge ∧
      c6.tx_base_sum = c5.tx_base_sum ∧ c6.tx_max_len = c5.tx_max_len ∧
      c6.nagle = c5.nagle ∧ c6.opened = c5.opened ∧ c6.tos = c5.tos ∧ c6.hop_limit = c5.hop_limit ∧
      c6.recv.irs = c5.recv.irs ∧ c6.recv.edge = c5.recv.edge := by
    have hcms6 : ColdMaskSound c6 := by
      rcases h6case with ⟨hst6, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hyopen with h5 | h5 | h5 <;> rcases hst6 with h6 | h6 <;>
            (simp only [h5, h6] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hyopen with h5 | h5 | h5 <;> rcases hst6 with h6 | h6 <;>
            (simp only [h5, h6] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [e] at h ⊢; apply hcms1.1
          unfold coldTx at h ⊢; simp only [c1] at h ⊢
          rcases hyopen with h5 | h5 | h5 <;> (simp only [h5] at h ⊢; exact h)
        · rw [e] at h ⊢; exact hcms1.2 h
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
    · refine ⟨hcms6, ?_⟩; rw [e]; exact hy5
    · refine ⟨hcms6, ?_⟩; rw [e]; exact hy5
    · refine ⟨hcms6, ?_⟩; rw [e]; exact hy5
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [a3 hs]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [a2 hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [a4 hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [a5 hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  have hcfg_keep : c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn2, -, -, -, -, -, hop2, -,
      -, -, -, -, -, -, -, -, -, htos2, hhop2, -⟩ := hin2' hr
    rw [hc'eq]
    exact ⟨by change c6.nagle = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hn2,
      by change c6.opened = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hop2,
      by change c6.tos = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact htos2,
      by change c6.hop_limit = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]; exact hhop2⟩
  have hnow' : c'.now = c.now := by
    rw [hc'eq]; change c6.now = _; rw [hkeep56.2.1, hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by
    rw [hc'eq]; change c6.idle = _; rw [hkeep56.2.2.1, hc5shape]; exact hidle2
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by
    rw [hc'eq]; change c6.keep_alive_ms = _; rw [hkeep56.2.2.2.1, hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by
    rw [hc'eq]; change c6.user_timeout_ms = _; rw [hkeep56.2.2.2.2.1, hc5shape]; exact hutm2
  have hrtt' : c'.rtt = c2.rtt := by
    rw [hc'eq]; change c6.rtt = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by
    rw [hc'eq]; change c6.retrans = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by
    rw [hc'eq]; change c6.outstanding_since = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by
    rw [hc'eq]; change c6.reopen = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hsend' : c'.send = c2.send := by
    rw [hc'eq]; change c6.send = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hagr' : c'.agreed = c2.agreed := by
    rw [hc'eq]; change c6.agreed = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape]
  have hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait := by
    rw [hc'eq]
    rcases h6case with ⟨h0 | h0, _⟩ | ⟨_, e, _⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (by rw [e]))
  have hft' : HasFourTuple c'.state := by
    rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hkao_no_all : c.idle = .Off → c'.keep_alive_owed = .No := by
    intro hoff0
    obtain ⟨-, -, -, e_kao, -, -, -⟩ := h5off (hidle2.trans hoff0)
    obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    rw [hc'eq]; change c6.keep_alive_owed = _
    rw [hkeep56.2.2.2.2.2.1, e_kao, hkao2]; exact (d_off hoff0).2.2
  have hkao_on_all : c.idle = .On →
      c'.keep_alive_owed = .No ∧ c'.keep_alive_from = c.now ∧ c'.last_heard = c.now ∧
      c'.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨e_kao, e_kaf, e_lh, _⟩ := h5on (hidle2.trans hon0)
      (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
      (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hon0; cases hon0)
      hisu2 (by rw [hnow2]; exact hos2)
    rw [hc'eq]
    exact ⟨by change c6.keep_alive_owed = _; rw [hkeep56.2.2.2.2.2.1]; exact e_kao,
      by change c6.keep_alive_from = _; rw [hkeep56.2.2.2.2.2.2.1, e_kaf]; exact hnow2,
      by change c6.last_heard = _; rw [hkeep56.2.2.2.2.2.2.2.1, e_lh]; exact hnow2,
      by change c6.probes_unanswered = _; rw [hkeep56.2.2.2.2.2.2.2.2.1]; exact hpr5_on hon0⟩
  have hkao_tw : c'.keep_alive_owed = .No := by
    cases hid0 : c.idle with
    | Off => exact hkao_no_all hid0
    | On => exact (hkao_on_all hid0).1
  have hkaf_le' : c'.keep_alive_from.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, e_kaf, -, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', hc'eq]; change c6.keep_alive_from.val ≤ _
      rw [hkeep56.2.2.2.2.2.2.1, e_kaf, hkaf2]; exact o_kaf
    | On => rw [(hkao_on_all hid0).2.1, hnow']
  have hlh_le' : c'.last_heard.val ≤ c'.now.val := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨-, -, -, -, -, e_lh, -⟩ := h5off (hidle2.trans hid0)
      rw [hnow', hc'eq]; change c6.last_heard.val ≤ _
      rw [hkeep56.2.2.2.2.2.2.2.1, e_lh, hlh2]; exact o_lh
    | On => rw [(hkao_on_all hid0).2.2.1, hnow']
  -- Now finish all timer / idle clauses by splitting on `h6case`.
  have h6u : c'.recv.unacknowledged = y.recv.unacknowledged := by
    rw [hc'eq]
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩ <;> rw [e]
  have h6ackY : c'.state ≠ .TimeWait → c'.timers.ack = y.timers.ack := by
    intro hn
    rw [hc'eq] at hn ⊢
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩
    · rw [e]
    · rw [e]
    · rw [e] at hn; exact absurd rfl hn
  have htimers :
      (c'.state = .TimeWait → TwEntered c c') ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧
        (c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val) ∧
        c'.timers.persist = c2.timers.persist ∧
        c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false) ∧
      (c'.timers.retransmit ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧
          min (t_arm + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val) ∧
      (c'.timers.persist ≠ seq.FAR →
        ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
      PersistWake s'.clock c' ∧
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c')) ∧
      c'.timers.wake.val = min c'.timers.retransmit.val
        (min c'.timers.ack.val (min c'.timers.time_wait.val
          (min c'.timers.persist.val c'.timers.idle.val))) := by
    rcases h6case with ⟨hst6, h6off | h6on⟩ | ⟨tm, h6tw, htm_rt, htm_ack, htm_p, htm_i, htm_tw, htm_wk⟩
    · obtain ⟨h5off_id, h6eq⟩ := h6off
      have h5id : c5.idle = c2.idle := by rw [hc5shape]
      have hoff0 : c.idle = .Off := by rw [← hidle2, ← h5id, ← hy5.2.1]; exact h5off_id
      obtain ⟨e_tm, e_ka, e_ut, -, -, -, -⟩ := h5off (hidle2.trans hoff0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hoff0
      have hntw' : c'.state ≠ .TimeWait := by
        rw [hc'eq]; rcases hst6 with h0 | h0 <;> (rw [h0]; intro h; cases h)
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq, h6eq]; exact hyK.retransmit.trans h5rt
      have hack' : c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val := by
        rw [h6ackY hntw', h6u]; exact hyD.1
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq, h6eq]; exact hyK.persist.trans h5pers
      have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq, h6eq]; exact hyK.time_wait.trans (h5tw.trans htw2)
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, h6eq]; change y.incarnation.tw_at_far = _; rw [hytwf, hc5shape]; exact htwf2
      have ka' : c'.keep_alive_at = seq.FAR := by
        rw [hc'eq, h6eq]; change y.keep_alive_at = _
        rw [show y.keep_alive_at = c5.keep_alive_at by rw [hyT]]; exact e_ka.trans w2
      have ut' : c'.user_timeout_at = seq.FAR := by
        rw [hc'eq, h6eq]; change y.user_timeout_at = _
        rw [show y.user_timeout_at = c5.user_timeout_at by rw [hyT]]; exact e_ut.trans w3
      have idl' : c'.timers.idle = seq.FAR := by rw [hc'eq, h6eq]; change y.timers.idle = _; rw [hyK.idle, e_tm]; exact w1
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [hc'eq, h6eq]
        change y.timers.wake.val = min y.timers.retransmit.val
          (min y.timers.ack.val (min y.timers.time_wait.val (min y.timers.persist.val y.timers.idle.val)))
        rcases hyK.wake with hw0 | hw0
        · exact hw0
        rw [hw0]
        rcases h5wake with hw | hw
        · exact hw
        · rw [hw]
          rcases hwake2 with hw2 | hw2
          · exact hw2
          · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot
      refine ⟨fun h => absurd h hntw', fun _ => ⟨hrt', hack', hpers', htw', htwf'⟩,
        by rw [hrt', hnow', hrtt']; exact hrto2,
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        fun h => absurd ut' h, fun h => absurd idl' h,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => hkao_tw,
          fun _ => ⟨ka', ut', hkao_tw⟩, fun hon => by rw [hidle', hoff0] at hon; cases hon⟩,
        hwake'⟩
    · obtain ⟨h5on_id, idl, w, h6eq, hidlv, hwv⟩ := h6on
      have h5id : c5.idle = c2.idle := by rw [hc5shape]
      have hon0 : c.idle = .On := by rw [← hidle2, ← h5id, ← hy5.2.1]; exact h5on_id
      have hntw' : c'.state ≠ .TimeWait := by
        rw [hc'eq]; rcases hst6 with h0 | h0 <;> (rw [h0]; intro h; cases h)
      have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq, h6eq]; exact hyK.retransmit.trans h5rt
      have hack' : c'.timers.ack = c.timers.ack ∨ 0 < c'.recv.unacknowledged.val := by
        rw [h6ackY hntw', h6u]; exact hyD.1
      have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq, h6eq]; exact hyK.persist.trans h5pers
      have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq, h6eq]; exact hyK.time_wait.trans (h5tw.trans htw2)
      have htwf' : c'.incarnation.tw_at_far = false := by
        rw [hc'eq, h6eq]; change y.incarnation.tw_at_far = _; rw [hytwf, hc5shape]; exact htwf2
      have hka_eq' : c'.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c' := by
        rw [hc'eq, h6eq]; rfl
      have hut_eq' : c'.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c' := by
        rw [hc'eq, h6eq]; rfl
      have hidl_eq' : c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val := by
        rw [hc'eq, h6eq]; exact hidlv
      obtain ⟨e_kao, e_kaf, _, e_pr0⟩ := hkao_on_all hon0
      have hcl' := idleClauses_of_rearm c' (hidle'.trans hon0) hft'
        (by rw [hkam']; exact o_kam) (by rw [hutm']; exact o_utm)
        e_kao e_pr0 (e_kaf.trans hnow'.symm) (by rw [hos', hnow']; exact hos2)
        (by rw [hsend']; exact hisu2) hka_eq' hut_eq' hidl_eq'
      refine ⟨fun h => absurd h hntw', fun _ => ⟨hrt', hack', hpers', htw', htwf'⟩,
        by rw [hrt', hnow', hrtt']; exact hrto2,
        by rw [hpers', hnow']; exact hpersF2,
        by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
        hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, fun _ => e_kao,
          (fun hoff => by rw [hidle', hon0] at hoff; cases hoff),
          fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩⟩,
        by rw [hc'eq, h6eq]; exact hwv⟩
    · have hst_tw : c'.state = .TimeWait := by rw [hc'eq, h6tw]
      have h5now : y.now = c.now := by rw [hy5.1, hc5shape]; exact hnow2
      have htw_ent : TwEntered c c' := by
        rw [hc'eq, h6tw]
        exact ⟨rfl, htm_rt, htm_ack, htm_p, htm_i, by rw [htm_tw, h5now], htm_wk, rfl, rfl,
          by rw [h5now]⟩
      have hle_far : tm.time_wait.val ≤ seq.FAR.val := by rw [htm_tw]; exact Nat.min_le_right _ _
      have hwake' : c'.timers.wake.val = min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val
            (min c'.timers.persist.val c'.timers.idle.val))) := by
        rw [hc'eq, h6tw]
        change tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))
        rw [htm_wk, htm_rt, htm_ack, htm_p, htm_i]
        simp only [Nat.min_self, Nat.min_eq_left hle_far, Nat.min_eq_right hle_far]
      refine ⟨fun _ => htw_ent, fun h => absurd hst_tw h,
        fun h => absurd htw_ent.retransmit h, fun h => absurd htw_ent.persist h,
        fun h => absurd htw_ent.persist h, fun h => absurd htw_ent.user_timeout h,
        fun h => absurd htw_ent.idle h,
        ⟨by rw [htw_ent.idle, htw_ent.keep_alive, htw_ent.user_timeout, Nat.min_self],
          fun _ => hkao_tw, fun _ => ⟨htw_ent.keep_alive, htw_ent.user_timeout, hkao_tw⟩,
          fun _ => ⟨by rw [htw_ent.keep_alive]; simp [keepAliveDeadline, hst_tw],
            by rw [htw_ent.user_timeout]; simp [userTimeoutDeadline, hst_tw]⟩⟩,
        hwake'⟩
  -- the receive tail keeps the ACK stage's probe answer
  have h6pa : c6.probe_answered = c5.probe_answered := by
    rcases h6case with ⟨_, ⟨_, e⟩ | ⟨_, _, _, e, _, _⟩⟩ | ⟨_, e, _⟩ <;> (rw [e]; exact hypa)
  have hpa' : c'.probe_answered = c2.probe_answered := by
    rw [hc'eq]; change c6.probe_answered = _; rw [h6pa, hc5shape]
  refine ⟨by rw [hc'eq]; exact hkeep56.1, hst'3, htimers.1, htimers.2.1, htimers.2.2.1,
    htimers.2.2.2.1, htimers.2.2.2.2.1, htimers.2.2.2.2.2.1, htimers.2.2.2.2.2.2.1,
    ⟨htimers.2.2.2.2.2.2.2.1.1, htimers.2.2.2.2.2.2.2.1.2.1, htimers.2.2.2.2.2.2.2.1.2.2.1,
      htimers.2.2.2.2.2.2.2.1.2.2.2, KaOwedDue.of_no hkao_tw⟩, htimers.2.2.2.2.2.2.2.2,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hkaf_le', by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hlh_le',
    by rw [hretrans', hnow']; exact hps2,
    hidle',
    by rw [hc'eq]; change c6.ack_delay_ms = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.challenge = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.tx_base_sum = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    by rw [hc'eq]; change c6.tx_max_len = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc5shape],
    hcfg_keep.1, hcfg_keep.2.1, hcfg_keep.2.2.1, hcfg_keep.2.2.2,
    hkam', hutm',
    by rw [hc'eq]; change c6.recv.irs = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hrecv5],
    by rw [hc'eq]; change c6.recv.edge = _; rw [hkeep56.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hrecv5],
    by rw [h6u]; exact hyD.2.2,
    fun hntw hne => by rw [h6u]; rw [h6ackY hntw] at hne; exact hyD.2.1 hne,
    fun _ => hkao_tw,
    fun hon => by
      have hon0 : c.idle = .On := by rw [← hidle']; exact hon
      obtain ⟨_, hkaf, hlh, hpr0⟩ := hkao_on_all hon0
      exact ⟨hpr0, hlh, hkaf⟩, hpa'⟩


/-- **What a peer FIN taken in order keeps of the held runs' table and the outstanding mark**
(case (A) of `peerFin_bare_early_and_outstanding`): the run table's capacity
(`arrive_text_open_total_frame_spec`; the text may rewrite the runs, the FIN step empties them,
`early.len = 0`) and the ACK check's outstanding mark. The bare lemma's `c'.early.rows =
c.early.rows` is not claimed: text joining held runs rewrites the table. -/
theorem peerFin_in_order_early_and_outstanding {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true) :
    ((runsLaw laws).view c'.early.rows).length = ((runsLaw laws).view c.early.rows).length ∧
      c'.outstanding_since = c2.outstanding_since := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  obtain ⟨c3, c4, c5, c0, y, c6, hc3, a2, a3, a4, a5, -, -, -, -, h5fin, -, -, -, -, -,
    -, -, -, hylt, -, hyfresh, hyst2, hyT, -, -, -, hyfin, -, -, -, -, -, hc'eq, -⟩ :=
    peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
      hverd hbytes hm hpass hgo hrun htaken
  obtain ⟨hc5shape, -⟩ :=
    pre_text_shape_any (isAcc := true) (by rw [hrecv2]; exact env.next_lim) hc3 (fun _ => a2)
      (fun h => a3 (h rfl)) (fun _ => a4) (fun h => a5 (fun hc => h rfl hc))
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst2]
    obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
      TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hylim : y.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  have h6os : c6.outstanding_since = y.outstanding_since := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : y.idle with
      | Off => rw [hoff hid]
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Sent a0 =>
        obtain ⟨hacked, hpend⟩ := hsent a0 hsf
        by_cases hgt : y.send.una.val > a0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : y.idle with
          | Off => rw [hoff hid]
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]
  refine ⟨?_, ?_⟩
  · -- The run table's capacity, over the whole receive tail (`open_tail_shape_fin`).
    have hwf := hRows.slot_wf at_ c hslot
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
      -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
    have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
    obtain ⟨hcms2, h2recv, -, -, -, -, -, -, h2st⟩ :=
      TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
    have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
      rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
      · rw [e]; exact hst
      · exact Or.inr (Or.inr e)
      · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
    have hne0 : TcpLayerArrive.KeptFin c → ¬ c.early.len = 0#usize := by
      intro hk h0
      obtain ⟨r, hr, -⟩ := hmatch0.kept_fin_backed hft (by
        unfold keptPeerFin
        rw [ite_eq_left ⟨hfresh, hk.1, hk.2⟩]
        rfl)
      rw [h0, TcpLayerTopDataRunsMem.boardOf_zero] at hr
      cases hr
    obtain ⟨-, d3, d4, d5, d0, d6, dx, -, -, -, -, -, h5st, h5recv, h5buf, h5early, h5fin', hcms5,
      hrun6, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hkrows, hfinal⟩ :=
      TcpLayerTopCloseArriveFinTakeKept.open_tail_shape_fin_taken (bufLaw laws) (runsLaw laws)
        env.next_lo env.next_lim env.wnd_le hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg
        hrst hsyn hack hfin (Or.inl hverd) hfresh hnoKept hne0 hbytes hgo hrun h2st' h2recv hcms2
        htaken
    have hin : rxInWin c arv.segment = true := rxInWin_of_accept hverd
    have hc'6 : c'.early = d6.early := by
      rcases hfinal with ⟨-, u, -, h⟩ | ⟨h, -⟩
      · rw [h]
      · rw [hin] at h; cases h
    by_cases hk : TcpLayerArrive.KeptFin c
    · rw [hc'6, hkrows hk, h5early]
    · have hnk5 : ¬ TcpLayerArrive.KeptFin d5 := by
        change ¬ (d5.recv.next.val ≤ d5.recv_cold.early_fin.val ∧
          d5.recv_cold.early_fin.val < d5.recv.edge.val)
        rw [h5recv, h5fin']; exact hk
      have hlim_eq : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
        apply Nat.pow_le_pow_right (by decide)
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have hskip : ∀ pos : U64, seq.lift_seq d5.recv.next sg.seq = ok pos →
          d5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
        intro pos hpos
        have hnext_lt : d5.recv.next.val < 2 ^ 62 := by
          rw [h5recv]; have := env.next_lim; omega
        obtain ⟨pos', hpos', hposv⟩ :=
          TcpLayerAcceptable.ok_of_spec (TcpLayerAcceptable.lift_seq_spec d5.recv.next sg.seq hnext_lt)
        rw [hpos] at hpos'; obtain rfl := TcpLayerArrive.ok_inj hpos'
        have : d5.recv.next.val ≤ pos.val + 2147483648 := by
          rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
        omega
      obtain ⟨final, hrunF, -, -, -, -, -, hearlyLen, -⟩ :=
        TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_frame_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          (bufLaw laws) (runsLaw laws) d5 sg bytes (by rw [h5st]; exact h2st')
          (by rw [h5recv]; exact hfresh) hcms5 (by rw [h5buf]; exact hwf.1)
          (by rw [h5early, h5recv, h5buf]; exact hwf.2.2.2.2.2.2.2.1) (by rw [h5recv]; exact hle)
          (by rw [h5recv]; exact env.next_lim) (by rw [h5recv]; exact hedge') hbytes hskip hnk5
          (Nat.lt_of_le_of_lt hseg.text_le (by decide))
      rw [hrun6] at hrunF
      obtain rfl := TcpLayerArrive.ok_inj hrunF
      rw [hc'6, hearlyLen, h5early]
  · have h1 : c'.outstanding_since = c6.outstanding_since := by rw [hc'eq]
    have hy : y.outstanding_since = c5.outstanding_since := by rw [hyT]
    have h2 : c5.outstanding_since = c2.outstanding_since := by rw [hc5shape]
    rw [h1, h6os, hy, h2]

#print axioms peerFin_in_order_early_and_outstanding

/-- **`ts_sync` and the probe count after a peer FIN taken in order** (case (A) of
`peerFin_bare_ts_and_probes`): the probe count of an idle-off row is the old row's (the text
stage and `arrive_fin` keep it, `alive_heard_probes_unanswered`); `ts_sync` through
`peerFin_ts_sync`, the text stage keeping the Timestamps receive state
(`arrive_text_ts_at_synced`: from a synchronized row `reset` never restores a TIME-WAIT row), in
all four moves. -/
theorem peerFin_in_order_ts_and_probes {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : TcpLayerTopCloseArriveFinTakeKept.KeptDirect c sg)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true)
    (hst'3 : c'.state = .CloseWait ∨ c'.state = .Closing ∨ c'.state = .TimeWait)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  obtain ⟨c3, c4, c5, c0, y, c6, hc3, a2, a3, a4, a5, -, -, -, -, h5fin, -, -, -, -, -,
    -, -, hyn, hylt, -, hyfresh, hyst2, hyT, -, hyB, -, hyfin, -, -, -, -, -, hc'eq, -⟩ :=
    peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
      hverd hbytes hm hpass hgo hrun htaken
  obtain ⟨hc5shape, -⟩ :=
    pre_text_shape_any (isAcc := true) (by rw [hrecv2]; exact env.next_lim) hc3 (fun _ => a2)
      (fun h => a3 (h rfl)) (fun _ => a4) (fun h => a5 (fun hc => h rfl hc))
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst2]
    obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
      TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hylim : y.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  have h6pr : c6.probes_unanswered = y.probes_unanswered := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : y.idle with
      | Off => rw [hoff hid]
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : y.idle with
        | Off => rw [hoff hid]
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
      | Sent a0 =>
        obtain ⟨hacked, hpend⟩ := hsent a0 hsf
        by_cases hgt : y.send.una.val > a0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : y.idle with
          | Off => rw [hoff hid]
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]
  constructor
  · have htk : FinTailKeep c2 c' := by
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ :=
        peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
          hverd hbytes hm hpass hgo hrun htaken
      exact k
    obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge', -, -, -, -, -, -, hnow', -⟩ :=
      peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
        hverd hbytes hm hpass hgo hrun htaken
    have hnext_ge : c.recv.next.val ≤ c'.recv.next.val := by
      obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hn', -⟩ :=
        peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
          hverd hbytes hm hpass hgo hrun htaken
      have h1 := hyB.1
      have h5r : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
      rw [h5r] at h1
      omega
    have hnss' : c'.state ≠ .SynSent := by
      rcases hst'3 with h0 | h0 | h0 <;> rw [h0] <;> intro h' <;> cases h'
    refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hm hpass hgo
      hrun htk hnow' hedge' hnext_ge hnss' ?_ ceHon q samp hes
    intro _ c4b c5b c6b h5bst _ hc6b h54a h54b h54c hc'eqb
    have hsync5 : TcpLayerTopCloseArrivePeerFinGoRow.Synced c5b.state = true := by
      rw [h5bst, ← hyst2]
      rcases hyopen with e | e | e <;> rw [e] <;> rfl
    obtain ⟨hat, hrec6, hlas⟩ := TcpLayerTopDataGeneralGo.arrive_text_ts_at_synced
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst hc6b hsync5
    rw [hc'eqb]
    exact ⟨hrec6.trans h54a, hlas.trans h54b, hat.trans h54c⟩
  · intro hoff0
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', -, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have hr : c.send.una.val - c.send.max_window.val ≤ ack'.val ∧ ack'.val ≤ c.send.max.val := by
      by_contra hn; cases (hout' (by omega)).1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hidle2, -, -, -, -, -, -,
      hpr2, -⟩ := hin2' hr
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      cases hs : c3.agreed.stamps with
      | Off => rw [a3 hs]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [a2 hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [a4 hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [a5 hoff]
    have hypr : y.probes_unanswered = c5.probes_unanswered := by rw [hyT]
    have hc'pr : c'.probes_unanswered = c6.probes_unanswered := by rw [hc'eq]
    rw [hc'pr, h6pr, hypr, h5pr, h4pr,
      (alive_heard_probes_unanswered (mem := mem) hc3).2 (hidle2.trans hoff0), hpr2]

#print axioms peerFin_in_order_ts_and_probes

end InOrderTimers

#print axioms peerFin_in_order_timers

end TcpLayerTopCloseArrivePeerFinInOrder
