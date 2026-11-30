import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsWalk
import TcpLayerTopDataGeneralGoSameAckFieldsCut
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualRecvFields
import TcpLayerTopCloseArrivePeerFinResidualOpenFields

/-! # TcpLayerTopCloseArrivePeerFinResidual: owed ACK, Timestamps, probes and outstanding data on a bare in-order FIN -/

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
set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinResidual

section PerSlice
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`owed_sync` on any bare in-order `<FIN>`** (`c'.ack_owed = true`, `c'.recv.next.val = c.recv.next.val + 1`,
and `c.send.iss < c.send.una` or `c'.send.next = c.send.next`): an owed ACK stays at or below the
new RCV.NXT and keeps its serial window, since RCV.NXT moves up to at most the kept offered edge
(`owedWindow_after_receive`). -/
theorem peerFin_bare_owed_sync {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hnext_ok : c.send.next = c.send.iss → c'.send.next = c'.send.iss)
    (hact : x.d.action = .process) (hverd : x.d.verdict = .accept)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hack_owed' : c'.ack_owed = true)
    (hmono : c.recv.next.val ≤ c'.recv.next.val) (hcap : c'.recv.next.val ≤ c.recv.edge.val)
    (hedge' : c'.recv.edge = c.recv.edge) :
    Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: es)) := by
  intro _ r hr
  have hws := cwndOnly_proj hes
  obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
    inc.proto x hact hverd env.phase hmatch0.not_ended
  change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
  rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed] at hr
  rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _⟩ | ⟨rfl, hsyn⟩
  · refine Or.inl ⟨n, rfl, hack_owed', (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).1, ?_⟩
    rw [hedge']
    exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono hcap).2
  · exact Or.inr (Or.inl ⟨rfl, hack_owed'⟩)
  · exact Or.inr (Or.inr ⟨rfl, hnext_ok hsyn⟩)

/-- Helper: on any bare in-order `<FIN>` (`Established`, `FinWait1`, or `FinWait2`), discharges
BOTH `Fld.ts_sync` AND `c.idle = .Off → c'.probes_unanswered = c.probes_unanswered` directly from
`aogw_go_tail` + `arrive_text_bare_fin` + `finTail_fin` + `arrive_fin_spec`. -/
theorem peerFin_bare_ts_and_probes {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {m : RecvMore} {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
    (htk : FinTailKeep c2 c')
    (hnow' : c'.now = c.now) (hedge' : c'.recv.edge = c.recv.edge)
    (hnext_ge : c.recv.next.val ≤ c'.recv.next.val)
    (hnss' : c'.state ≠ .SynSent)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) ∧
    (c.idle = .Off → c'.probes_unanswered = c.probes_unanswered) := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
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
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hkeep_text : ∀ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state → c5.recv = c.recv →
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 →
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent ∧
      c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧
      c6.probes_unanswered = c5.probes_unanswered ∧ c6.state ≠ .Closed := by
    intro c5 c6 hs5 hr5 htxt
    have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
      rw [hs5]; exact hst2_open
    have hbare := TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 c5 sg bytes hst5_open hfin' hsyn'
      (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
      (by rw [hr5]; exact hpos)
    obtain ⟨c6b, hfinRun, htailFin⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 (by rw [hr5]; exact hroom) (by rw [hr5]; exact hfresh)
      (by rw [hr5]; have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    rw [hbare, htailFin] at htxt; obtain rfl := TcpLayerArrive.ok_inj htxt.symm
    obtain ⟨c6c, hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c5 (by change c5.recv.next.val < _; rw [hr5]; exact env.next_lim)
    rw [hfinRun] at hrun''; obtain rfl := TcpLayerArrive.ok_inj hrun''
    obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ :=
      hfreshSpec (by change c5.recv.fin = false; rw [hr5]; exact hfresh)
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : c5.idle with
      | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hsf
        by_cases hgt : c5.send.una.val > at0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : c5.idle with
          | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]; exact ⟨rfl, rfl, rfl, rfl, fun h => by cases h⟩
  obtain ⟨L, W, isAcc, c3a, c4a, c5a, c6a, hL, hW, hacc, hc3a, hc4aa, hc4ba, hc5aa, hc5ba, hc6a, htaila⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim)
    hc3a hc4aa hc4ba hc5aa (fun h => hc5ba (fun hc => h hA hc))
  have hk6 := hkeep_text c5a c6a (by rw [hc5shape]) (by rw [hc5shape]; exact hrecv2) hc6a
  obtain ⟨_, _, hncl_t⟩ := htaila hA
  obtain ⟨_, _, hc'eq⟩ := hncl_t hk6.2.2.2.2
  constructor
  · refine peerFin_ts_sync hRows hslot hopen hmatch0 env hseg hrst hsyn hack hverd hm hpass hgo
      hrun htk hnow' hedge' hnext_ge hnss' ?_ ceHon q samp hes
    intro _ c4b c5b c6b hs5 hr5 hc6b h54a h54b h54c hc'eqb
    have hk := hkeep_text c5b c6b hs5 hr5 hc6b
    rw [hc'eqb]
    exact ⟨hk.1.trans h54a, hk.2.1.trans h54b, hk.2.2.1.trans h54c⟩
  · intro hoff0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3a] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4a.probes_unanswered = c3a.probes_unanswered := by
      cases hs : c3a.agreed.stamps with
      | Off => rw [hc4ba (fun _ => hs)]
      | On =>
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3a sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4aa hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
    have h5pr : c5a.probes_unanswered = c4a.probes_unanswered := by
      by_cases hce : ce = true ∧ c4a.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4a with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4a sg with ece_owed := true } }
        rw [hc5aa hA hce.1 hce.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : ce = true → c4a.agreed.ecn = .Off := fun hc => by
          cases he : c4a.agreed.ecn; rfl; exact absurd ⟨hc, he⟩ hce
        rw [hc5ba hoff]
    have hc'pr : c'.probes_unanswered = c6a.probes_unanswered := by rw [hc'eq]
    rw [hc'pr, hk6.2.2.2.1, h5pr, h4pr,
      (alive_heard_probes_unanswered (mem := mem) hc3a).2 (hidle2.trans hoff0), hpr2]

/-- Helper: on any bare in-order `<FIN>` (`Established`, `FinWait1`, `FinWait2`), `c'.early.rows = c.early.rows`
and `c'.outstanding_since = c2.outstanding_since`. -/
theorem peerFin_bare_early_and_outstanding {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c')) :
    c'.early.rows = c.early.rows ∧ c'.outstanding_since = c2.outstanding_since := by
  have hopen : IsOpenDataState c.state := by rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, -⟩ := open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
    (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · left; rw [h0] at hst2; exact hst2
    · cases hsf : c.send.fin with
      | Sent at0 =>
        simp only [h0, hsf] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at0.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inr (Or.inl hst2)
      | None | Queued => simp only [h0, hsf] at hst2; exact Or.inr (Or.inl hst2)
    · right; right; rw [h0] at hst2; exact hst2
  have hstorage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sackLen hgo
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; exact this
    have hmiss : rxMissing c arv.segment = false := by
      cases h0 : rxMissing c arv.segment; rfl; simp [rxVerd, h0] at hverd
    have hrej : rxPawsRej c arv.segment = false := by
      cases h0 : rxPawsRej c arv.segment; rfl; simp [rxVerd, hmiss, h0] at hverd
    have hin : rxInWin c arv.segment = true := by
      cases h0 : rxInWin c arv.segment; simp [rxVerd, hmiss, hrej, h0] at hverd; rfl
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'; obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]; exact hin
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim)
    hc3 hc4a hc4b hc5a (fun h => hc5b (fun hc => h hA hc))
  have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [hc5shape]; exact hst2_open
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hedge_lim : c.recv.edge.val < seq.LIMIT.val := by
    have h1 := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (open_data_has_four_tuple hopen) |>.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    omega
  have hbare := TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 c5 sg bytes hst5_open hfin' hsyn'
    (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
    (by rw [hrecv5]; exact hpos)
  obtain ⟨c6b, hfinRun, htailFin⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by rw [hrecv5]; exact hroom) (by rw [hrecv5]; exact hfresh)
    (by rw [hrecv5]; have : c.recv.next.val < c.recv.edge.val := hroom; omega)
  rw [hbare, htailFin] at hc6; obtain rfl := TcpLayerArrive.ok_inj hc6.symm
  obtain ⟨c6', hr', -, hfr⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by change c5.recv.next.val < _; rw [hrecv5]; exact env.next_lim)
  rw [hfinRun] at hr'; obtain rfl := TcpLayerArrive.ok_inj hr'
  obtain ⟨_, _, _, _, _, hestF, hfw1F, hfw2F, -⟩ :=
    hfr (by change c5.recv.fin = false; rw [hrecv5]; exact hfresh)
  have h6keep : c6.early.rows = c5.early.rows ∧ c6.outstanding_since = c5.outstanding_since ∧
      c6.state ≠ .Closed := by
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : c5.idle with
      | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
      | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hsf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hsf)
        cases hid : c5.idle with
        | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
        | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
      | Sent a0 =>
        obtain ⟨hacked, hpend⟩ := hsent a0 hsf
        by_cases hgt : c5.send.una.val > a0.val
        · obtain ⟨_, e, _⟩ := hacked hgt; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : c5.idle with
          | Off => rw [hoff hid]; exact ⟨rfl, rfl, fun h => by cases h⟩
          | On => obtain ⟨_, _, e, _, _⟩ := hon hid; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
    · obtain ⟨_, e, _⟩ := hfw2F h5; rw [e]; exact ⟨rfl, rfl, fun h => by cases h⟩
  obtain ⟨_, _, hncl_t⟩ := htail hA
  obtain ⟨_, _, hc'eq⟩ := hncl_t h6keep.2.2
  refine ⟨?_, ?_⟩
  · have h1 : c'.early.rows = c6.early.rows := by rw [hc'eq]
    have h2 : c5.early.rows = c2.early.rows := by rw [hc5shape]
    rw [h1, h6keep.1, h2, hstorage.2]
  · have h1 : c'.outstanding_since = c6.outstanding_since := by rw [hc'eq]
    have h2 : c5.outstanding_since = c2.outstanding_since := by rw [hc5shape]
    rw [h1, h6keep.2.1, h2]

end PerSlice

#print axioms peerFin_bare_owed_sync

end TcpLayerTopCloseArrivePeerFinResidual
