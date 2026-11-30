import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArriveLastSend
import TcpLayerTopCloseArriveClosingGoRest
import TcpLayerTopCloseArriveClosingGoReplies
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopDataGeneralGoProcAlive
import TcpLayerTopDataGeneralGoAdvRtt
import TcpLayerTopDataGeneralGoAdvRow
import TcpLayerTopDataGeneralGoSameAck
import TcpLayerTopDataGeneralGoSameAckFieldsRow
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopDataGeneralGoAdvTailFields
import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopDataGeneralGoProcAnswer
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopOpenGoTail
import TcpLayerTopDataGeneralGoSameAckEntry
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopDataGeneralGoAdvSackStep
import TcpLayerTopCloseArrivePeerFinResidualTimers
import TcpLayerTopCloseArrivePeerFinResidualRowMatch
import TcpLayerTopCloseArrivePeerFinResidualEcn
import TcpLayerTopCloseArrivePeerFinResidualNonAdv
import TcpLayerTopCloseArrivePeerFinResidualBareFields
import TcpLayerTopCloseArrivePeerFinResidualAdvAck

/-! # TcpLayerTopCloseArrivePeerFinResidual: FIN-WAIT-1 to CLOSING or TIME-WAIT: state sync and ProcRowOk -/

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

/-- A row whose log reads synchronized after the arrival `x` has sent its SYN:
SND.MAX > ISS. With SND.MAX = ISS the row's log holds no SYN of ours
(`unsent_syn_no_syns`), so no ACK of it was processed (`synAcked = false`). This
covers SND.UNA = ISS, a FIN-WAIT-1 row left by a CLOSE in SYN-RECEIVED. -/
theorem peerFin_iss_lt_max_of_ready {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state)
    (hready : established inc.agreed (inc.proto ++ [.received x]) = true) :
    c.send.iss.val < c.send.max.val := by
  by_contra hnot
  have heq : c.send.max.val = c.send.iss.val := by
    have := env.iss_le_una; have := env.una_le_max; omega
  have hnil : ourSyns (inc.proto ++ [.received x]) = [] := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received]
    exact (hmatch0.unsent_syn_no_syns hft heq).1
  have hsa := TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil inc.agreed _ hnil
  unfold established at hready
  rw [hsa, Bool.and_false] at hready
  cases hready

/-- **A synchronizing arrival on a row whose SYN is unacknowledged acknowledges it**
(SND.UNA = ISS; the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left). The log after the arrival is
established only if its send state latched the ACK of our SYN, and the latch is set only by an
ACK that advances SND.UNA past ISS (`sndStep`; RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE:
"If SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state"). The log's send state reads
the row's (`snd_sync`), and the advance is the row's (`peerFin_go_acks_new`). -/
theorem peerFin_adv_of_syn_unacked {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiss_max : c.send.iss.val < c.send.max.val)
    (hui : c.send.una = c.send.iss)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = true) :
    c.send.una.val < ack.val := by
  by_contra hn
  obtain ⟨x, hx⟩ : ∃ x : Rx, x = openRx c c.now.val bts arv .process ceHon q samp := ⟨_, rfl⟩
  rw [← hx] at hready
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
    rw [hss0.2.2.2.1, hui]; simp
  have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack
    hgo hlift ceHon q samp
  rw [← hx, decide_eq_false hn] at hnew
  have hactx : x.d.action = .process := by rw [hx]; rfl
  have hackx : x.seg.header.flags.ack = true := by rw [hx]; exact hack
  have hadvF : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
      le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) = false := by
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      have h0 := hnew
      unfold acksNew at h0
      rw [(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x hactx hackx
        hiss_some).1, hc] at h0
      simp only [↓reduceIte] at h0
      rw [(Bool.and_eq_true_iff.mp hc).1] at h0
      cases h0
  have hS : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = false := by
    have e := (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x []
      (fun _ h => by cases h)).1
    rw [List.append_nil] at e
    rw [e]
    unfold sndStep
    simp only [hactx, beq_self_eq_true, hackx, hiss_some, Bool.and_self, ↓reduceIte, hsa0, hadvF,
      Bool.and_false, Bool.or_false]
  unfold established at hready
  rw [hS, Bool.and_false] at hready
  cases hready

/-- **State-sync and TIME-WAIT exactness for a bare in-order `<FIN>` on `FinWait1`**
(any SND.UNA, SND.UNA = ISS included; `hiss_max` from `peerFin_iss_lt_max_of_ready`): discharges `c'.state = .Closing ∨ c'.state = .TimeWait`,
`StateSyncAt`, `TwEntered` + `TwExactAt` (when our FIN is acknowledged), `c'.state = .TimeWait → c'.send.una = c'.send.max`,
and `c'.state = .Closing → c'.send.fin ≠ .None`. -/
theorem peerFin_finWait1_bare_state_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw1 : c.state = .FinWait1) (hiss_max : c.send.iss.val < c.send.max.val)
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    (c'.state = .Closing ∨ c'.state = .TimeWait) ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    (c'.state = .TimeWait → TwEntered c c' ∧ TwExactAt inc.agreed (inc.proto ++ [.received x]) c' ∧
      c'.send.una = c'.send.max) ∧
    (c'.state = .Closing → c'.send.fin ≠ .None) ∧
    (c'.state = .Closing → ∀ a : U64, seq.lift_seq c.send.una sg.ack = ok a →
      (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < a.val then a.val else c.send.una.val) > at'.val)
        | _ => false) = false) := by
  intro x
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  obtain ⟨c5, c6, hc5_st, hrecv5, hsend5, hc5_now, -, hrun_fin, hc'6, -, htk, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, hfin_io, -⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hnext5 : c5.recv.next = c.recv.next := by rw [hrecv5]
  have hrfin5 : c5.recv.fin = false := by rw [hrecv5]; exact hfresh
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, _, -, -, -, -, -, -⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift ⟨hlo, hhi⟩ hgo
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout', hin2'⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := ⟨hlo, hhi⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_cases⟩ :=
    hin2' hrange
  have hfin_eq2 : c2.send.fin = c.send.fin := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => (hfin_cases.1 h).2.2.2.2.2.1) (fun h => (hfin_cases.2 h).1 hfw1 |>.2.2.2.2.2.2.1)
  have h5fin : c5.send.fin = c.send.fin := by rw [hsend5]; exact hfin_eq2
  have h5una : c5.send.una = c2.send.una := by rw [hsend5]
  have h5max : c5.send.max = c.send.max := by rw [hsend5]; exact hmax2
  have h5una_ge : c.send.una.val ≤ c5.send.una.val := by rw [h5una, huna2]; split <;> omega
  have h5una_le : c5.send.una.val ≤ c.send.max.val := by rw [h5una, huna2]; split <;> [exact hhi; exact env.una_le_max]
  have hac : activeClose inc.agreed inc.proto = true := by
    have hfin_ne : c.send.fin ≠ .None := hmatch0.fin_in_closing (Or.inl hfw1)
    have hcl_any : List.any (entries inc.log) Entry.closeCall = true := (hmatch0.fin_called_iff hft).mp hfin_ne
    obtain ⟨e, he, hcc⟩ := List.any_eq_true.mp hcl_any
    cases e with
    | user t u =>
      cases u with
      | close =>
        have hpf0 : (peerFinSeq inc.agreed inc.proto).isSome = false := by
          obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hfw1]; intro h; cases h)
          exact hpf.trans hfresh
        have hmem_p : Event.closeRequested t ∈ inc.proto := by
          show Event.closeRequested t ∈ proj (entries inc.log)
          unfold proj; rw [List.mem_filterMap]
          exact ⟨.user t .close, he, rfl⟩
        exact TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto hmem_p
          (by cases h0 : peerFinSeq inc.agreed inc.proto <;> simp [h0] at hpf0 ⊢)
      | _ => simp [Entry.closeCall] at hcc
    | _ => simp [Entry.closeCall] at hcc
  have hnext5_eq : UInt32.ofNat c5.recv.next.val = rs0.next + UInt32.ofNat 0 := by
    have hadd0 : rs0.next + UInt32.ofNat 0 = rs0.next := by simp
    rw [hnext5, hadd0]
    obtain ⟨rs1, hrs1, hrn1, -⟩ := hmatch0.rcv_sync hft (by rw [hfw1]; intro h; cases h)
    rw [env.rcv] at hrs1; obtain rfl := Option.some.inj hrs1; exact hrn1.symm
  -- Determine whether our FIN is acknowledged by `c5.send.una`.
  have hofa_iff : ourFinAcked inc.agreed (inc.proto ++ [.received x]) =
      (match c.send.fin with | .Sent at' => decide (c5.send.una.val > at'.val) | _ => false) := by
    have hof_rx : ourFinSeq (inc.proto ++ [.received x]) = ourFinSeq inc.proto :=
      (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).2.2.2.2.1
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c5.send.una.val := by
      have hss0 := hmatch0.snd_sync hft hiss_max
      have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
      have huna1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).1
      have hnew := peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env hiss_some hseg hack hgo hlift
      rw [huna1, h5una, huna2]
      by_cases hadv : c.send.una.val < ack.val
      · have h0 : acksNew inc.agreed inc.proto x = true := by rw [hnew]; exact decide_eq_true hadv
        unfold acksNew at h0; rw [huna1] at h0
        cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
            le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
        | false =>
          rw [hc] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
          rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h0; omega
        | true =>
          simp only [↓reduceIte, hadv]
          have hlif : ack.val % 4294967296 = sg.ack.val := by
            have hb2 : c.send.una.val < 2 ^ 62 := by
              have := env.una_le_max; have := env.max_lim
              rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this; omega
            have hl := TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hb2
            rw [hlift] at hl; simp only [Aeneas.Std.WP.spec_ok] at hl
            have hlt := sg.ack.hBounds; simp only [UScalarTy.U32_numBits_eq] at hlt
            have hlo0 : 4294967296 ≤ c.send.una.val := by
              have h1 := env.iss_lo; have h2 := env.iss_le_una
              rw [show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; decide] at h1; omega
            rw [hl]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
            split <;> omega
          change x.seg.header.ack = UInt32.ofNat ack.val
          have hxack : x.seg.header.ack = arv.segment.header.ack := rfl
          rw [hxack, hseg.ack]
          exact UInt32.ext (by simp; exact hlif.symm)
      · have h0 : acksNew inc.agreed inc.proto x = false := by rw [hnew]; exact decide_eq_false hadv
        unfold acksNew at h0; rw [huna1] at h0
        cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
            le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hadv]; exact env.snd_una
        | true =>
          rw [hc] at h0; simp only [↓reduceIte] at h0
          rw [(Bool.and_eq_true_iff.mp hc).1] at h0; cases h0
    unfold ourFinAcked; rw [hof_rx]
    cases hsf : c.send.fin with
    | None =>
      have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf); rw [h0]
    | Queued =>
      have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf); rw [h0]
    | Sent at' =>
      have h0 := (hmatch0.fin_sent_iff hft).1 at' hsf; rw [h0]; dsimp only
      rw [huna_rx]
      obtain ⟨hat_ge_una, hat_max⟩ := hfin_flight at' hsf
      have hdiff_lt : c.send.max.val - c.send.una.val ≤ 1073741826 := env.flight_le
      simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32]
      by_cases hgt : c5.send.una.val > at'.val
      · simp only [hgt, decide_true, decide_eq_true_eq]; omega
      · simp only [hgt, decide_false, decide_eq_false_iff_not]; omega
  -- Split on whether `c2.state = .FinWait2` (our FIN just got ACKed!) or `c2.state = .FinWait1`!
  cases hsf : c.send.fin with
  | Sent at' =>
    by_cases hgt : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
    · -- Our FIN is acknowledged: `c2.state = .FinWait2` → `c'.state = .TimeWait`!
      have h5st : c5.state = .FinWait2 := by rw [hc5_st]; simp [hfw1, hsf, hgt] at hst2; exact hst2
      have h5gt : c5.send.una.val > at'.val := by
        rw [h5una, huna2]; by_cases hlt : c.send.una.val < ack.val <;> simp only [hlt, ↓reduceIte] at hgt ⊢ <;> exact hgt
      have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true := by
        rw [hofa_iff, hsf]; exact decide_eq_true h5gt
      have hof_some : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) :=
        (hmatch0.fin_sent_iff hft).1 at' hsf
      obtain ⟨_, htw_ent6, hst_sync6, _, _, _, htw_ex6⟩ :=
        TcpLayerTopCloseArriveFinStep.finWait2_fin
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 c6 inc.agreed inc.proto x rs0 0 hrun_fin h5st hrfin5
          (by rw [hnext5]; exact env.next_lim)
          hfin_io hnext5_eq hof_some hofa' (by rw [hc5_now]; rfl)
      have hst_tw : c'.state = .TimeWait := by rw [hc'6]; exact htw_ent6.state
      have htw_ent' : TwEntered c c' := by
        rw [hc'6]
        exact ⟨htw_ent6.state, htw_ent6.retransmit, htw_ent6.ack, htw_ent6.persist, htw_ent6.idle,
          by rw [htw_ent6.time_wait, hc5_now], htw_ent6.wake, htw_ent6.keep_alive,
          htw_ent6.user_timeout, by rw [htw_ent6.far, hc5_now]⟩
      have htw_ex' : TwExactAt inc.agreed (inc.proto ++ [.received x]) c' := by
        rw [hc'6]; exact htw_ex6
      have hum' : c'.send.una = c'.send.max := by
        obtain ⟨_, hat_max⟩ := hfin_flight at' hsf
        apply UScalar.eq_of_val_eq
        rw [htk.send, ← h5una, hmax2]
        omega
      refine ⟨Or.inr hst_tw, by rw [hc'6]; exact hst_sync6, fun _ => ⟨htw_ent', htw_ex', hum'⟩,
        (fun hcl => by rw [hst_tw] at hcl; cases hcl), (fun hcl => by rw [hst_tw] at hcl; cases hcl)⟩
    · -- Our FIN is NOT acknowledged: `c2.state = .FinWait1` → `c'.state = .Closing`!
      have h5st : c5.state = .FinWait1 := by rw [hc5_st]; simp [hfw1, hsf, hgt] at hst2; exact hst2
      have h5ngt : ¬ c5.send.una.val > at'.val := by
        rw [h5una, huna2]; by_cases hlt : c.send.una.val < ack.val <;> simp only [hlt, ↓reduceIte] at hgt ⊢ <;> exact hgt
      have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
        rw [hofa_iff, hsf]; exact decide_eq_false h5ngt
      obtain ⟨_, hcl6, _, _, _, _, _, hst_sync6, _, _⟩ :=
        TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c5 c6 inc.agreed inc.proto x rs0 0 hrun_fin h5st hrfin5
          (by rw [hnext5]; exact env.next_lim)
          (fun a0 ha0 => by rw [h5fin, hsf] at ha0; cases ha0; exact h5ngt)
          hfin_io hnext5_eq hac hofa'
      have hst_cl : c'.state = .Closing := by rw [hc'6]; exact hcl6
      refine ⟨Or.inl hst_cl, by rw [hc'6]; exact hst_sync6,
        (fun htw => by rw [hst_cl] at htw; cases htw),
        (fun _ => by rw [htk.send, hfin_eq2, hsf]; intro h; cases h),
        (fun _ a ha => by
          rw [hlift] at ha
          obtain rfl := TcpLayerArrive.ok_inj ha
          exact decide_eq_false hgt)⟩
  | None => exact absurd hsf (hmatch0.fin_in_closing (Or.inl hfw1))
  | Queued =>
    have h5st : c5.state = .FinWait1 := by rw [hc5_st]; simp [hfw1, hsf] at hst2; exact hst2
    have hofa' : ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false := by
      rw [hofa_iff, hsf]
    obtain ⟨_, hcl6, _, _, _, _, _, hst_sync6, _, _⟩ :=
      TcpLayerTopCloseArriveFinStep.finWait1_fin_closing
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c5 c6 inc.agreed inc.proto x rs0 0 hrun_fin h5st hrfin5
        (by rw [hnext5]; exact env.next_lim)
        (fun a0 ha0 => by rw [h5fin, hsf] at ha0; cases ha0)
        hfin_io hnext5_eq hac hofa'
    have hst_cl : c'.state = .Closing := by rw [hc'6]; exact hcl6
    refine ⟨Or.inl hst_cl, by rw [hc'6]; exact hst_sync6,
      (fun htw => by rw [hst_cl] at htw; cases htw),
      (fun _ => by rw [htk.send, hfin_eq2, hsf]; intro h; cases h),
      (fun _ _ _ => rfl)⟩

/-- **The ACK of our SYN on the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left** (SND.UNA = ISS,
RFC 9293 section 3.10.7.4): our SYN and FIN are all that was sent (SND.MAX <= ISS + 2: no text
queued, `RowMatchesInc.syn_unacked_no_text`), so after the advancing ACK at most the FIN octet
is outstanding and the ACK check takes no SACK entry (`fw1_iss_ack_cong`). It keeps SMSS,
counts no duplicate ACK, leaves no fast recovery and no previous loss window
(`RowReads.fw1_syn_cong`), and keeps `recover` (`AckSackStage.advancing_recovery`: only a SACK
entry moves it). -/
theorem peerFin_fw1_iss_ack {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ack pos : U64}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw1 : c.state = .FinWait1) (hui : c.send.una = c.send.iss)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hlo : c.send.una.val - c.send.max_window.val ≤ ack.val) (hhi : ack.val ≤ c.send.max.val)
    (hadv : c.send.una.val < ack.val) :
    c.send.max.val ≤ c.send.iss.val + 2 ∧
    c2.congestion.mss = c.congestion.mss ∧ c2.congestion.duplicate_acks = 0#u64 ∧
    c2.congestion.recovery ≠ .Fast ∧ c2.send_cold.prev_loss_end = 0#u64 ∧
    c2.congestion.recover = c.congestion.recover ∧
    (ack.val ≤ c.send.iss.val + 1 →
      c2.cc.cubic.epoch_active = true → c.cc.cubic.epoch_active = true) ∧
    ((ack.val ≤ c.send.iss.val + 1 ∨
        ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val ≤ c.send.iss.val + 1) →
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val) := by
  have hft : HasFourTuple c.state := by rw [hfw1]; trivial
  have wf0 := slotWf_of_rowsInv hRows hslot
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨-, sendRing, -, -, -, -, board, -, -, -, -, -, -, -, -, hConnected⟩ := wf0
  obtain ⟨issCycle, -, -, -, maxLimit, span, -, -, shift, -, -, -, -, -, -, -, rttConfig, rtt,
    -, -, -, -, -, -, -, congestion, -⟩ := hConnected hft
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    apply span.trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have hcong := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
  -- SND.MAX <= ISS + 2: no text queued (`syn_unacked_no_text`), the FIN octet at most
  have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
  obtain ⟨hmss, hdup, hnf2, hprev, hepoch, hcwnd⟩ :=
    TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_ack_cong (bufLaw laws) (runsLaw laws) hgo
      hfw1 hui board sendRing congestion issCycle maxLimit shift rttConfig rtt flight
      hcong.not_fast hcong.prev_loss_zero hmax2 hlift hpos hlo hhi hadv
  -- `recover` moves only on a SACK entry, which leaves fast recovery on
  have flight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift ⟨hlo, hhi⟩ env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight'
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hc3
  have hrecover : c2.congestion.recover = c.congestion.recover := by
    rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.advancing_recovery _ _ _ _ stage hadv with
      h | ⟨-, -, hfast, -⟩
    · rw [hcr]; exact h
    · rw [← hcr] at hfast; exact absurd hfast hnf2
  exact ⟨hmax2, hmss, hdup, hnf2, hprev, hrecover, hepoch, hcwnd⟩

#print axioms peerFin_fw1_iss_ack

/-- **`ProcRowOk` for the bare in-order `<FIN>` on `FinWait1`**, past our SYN or at SND.UNA = ISS
(a CLOSE in SYN-RECEIVED), where the arrival is the ACK of our SYN (`peerFin_adv_of_syn_unacked`;
its `snd_sync` is `go_snd_sync_syn`, its crossing check reads `RowReads.shift_off`, and the old log
holds no congestion record for `ecn_sync`) (`FinWait1 → Closing`, or `→ TimeWait` when the ACK also
covers our FIN): assembled through
`peerFin_procRowOk_of_match`. Our sent FIN is in flight (`close_fin_flight`); the state, its
TIME-WAIT entry and timer come from `peerFin_finWait1_bare_state_sync`; `retrans_sync` and
`retrans_timer_ge_lastSend` hold at `TimeWait` through `SND.UNA = SND.MAX`; `AdvReactionOk` and
`rto_sync`, `last_send_rto`, `karn_sync`, `urgent_sync` are proved on a non-advancing ACK and
on an advancing one (from the ACK stage, in CLOSING and in TIME-WAIT; at SND.UNA = ISS as on
CLOSING, `close_go_rto_sync_synack`). `cong_sync` at SND.UNA = ISS is `synRecv_go_cong_sync`
(the old log holds no congestion record; the ACK takes no SACK entry, `peerFin_fw1_iss_ack`).
The rest is `hleaf`: the reaction, `cong_sync` past our SYN and `ecn_sync` on an ACK of nothing new;
the zero-window probe reading (`proc_zwp`), `retrans_sync` and `retrans_timer_ge_lastSend` at
`Closing` come from the ACK stage, which keeps its row while our FIN is unacknowledged. -/
theorem peerFin_finWait1_procRowOk {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize}
    {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hfw1 : c.state = .FinWait1)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hverd : rxVerd c arv.segment = .accept)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize) (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hchecks : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hactOk : ∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) = true)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hnow_le : c.now.val ≤ s'.clock.val)
    (hpr_off : c.idle = .Off → c.probes_unanswered = 0#u8)
    (hleaf :
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let optCong := pinCong c c2 c' ack
      let emitCwndRed := pinCwndRed c c2 ack sg
      let rs := pinReaction c c2 c' ack sg c.now.val
      let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ((¬ c.send.una.val < ack.val ∧ optCong = none ∧ emitCwndRed = false) ∨
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed) rs ∧
      (c.send.iss.val < c.send.una.val →
        Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c) c' inc')) :
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt none optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
        rs ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw1]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hiss_max : c.send.iss.val < c.send.max.val := peerFin_iss_lt_max_of_ready hmatch0 env hft hready
  -- Past our SYN, or at SND.UNA = ISS (a CLOSE in SYN-RECEIVED), where the arrival is the ACK of
  -- our SYN (`peerFin_adv_of_syn_unacked`).
  have hsa : c.send.iss.val < c.send.una.val ∨ c.send.una = c.send.iss := by
    by_cases hui : c.send.una = c.send.iss
    · exact Or.inr hui
    · left
      have := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      omega
  have hadv_iss : c.send.una = c.send.iss → c.send.una.val < ack.val := fun hui =>
    peerFin_adv_of_syn_unacked hmatch0 env hft hiss_max hui hseg hack hgo hlift hready
  obtain ⟨hreact_or, hstep, hcongPast⟩ := hleaf
  obtain ⟨hrs_all, hpin, hpinE0, -⟩ := pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)
  have hrs : ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, Reaction e ∧ e.time = c.now.val :=
    fun e he => (hrs_all e he).1
  have hrs_nortt : ¬ c.send.una.val < ack.val →
      ∀ e ∈ pinReaction c c2 c' ack sg c.now.val, e.isRtt = false := fun _ e he => (hrs_all e he).2
  have hpinE := fun (hA : c.send.una.val < ack.val) (hE : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) =>
    And.intro ((hpinE0 hE).1 hA) (hpinE0 hE).2
  clear hrs_all hpinE0
  generalize hrsDef : pinReaction c c2 c' ack sg c.now.val = rs at hstep hcongPast hrs hrs_nortt hpin hpinE
  generalize hcrDef : pinCwndRed c c2 ack sg = emitCwndRed at hreact_or hstep hcongPast hpin hpinE
  generalize hocDef : pinCong c c2 c' ack = optCong at hreact_or hstep hcongPast hpin hpinE
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  let es := burstEs x.t optRtt none optCong emitCwndRed ++ rs
  let rest := advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
  let r_evs := procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hreact_full : AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
      (entries inc.log) x m optRtt none optCong emitCwndRed := by
    rcases hreact_or with ⟨hnadv, rfl, rfl⟩ | hr
    · have hs0 : samp = none := by unfold samp sampOf; simp [hnadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hnadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      rw [hx0, hr0]
      exact peerFin_nonAdv_advReactionOk hmatch0 env hft hiss_max hseg hack hgo hlift hnadv
    · exact hr
  refine ⟨optCong, emitCwndRed, rs, hreact_full, hrs, hstep, ?_⟩
  have hes : ∀ e ∈ es, ReactEntry e := burstEs_react hrs
  -- our sent FIN is the last octet and not yet acknowledged
  have hflight := TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
    (Or.inr (Or.inr hfw1))
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val → at'.val + 1 = c.send.max.val := fun at' hs _ => (hflight at' hs).2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, htk, _, hack_owed', howes', hnext', hrfin',
      hearly0, hrep', hgen, _, _, _, hnow', _, _, hrq, _, _, _, _, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready
  obtain ⟨hcl_tw, hst_sync, hTW, hcl_fin, hcl_nacked⟩ :=
    peerFin_finWait1_bare_state_sync hRows hslot hmatch0 env hfw1 hiss_max hflight hfresh hnoKept
      hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready
  obtain ⟨hcms', hst'3, _, hntw_t, hrto_fl, hpers_fl, hpers_w, hut_v, hidle_pos, hidle_ex,
      hwake_eq, hftw, hkam_wf, hutm_wf, hidle_iff, hrlo, hrhi, hkaf, hus, hos, hlh, hps,
      hidle', had_eq, hch_eq, hsum_eq, hlen_eq, hnag', hop', htos', hhop', hkam', hutm',
      hirs', hedge', hunack', htw_kao', hon_pr, hpa_eq⟩ :=
    peerFin_bare_in_order_timers hRows hNB hslot hcs_nm hmatch0 env (Or.inr (Or.inl hfw1)) hfresh
      hnoKept hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
      samp hready (fun h2 => by rw [hfw1] at h2; cases h2) hclk
  obtain ⟨-, -, -, -, -, g_iss, g_max, g_uge, g_un, g_nm, -, -, -, -, -, -, -, g_agr, g_ends,
      g_has, g_lastw, g_set⟩ :=
    peerFin_slot_rows hRows hslot hopen env hgo htk had_eq hch_eq hsum_eq hlen_eq
  obtain ⟨hfin', -, -⟩ := peerFin_send_max_le_buf_and_fin_wf hRows hslot hopen env hgo htk hfin_flight
  have hnss' : c'.state ≠ .SynSent := by
    rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  -- SND.UNA after the ACK check
  obtain ⟨ack1, hlift1, hlo1, hhi1⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift1
  have hack1 : ack1 = ack := (TcpLayerArrive.ok_inj hlift1).symm
  rw [hack1] at hlo1 hhi1
  obtain ⟨_, _, _, _, hun2', _, _, _, _⟩ :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
  have huna_syn : c.send.una = c.send.iss → c'.send.una = ack := fun hui => by
    rw [htk.send, hun2']; simp [hadv_iss hui]
  have hiss_una' : c.send.iss.val < c'.send.una.val := by
    rcases hsa with hiu | hui
    · have := g_uge; omega
    · rw [huna_syn hui]; have := hadv_iss hui; have := congrArg UScalar.val hui; omega
  have hsnd : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    intro hft' hlt
    rcases hsa with hiu | hui
    · have h0 := peerFin_bare_snd_sync (l' := l ++ r_evs) (m := m) (x := x) hR hcs_nm hmatch0 env
        (Or.inr (Or.inl hfw1)) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hlt
      rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
      exact h0
    · -- the ACK of our SYN (`go_snd_sync_syn`), with the send shift in force read off the log
      -- (`snd_shift_now`, `RowReads.shift_off`)
      have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
      obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
        (List.mem_of_getLast? hlast)
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
      have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
        TcpLayerTopCloseArriveClosingGoRest.snd_shift_now hR hlast hmatch0 hft
          (by rw [hfw1]; intro h0; cases h0)
          (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized het0.2.2.2.2.1
            hmatch0.not_ended hph)
          (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hrec.2.1.shift_off
      exact TcpLayerTopCloseArriveClosingGoMatch.go_snd_sync_syn (bufLaw laws) (runsLaw laws)
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (es := es)
        env hmatch0 hft hui hiss_max hshift hseg hsyn hack rfl rfl hgo htk.send hes
        (by rw [huna_syn hui]; exact hadv_iss hui) hft' hlt
  -- The advancing ACK past our SYN: `rto_sync` from the run's own sample, `last_send_rto`,
  -- `karn_sync` and `urgent_sync` from the ACK stage, as on CLOSE-WAIT
  -- (`peerFin_closeWait_dup_procRowOk`). The ACK stage leaves its row (CLOSING) or, when this
  -- ACK covers our FIN, moves it to FIN-WAIT-2 keeping its send state, RTT state and Karn
  -- marker (`peerFin_est_adv_ack_stage`); the acknowledged offset of the old log is
  -- SND.UNA - ISS - 1 with our FIN queued, unsent or sent and unacknowledged.
  have hadv_rto : c.send.una.val < ack.val →
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    intro hadv
    by_cases hui : c.send.una = c.send.iss
    · -- SND.UNA = ISS: the ACK of our SYN, as on CLOSING (`close_go_rto_sync_synack`,
      -- `close_go_last_send_rto`, `close_go_karn_sync_adv`). The old log is not established;
      -- the ACK takes no SACK entry (`peerFin_fw1_iss_ack`), so its reaction is the
      -- congestion record and the ECN-Echo cut at most, with no sample.
      have hss0 := hmatch0.snd_sync hft hiss_max
      have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have huna_eq : c'.send.una = ack := huna_syn hui
      have hsnd_new := hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at hsnd_new
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        exact hsnd_new.2.1.trans (by rw [huna_eq])
      have hsaNew : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
        refine hsnd_new.2.2.2.1.trans ?_
        rw [g_iss, huna_eq]
        exact decide_eq_true (by have := congrArg UScalar.val hui; omega)
      have hnest : established inc.agreed inc.proto = false := by
        unfold established; rw [hss0.2.2.2.1, hui]; simp
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := hready
      obtain ⟨-, -, -, hnf2, -, -⟩ :=
        peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
      obtain ⟨-, -, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
      let es2 : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
        TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
      have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
        simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
      have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
        simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hes2_react : ∀ e ∈ es2, ReactEntry e := by
        rw [hes2_eq]; exact burstEs_react hrs
      have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
        rw [hes2_eq]; exact burstEs_nortt (fun e he => by rw [hor] at he; cases he)
      have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      -- `rto_sync`: the ACK check ends the handshake's RTT state (`begin_data`) and observes
      -- the ACK's sample on that row, which the receive tail keeps
      obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) ∧
            TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨_step2, c2', hrun2, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack hlift ⟨hlo1, hhi1⟩ env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight'
        rw [hgo] at hrun2
        obtain ⟨-, hc2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun2)
        obtain ⟨xr, valid, cfg, began, obs, xnow, xkarn, xagr, xoff⟩ := syn hui hadv
        have e_rtt : c'.incarnation.rtt = c2.incarnation.rtt := htk.rtt
        rw [← hc2, ← e_rtt] at obs
        have htvx : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst xr = ok tv := by
          rw [TcpLayerTopHandshakeSynRecvGoRtt.tx_tsval_congr _ _ _ _ xnow xoff]; exact htv
        have hnative : optRtt =
            (TcpLayerTopCloseArriveAckSpec.ackRttSample xr sg.stamps ack tv).map
              fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
          rw [TcpLayerTopHandshakeSynRecvGoRtt.ackRttSample_congr sg.stamps ack tv xnow xkarn xagr]
          exact TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv
        rw [hes_split]
        refine And.imp id (fun h _ => h) ?_
        exact (TcpLayerTopHandshakeSynRecvGoRtt.establishing_ack_rto_sync
          (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
          hmatch0 hft hnest hestAfter hes2_react hes2_nortt began cfg obs htvx hnative
          (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
      -- `last_send_rto`: every last send's RTO is at most the RTO now (`lastSend_rto_le`)
      have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        rw [hes_split]
        have hlog : entries (procInc inc (.received x m ::
            (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log =
            entries inc.log ++ Entry.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2) := by
          rw [procInc_entries]
        dsimp only [Fld.holds]
        intro _ _ y t0 r0 _ hls
        rw [hlog] at hls ⊢
        exact TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _
          (TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
            htr0.1 hes2_react) y t0 r0 hls
      -- `urgent_sync` (RFC 9293 section 3.7.5): nothing of the stream was acknowledged before
      have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨-, hurg2, -, -, r_uact, -, -⟩ :=
          peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hhi1 hgo
        have hold_off : ackedStreamOffset inc.agreed inc.proto =
            c.send.una.val - (c.send.iss.val + 1) := by
          have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
            rw [hss0.2.2.2.1, hui]; exact decide_eq_false (Nat.lt_irrefl _)
          have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
            htr0.1 htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hsa0
          change ackedStreamOffset inc.agreed inc.proto = 0 at h0
          rw [h0]
          have := congrArg UScalar.val hui
          omega
        exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft
          hold_off env.una_le_max env.flight_le (Or.inr ⟨hui, hsaNew⟩) hadv hhi1 huna_rx hes g_iss
          (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
      -- `karn_sync` (RFC 6298 section 3): a marker the run clears with Timestamps off is
      -- covered by this ACK (`arrive_ack_with_karn_kept_syn`), so the run takes its sample, the
      -- first reaction entry; otherwise the marker and its history are the old row's
      -- (`advancing_ack_karn_received` on `arrive_ack_with_advancing_karn_spec`).
      have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨_step3, c3, hrun3, s_karn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack hlift ⟨hlo1, hhi1⟩ env.state env.cold
            env.send_buf env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight' hadv
        rw [hgo] at hrun3
        obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
        rw [← hc3] at s_karn
        by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
        · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
          have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept_syn _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) ack c.recv.next env.send_buf env.sacked
            env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hui hadv
            hhi1 hlift hpos hgo
          have hcov : c.karn.seq.val ≤ ack.val := by
            by_contra hlt
            have h1 : c'.karn.active = true := by
              rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
            rw [hcl.2.1] at h1; cases h1
          obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
          have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
            intro ev hev te hte
            have h1 := hrel.clock_inv.host_time_le ev hev te hte
            have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
              rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
            rw [hnow]; omega
          have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
            TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
              (by rw [hcs_nm]; simp)
          have hsent : c.karn.sent_at.val ≤ c.now.val := by
            rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
          have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps)
            hadv htv tv htv
          simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
            and_self, ↓reduceIte, Option.map_some] at hsome
          obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
          exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
            hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
            (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
        · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
            (bufLaw laws) (runsLaw laws) hmatch0 hft s_karn htk.karn (by rw [huna_eq])
            (Nat.le_of_lt hadv) g_max (by rw [g_agr])
            (fun h1 h2 => by
              cases h3 : c.karn.active
              · rfl
              · exact absurd ⟨h1, h2, h3⟩ hcl)
            hes
      exact ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩
    have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right hui
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hestL : established inc.agreed inc.proto = true := by
      unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
    obtain ⟨huna2, hurg2, -, -, r_uact, -, hobs⟩ :=
      peerFin_est_adv_ack_stage env (Or.inr hfw1) hlift hadv hhi1 hgo
    have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat ack.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
        huna_eq] at h1
      exact h1
    have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := hready
    -- Every entry of the old log is at or before now (the host clock).
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
      TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
        (by rw [hcs_nm]; simp)
    -- The reaction of an advancing ACK takes no sample: none, or the SACK entry's loss record.
    have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
      intro e he
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨-, -, hor⟩ := hpinE hadv hent
        rw [hor] at he
        unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
          at he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · rfl
        · rfl
        · split at he
          · simp at he; subst he; rfl
          · simp at he
      · obtain ⟨-, -, hor⟩ := hpin hadv hent
        rw [hor] at he; cases he
    let es2 : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
      TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
    have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
      simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
    have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
      simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
    have hes2_react : ∀ e ∈ es2, ReactEntry e := by
      rw [hes2_eq]; exact burstEs_react hrs
    have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
      rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
    obtain ⟨hrto', hrtoEst'⟩ : Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c)
        c' (procInc inc (Entry.received x m :: es)) ∧
          TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
      have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          c sg.stamps ack c'.rtt env.rtt_valid := by
        rw [htk.rtt]; exact (hobs hiu).2
      rw [hes_split]
      refine And.imp id (fun h _ => h) ?_
      exact (TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
        (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m) (t := x.t) (es2 := es2)
        hmatch0 hft hestL hestAfter hes2_react hes2_nortt observed htv
        (TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of hadv htv tv htv)
        (hNB.rtt_min_floor at_ c hslot).2 (hrec.1.rto_est_sync hft))
    have hstill : ∀ z, outstanding (sndState inc.agreed
        (procInc inc (Entry.received x m ::
          (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).proto) z = true →
        outstanding (sndState inc.agreed inc.proto) z = true := by
      intro z hz
      rw [proto_procInc] at hz
      have hws' : CwndOnly
          (proj (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2)) := by
        rw [← hes_split]; exact cwndOnly_proj hes
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws'] at hz
      have hss_r : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
            (sndState inc.agreed inc.proto).iss ∧
          (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
            (sndState inc.agreed inc.proto).nxt :=
        ⟨(TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.1,
         (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
            (by rw [hss0.1]; rfl)).2.2⟩
      unfold outstanding at hz ⊢
      obtain ⟨his, hin⟩ := Bool.and_eq_true_iff.mp hz
      rw [hss_r.1] at his
      rw [hss_r.2, huna_rx, hss0.2.2.1] at hin
      rw [hss0.2.1, hss0.2.2.1]
      exact Bool.and_eq_true_iff.mpr ⟨his, inRange32_shrinks_of_adv z hadv hhi1 env.flight_le hin⟩
    have hlast' : Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      rw [hes_split]
      exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_last_send_rto hestL hestAfter hes2_react
        hes2_nortt (hmatch0.last_send_rto hft hestL) hstill
    -- `urgent_sync` (RFC 9293 section 3.7.5) from the old log's acknowledged offset.
    have hurg' : Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
      obtain ⟨net0, hnet0_eq, -, htr0⟩ :=
        (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
      rw [hnet] at hnet0_eq; obtain rfl := Option.some.inj hnet0_eq
      have hsmb := hRows.send_max_le_buf at_ c hslot hft
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinpos,
        -, -, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
      have hts : textStart c = c.send.una.val := by unfold textStart; omega
      have hold_off : ackedStreamOffset inc.agreed inc.proto =
          c.send.una.val - (c.send.iss.val + 1) := by
        cases hf : c.send.fin with
        | Sent at' =>
          obtain ⟨hua, hmx⟩ := hflight at' hf
          exact TcpLayerTopCloseArriveClosingGoReplies.ackedStreamOffset_eq_of_finSent
            (bufLaw laws) (runsLaw laws) htr0 hmatch0 hft hf hiu hua ((hfinpos at' hf).1 hua) hmx
            env.flight_le
        | None =>
          have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            htr0 hmatch0 hft (Or.inl hf) env.iss_le_una env.una_le_max env.flight_le
            (by rw [hf] at hsmb; simpa using hsmb)
          rwa [hts] at h
        | Queued =>
          have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin (bufLaw laws) (runsLaw laws)
            htr0 hmatch0 hft (Or.inr hf) env.iss_le_una env.una_le_max env.flight_le
            (by rw [hf] at hsmb; simpa using hsmb)
          rwa [hts] at h
      exact TcpLayerTopDataGeneralGoAdvRow.advancing_ack_urgent_sync_of_offset hmatch0 hft hold_off
        env.una_le_max env.flight_le (Or.inl hiu) hadv hhi1 huna_rx hes g_iss
        (by rw [htk.send_cold]; exact hurg2) (by rw [htk.send_cold]; exact r_uact)
    -- `karn_sync` (RFC 6298 section 3), as on CLOSE-WAIT: a marker the run clears with
    -- Timestamps off is covered by this ACK (`arrive_ack_with_karn_kept` on FIN-WAIT-1), so the
    -- run takes its sample, the first reaction entry; otherwise the marker and its history are
    -- the old row's (`advancing_ack_karn_received`).
    have hkarn' : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
      by_cases hcl : c'.agreed.stamps = .Off ∧ c'.karn.active = false ∧ c.karn.active = true
      · have hoffc : c.agreed.stamps = .Off := by rw [← g_agr]; exact hcl.1
        have hflight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          have := env.flight_le
          rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
        have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack env.cold env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight' c2 (Or.inr (Or.inl hfw1)) hiu hadv hhi1
          hlift hgo
        have hcov : c.karn.seq.val ≤ ack.val := by
          by_contra hlt
          have h1 : c'.karn.active = true := by
            rw [htk.karn]; exact hkept hoffc hcl.2.2 (by omega)
          rw [hcl.2.1] at h1; cases h1
        obtain ⟨-, -, i, s0, n0, -, hent, hst0, -⟩ := (hmatch0.karn_sync hft).1 hcl.2.2
        have hsent : c.karn.sent_at.val ≤ c.now.val := by
          rw [← hst0]; exact htime _ (List.mem_of_getElem? hent)
        have hsome := TcpLayerTopDataGeneralGoRttInputs.w_rtt_native_of (stamps := sg.stamps) hadv htv tv htv
        simp only [TcpLayerTopCloseArriveAckSpec.ackRttSample, hoffc, hcl.2.2, hcov, hsent,
          and_self, ↓reduceIte, Option.map_some] at hsome
        obtain ⟨d, hd⟩ : ∃ d, optRtt = some d := ⟨_, hsome⟩
        exact TcpLayerTopDataGeneralGo.karn_cleared_by_rtt_reaction (bufLaw laws) (runsLaw laws)
          hcl.2.1 hes (j := 0) (t := x.t) (delay := d)
          (by rw [hes_split, hd]; simp [TcpLayerTopDataProcBurst.optEntry])
      · exact TcpLayerTopDataGeneralGo.advancing_ack_karn_received (l' := l ++ r_evs)
          (bufLaw laws) (runsLaw laws) hmatch0 hft (hobs hiu).1 htk.karn (by rw [huna_eq])
          (Nat.le_of_lt hadv) g_max (by rw [g_agr])
          (fun h1 h2 => by
            cases h3 : c.karn.active
            · rfl
            · exact absurd ⟨h1, h2, h3⟩ hcl)
          hes
    exact ⟨hrto', hlast', hkarn', hurg', hrtoEst'⟩
  have hrlku :
      Fld.rto_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.urgent_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      TcpLayerTopRowRecovery.RtoEst c' (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · exact hadv_rto hadv
    · -- an ACK that moves nothing: past our SYN, since at SND.UNA = ISS the arrival acknowledges it
      have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right fun hui => hadv (hadv_iss hui)
      have hestL : established inc.agreed inc.proto = true := by
        have hss0 := hmatch0.snd_sync hft hiss_max
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hs0 : samp = none := by unfold samp sampOf; simp [hadv]
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hx0 : x = openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none := by
        simp only [x, hs0]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := hready
      rw [hx0] at hestAfter ⊢
      exact peerFin_nonAdv_rto_last_karn_urgent (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
        (m := m) (bts := bts) hRows hslot hopen hmatch0 env hseg hack (Or.inl hfin) hgo htk hlift hadv
        hiss_max hestL hestAfter hes hes_nortt hrec.1.rto_est_sync
  obtain ⟨hts', hpr_off_eq⟩ := peerFin_bare_ts_and_probes (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hroom hseg hrst hsyn
    hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun htk hnow' hedge' (by omega)
    hnss' (arv.ce && ecnOn c) [] samp hes
  have hpr0 : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On => exact (hon_pr (hidle'.trans hid)).1
    | Off => rw [hpr_off_eq hid, hpr_off hid]
  have hclosing_of : c'.state ≠ .TimeWait → c'.state = .Closing := fun hntw =>
    hcl_tw.resolve_right hntw
  -- The zero-window probe answer out of TIME-WAIT (RFC 9293 section 3.8.6.1), as on CLOSE-WAIT
  -- (`proc_zwp`).
  have hzwp_open : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    intro hntw
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hft' : HasFourTuple c'.state := by
      rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      have := congrArg UScalar.val g_iss; omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := Nat.le_trans g_un g_nm
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
      dsimp only [Fld.holds] at hsnd ⊢
      intro h1 h2
      have h := hsnd h1 h2
      rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
        TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
    have hwnd := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw hiu' hum'
    exact TcpLayerTopDataGeneralGoProcAnswer.proc_zwp (bufLaw laws) (runsLaw laws) env.state
      env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl hgo hpa_eq (by rw [htk.send])
      (by rw [← htk.send]; exact hiu') hrec.2.1.probe_sync hft hwnd hntw
  have halive' : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) :=
    TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc (l := l) (nm := slotRecordId at_ c)
      hmatch0.alive_sync hft
      (cwndOnly_proj hes) rfl hack rfl
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_lh, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_lh)
      (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -⟩ :=
            (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft; exact o_kaf)
      hidle' hpr0 (fun hon => ⟨(hon_pr hon).2.1, (hon_pr hon).2.2⟩)
      hzwp_open
  have hmono_rn : c.recv.next.val ≤ c'.recv.next.val := by rw [hnext']; omega
  have hcap_rn : c'.recv.next.val ≤ c.recv.edge.val := by
    have : c.recv.next.val < c.recv.edge.val := hroom; rw [hnext']; omega
  have howed' : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact peerFin_bare_owed_sync hmatch0 env hft
        (fun h => by
          obtain ⟨-, -, o_un, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have := congrArg UScalar.val h; omega)
        rfl hverd hes hack_owed' hmono_rn hcap_rn hedge'
    · -- At SND.UNA = ISS the old log is synchronized (`phase_eq`) but not established, so it holds
      -- our FIN (`phase`), and a log with our FIN owes no <SYN,ACK> (`RowReads.synack_head`).
      have hnoSynAck : Reply.synAck ∉ owedReplies inc.agreed inc.proto := by
        intro hown
        have hnone := (hrec.2.1.synack_head hft (by rw [hfw1]; intro h0; cases h0) hown).1
        have hph : phase inc.agreed inc.proto = .synchronized := by
          rw [hmatch0.phase_eq]; simp only [rowPhase, hfw1]
        have hnest : established inc.agreed inc.proto = false := by
          have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
          unfold established; rw [hsa0, hui]; simp
        unfold phase at hph
        rw [hnest, hnone] at hph
        simp only [Bool.false_or, Option.isSome_none, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte] at hph
        split_ifs at hph
      intro _ r hr
      obtain ⟨-, -, -, howed⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed
        inc.proto x rfl hverd env.phase hmatch0.not_ended
      change r ∈ owedReplies inc.agreed (procInc inc (Entry.received x m :: es)).proto at hr
      rw [proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ (cwndOnly_proj hes),
        howed] at hr
      rcases hmatch0.owed_sync hft r hr with ⟨n, rfl, _, _, hle2⟩ | ⟨rfl, _⟩ | ⟨rfl, -⟩
      · refine Or.inl ⟨n, rfl, hack_owed',
          (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).1, ?_⟩
        rw [hedge']
        exact (TcpLayerTopInv.owedWindow_after_receive n hle2 hmono_rn hcap_rn).2
      · exact Or.inr (Or.inl ⟨rfl, hack_owed'⟩)
      · exact absurd hr hnoSynAck
  -- At CLOSING (our FIN unacknowledged, so the ACK stage keeps its row): `retrans_sync` and
  -- `retrans_timer_ge_lastSend` as on CLOSE-WAIT (`peerFin_closeWait_dup_procRowOk`): on an ACK
  -- of new data from the ACK stage (`advancing_ack_retrans_sync`, `advancing_ack_retrans_timer`);
  -- on an ACK of nothing new the same-ACK walk and the stage's kept-or-armed timer.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
      (by rw [hcs_nm]; simp)
  have hclose_rt : c'.state = .Closing →
      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
        (procInc inc (Entry.received x m :: es)) ∧
      Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
        (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    intro hcl
    have hss0 := hmatch0.snd_sync hft hiss_max
    have hnacked := hcl_nacked hcl ack hlift
    obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
    rw [hlift] at hlift0
    have hack_eq0 : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
    rw [hack_eq0] at hlo0 hhi0
    have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
      ⟨hlo0, hhi0⟩
    have hntw' : c'.state ≠ .TimeWait := by rw [hcl]; intro h; cases h
    have hft' : HasFourTuple c'.state := by rw [hcl]; trivial
    have hrt_c2 : c'.timers.retransmit = c2.timers.retransmit := (hntw_t hntw').1
    obtain ⟨-, hout_since⟩ := peerFin_bare_early_and_outstanding hRows hslot env
      (Or.inr (Or.inl hfw1)) hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd
      hchecks.1 hchecks.2 hgo hrun
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨huna2, -, r_rt, r_lt, -, r_probe, -⟩ :=
        peerFin_est_adv_ack_stage env (Or.inl hnacked) hlift hadv hhi0 hgo
      have huna_eq : c'.send.una = ack := by rw [htk.send, huna2]
      -- retransmission state
      have hret : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        by_cases hlt_m : ack.val < c.send.max.val
        · obtain ⟨hru, hrr1, hros⟩ := r_lt hlt_m
          have hmoved : ((sndState inc.agreed inc.proto).una !=
              (sndState inc.agreed (inc.proto ++ [.received x])).una) = true := by
            have h1 : acksNew inc.agreed inc.proto x = true := by
              rw [peerFin_go_acks_new (mem := mem) (laws := laws) env (by rw [hss0.1]; rfl) hseg
                hack hgo hlift]
              exact decide_eq_true hadv
            unfold acksNew at h1
            rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
            simp only [bne_iff_ne, ne_eq]
            intro heq; rw [heq] at h1; omega
          exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_sync hes hsnd hmoved
            (by rw [g_iss, huna_eq]; have := env.iss_le_una; omega)
            (by rw [g_max, huna_eq]; have := env.flight_le; omega)
            hntw' hack rfl
            (by rw [htk.retrans, hru]; rfl)
            (by rw [htk.retrans]; exact hrr1)
            (fun hon => by
              have hon0 : c.idle = .On := by rw [← hidle']; exact hon
              rw [hout_since, htk.retrans, hru]; exact hros hon0)
            (fun hw0 => by rw [htk.retrans]; exact r_probe (by rw [← htk.send]; exact hw0))
        · intro _ hlt; rw [huna_eq, g_max] at hlt; omega
      -- retransmission timer
      let es2 : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optCong (Entry.congestion x.t) ++
        TcpLayerTopDataProcBurst.optCwnd emitCwndRed x.t ++ rs
      have hes_split : es = TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2 := by
        simp [es, es2, burstEs, TcpLayerTopDataProcBurst.optEntry, List.append_assoc]
      have hes2_eq : es2 = burstEs x.t none none optCong emitCwndRed ++ rs := by
        simp [es2, burstEs, TcpLayerTopDataProcBurst.optEntry]
      have hes2_react : ∀ e ∈ es2, ReactEntry e := by
        rw [hes2_eq]; exact burstEs_react hrs
      have hrto' := (hadv_rto hadv).1
      have htimer_disj : c'.timers.retransmit = seq.FAR ∨
          (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
            c'.timers.retransmit.val ∨
          c'.send.una = c'.send.max := by
        rcases r_rt with h1 | h2 | hfull
        · exact Or.inl (hrt_c2.trans h1)
        · exact Or.inr (Or.inl (by
            rw [hrt_c2]; simpa [TcpLayerTopCloseSpec.connRtoU64, htk.rtt] using h2))
        · exact Or.inr (Or.inr (by rw [huna_eq, g_max, hfull]))
      refine ⟨hret, ?_⟩
      rcases hsa with hiu | _hui
      · -- past our SYN: the old log is established (`advancing_ack_retrans_timer`)
        have hestL : established inc.agreed inc.proto = true := by
          unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
        have hrs_nortt' : ∀ e ∈ rs, e.isRtt = false := by
          intro e he
          by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
          · obtain ⟨-, -, hor⟩ := hpinE hadv hent
            rw [hor] at he
            unfold TcpLayerTopDataGeneralGoAdvCongCc.entryReaction TcpLayerTopDataProcBurst.optCwnd
              at he
            simp only [List.mem_cons] at he
            rcases he with rfl | rfl | he
            · rfl
            · rfl
            · split at he
              · simp at he; subst he; rfl
              · simp at he
          · obtain ⟨-, -, hor⟩ := hpin hadv hent
            rw [hor] at he; cases he
        have hes2_nortt : ∀ e ∈ es2, e.isRtt = false := by
          rw [hes2_eq]; exact burstEs_nortt hrs_nortt'
        have hrto_le : (rtoAfter tcpEndpointConfig.rto
            (procInc inc (.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).agreed
            (entries (procInc inc (.received x m ::
              (TcpLayerTopDataProcBurst.optEntry optRtt (Entry.rtt x.t) ++ es2))).log)).rto
            ≤ (c'.rtt.rto.val : Rat) := by
          rw [← hes_split]; exact (hrto' hft').1
        have hlastRto : optRtt = none → c'.send.una.val < c'.send.max.val → ∀ t0 r0,
            lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
              (UInt32.ofNat c'.send.una.val) = some (t0, r0) →
            r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto := by
          intro _ hlt t0 r0 hls
          have hout0 : outstanding (sndState inc.agreed inc.proto)
              (UInt32.ofNat c'.send.una.val) = true := by
            unfold outstanding
            rw [hss0.2.1, hss0.2.2.1, huna_eq]
            rw [huna_eq, g_max] at hlt
            exact Bool.and_eq_true_iff.mpr ⟨by rw [hss0.1]; rfl,
              inRange32_of_lt_of_le hadv hlt env.flight_le⟩
          exact hmatch0.last_send_rto hft hestL _ t0 r0 hout0 hls
        rw [hes_split]
        exact TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_retrans_timer hestL hready
          hes2_react hes2_nortt htime hrto_le hlastRto htimer_disj
      · -- the ACK of our SYN (SND.UNA = ISS), as on CLOSING (`close_go_retrans_timer_synack`):
        -- SND.UNA's last send is an old send (`lastSend_time_keep`), at most now (`htime`), and its
        -- RTO is at most the RTO now (`lastSend_rto_le`), at most the row's (`rto_sync`).
        have hlog : entries (procInc inc (.received x m :: es)).log =
            entries inc.log ++ Entry.received x m :: es := by
          rw [procInc_entries]
        have hshape : ShapeOk (entries inc.log) := by
          obtain ⟨_, -, -, het0⟩ :=
            (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
          exact het0.1
        have hshape' : ShapeOk (entries (procInc inc (.received x m :: es)).log) := by
          rw [hlog, hes_split]
          exact TcpLayerTopCloseArriveClosingGoTiming.shapeOk_receive_react _ x m x.t optRtt es2
            hshape hes2_react
        have hnosent : ∀ e ∈ Entry.received x m :: es, ∀ x' n', e ≠ .sent x' n' := by
          intro e he x' n' heq
          subst heq
          rcases List.mem_cons.mp he with h0 | h0
          · cases h0
          · rcases hes _ h0 with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
              cases h'
        dsimp only [Fld.holds]
        intro _ running houts t0 r0 last
        have hr0 := TcpLayerTopCloseArriveClosingGoTiming.lastSend_rto_le _ _ hshape' _ t0 r0 last
        have hrr : r0 ≤ (c'.rtt.rto.val : Rat) := le_trans hr0 (hrto' hft').1
        rw [hlog] at last
        obtain ⟨_r1, h1⟩ :=
          TcpLayerTopCloseArriveClosingGoTiming.lastSend_time_keep _ _ _ _ t0 _ hnosent r0 last
        obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ h1
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        rcases htimer_disj with afar | deadline | full
        · exact absurd afar running
        · rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
            at deadline
          have hfar : seq.FAR.val = 18446744073709551615 := by
            simp [seq.FAR, core.num.U64.MAX, U64.rMax]
          have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
            simp [U64.max, U64.numBits]
          rw [hmax, hfar] at deadline
          have below : c'.timers.retransmit.val < 18446744073709551616 := by
            have := UScalar.hmax c'.timers.retransmit
            rw [UScalarTy.U64_numBits_eq] at this
            exact this
          have notFar : c'.timers.retransmit.val ≠ 18446744073709551615 := by
            intro hv
            apply running
            apply UScalar.eq_of_val_eq
            rw [hv, hfar]
          have restart : t0 + c'.rtt.rto.val ≤ c'.timers.retransmit.val := by omega
          have cast : ((t0 + c'.rtt.rto.val : Nat) : Rat) ≤ (c'.timers.retransmit.val : Rat) :=
            Nat.cast_le.mpr restart
          push_cast at cast
          linarith
        · rw [full] at houts
          exact absurd houts (Nat.lt_irrefl _)
    · -- an ACK that moves nothing: past our SYN, since at SND.UNA = ISS the arrival acknowledges it
      have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right fun hui => hadv (hadv_iss hui)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_nortt : ∀ e ∈ es, e.isRtt = false := by
        show ∀ e ∈ burstEs x.t optRtt none optCong emitCwndRed ++ rs, e.isRtt = false
        rw [hr0]; exact burstEs_nortt (hrs_nortt hadv)
      have k_una : c'.send.una = c.send.una := by
        obtain ⟨ack', step', c2', hstep', hlift', -, hin2'⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
            (runSackLen c decoded sg arv.ce) env.state env.cold env.send_buf env.sacked
            env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hfl
        rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
        rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
        obtain ⟨-, -, -, -, -, -, -, -, -, -, huna2, -⟩ := hin2' hrange
        rw [htk.send, huna2]; simp [hadv]
      -- retransmission state: the same-ACK walk
      have hret : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
          (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
        obtain ⟨w_zero, w_nz, -⟩ :=
          TcpLayerTopDataArriveQuietResidual.same_ack_retrans_walk (runsLaw laws) env.sacked
            (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) (Or.inr (Or.inl hfw1)) hgo hlift
            (Nat.le_of_not_lt hadv)
        have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
            (slotRecordId at_ c) c' (procInc inc [Entry.received x m]) := by
          dsimp only [Fld.holds] at hsnd ⊢
          intro h1 h2
          have h := hsnd h1 h2
          rwa [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
            TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes] at h
        have hiu' : c'.send.iss.val < c'.send.una.val := by rw [g_iss, k_una]; exact hiu
        have hum' : c'.send.una.val ≤ c'.send.max.val := by
          rw [k_una, g_max]; exact env.una_le_max
        have hss1 := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
        have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
          rw [proto_procInc inc x m []]; exact List.append_nil _
        have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
        rw [hp1, ha1] at hss1
        have hsa1 : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
          rw [hss1.2.2.2.1]; exact decide_eq_true hiu'
        have huna1 : (sndState inc.agreed (inc.proto ++ [.received x])).una =
            UInt32.ofNat c.send.una.val := by
          rw [hss1.2.1, k_una]
        have hzw1 : zeroWindowRegime inc.agreed (inc.proto ++ [.received x]) =
            decide (c'.send.window = 0#u64) := by
          have hadz := TcpLayerTopDataArriveQuietInputs.adoptedZero_of_snd_sync hsnd1 hft' hntw'
            hiu' hum'
          unfold zeroWindowRegime
          rw [hsa1, Bool.true_and, Bool.eq_iff_iff, decide_eq_true_eq]
          exact hadz
        exact TcpLayerTopDataArriveQuietResidual.same_ack_retrans_sync_row hmatch0 hft
          (by rw [hfw1]; intro h; cases h) env.iss_le_una env.una_le_max env.flight_le k_una g_max
          hidle' (hsa1.trans (decide_eq_true hiu).symm) huna1
          (by simpa only [decide_eq_true hiu, Bool.true_and] using hzw1) hack hsyn rfl rfl hes
          (fun _ hz => by
            rw [htk.retrans, hout_since]
            exact w_zero hiu (by rwa [htk.send] at hz))
          (fun h0 h1 => by
            rw [htk.retrans, hout_since]
            exact w_nz h0 (by rwa [htk.send] at h1))
          (fun early => (Nat.not_le_of_gt hiu early).elim)
      refine ⟨hret, ?_⟩
      -- retransmission timer: the stage's kept-or-armed timer
      obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, -, r_after⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg (runSack c decoded sg arv.ce)
          (runSackLen c decoded sg arv.ce) ack hlift hrange env.state env.cold
          env.send_buf env.sacked env.iss_lo
          (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hfl
      rw [hgo] at hrun3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
      have hc2r : c2 = r := (r_after.1 hnacked).2
      obtain ⟨-, -, -, ⟨hrt, -⟩, -⟩ := r_same hadv
      dsimp only [Fld.holds]
      intro _ running houts t0 r0 last
      have hlog : entries (procInc inc (.received x m :: es)).log =
          (entries inc.log ++ [Entry.received x m]) ++ es := by
        rw [procInc_entries]; simp
      have hag : (procInc inc (.received x m :: es)).agreed = inc.agreed := rfl
      rw [hlog, hag, TcpLayerTopDataGeneralGoAdvRtt.lastSend_append_react _ _ _ _ _ hes hes_nortt,
        TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt tcpEndpointConfig.rto inc.agreed
          (entries inc.log) (Entry.received x m) _ trivial
          (synRtoReinit_false_of_established _ hestL), k_una] at last
      rw [k_una] at houts
      have hk_max := congrArg UScalar.val g_max
      have hout_old : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat c.send.una.val) =
          true :=
        TcpLayerTopDataGeneralGoAdvRow.outstanding_of_nat _ c.send.una.val c.send.max.val
          c.send.una.val (by rw [hss0.1]; rfl) hss0.2.1 hss0.2.2.1 (Nat.le_refl _)
          (by omega) (Nat.lt_of_le_of_lt env.flight_le (by norm_num))
      have hr0' : r0 ≤ (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto :=
        hmatch0.last_send_rto hft hestL _ t0 r0 hout_old last
      have hrto_old := ((hmatch0.rto_sync hft).1)
      have hrt' : c'.timers.retransmit = r.timers.retransmit := by rw [hrt_c2, hc2r]
      rcases hrt with kept | armed
      · have hold : c.timers.retransmit ≠ seq.FAR := by
          rw [← kept, ← hrt']; exact running
        have h0 := hmatch0.retrans_timer_ge_lastSend hft hold (by omega) t0 r0 last
        rw [hrt', kept]
        exact h0
      · obtain ⟨e, he, het⟩ := TcpLayerTopDataGeneralGoAdvRtt.lastSend_time _ _ _ _ last
        have sentBy : t0 ≤ c.now.val := het ▸ htime e he
        have deadline :
            (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val
              = r.timers.retransmit.val := by rw [armed]
        rw [core.num.U64.saturating_add_val_eq, TcpLayerTopDataGeneralGo.connRtoU64_val_far]
          at deadline
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR, core.num.U64.MAX, U64.rMax]
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          simp [U64.max, U64.numBits]
        rw [hmax, hfar] at deadline
        have notFar : r.timers.retransmit.val ≠ 18446744073709551615 := by
          intro hv
          apply running
          rw [hrt']
          apply UScalar.eq_of_val_eq
          rw [hv, hfar]
        have restart : t0 + c.rtt.rto.val ≤ r.timers.retransmit.val := by omega
        have cast : ((t0 + c.rtt.rto.val : Nat) : Rat) ≤ (r.timers.retransmit.val : Rat) :=
          Nat.cast_le.mpr restart
        push_cast at cast
        rw [hrt']
        linarith [hr0', hrto_old]
  have hretrans' : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).1
    · have hum' := (hTW htw).2.2
      exact fun _ hlt => by rw [hum'] at hlt; omega
  have hrt_ge' : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs)
      (slotRecordId at_ c) c' (procInc inc (Entry.received x m :: es)) := by
    rcases hcl_tw with hcl | htw
    · exact (hclose_rt hcl).2
    · have hum' := (hTW htw).2.2
      exact fun _ _ hlt => by rw [hum'] at hlt; omega
  have hrecv' := peerFin_bare_recv_fields (l' := l ++ r_evs) (nm' := slotRecordId at_ c)
    (m := m) (es := es) hRows hslot hmatch0 env (Or.inr (Or.inl hfw1)) hfresh hnoKept hroom hseg
    hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun samp hready hirs' hedge' hes
  have hsamp_ok := (TcpLayerTopDataGeneralGoRttInputs.open_rtt_inputs hRows hslot hmatch0 env
    hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv).1 bts (arv.ce && ecnOn c) []
  -- At SND.UNA = ISS the old log is not established and holds no congestion record
  -- (`congestionNow_none_of_not_established`).
  have hcongNone : c.send.una = c.send.iss → congestionNow (entries inc.log) = none := by
    intro hui
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      have hsa0 := (hmatch0.snd_sync hft hiss_max).2.2.2.1
      unfold established; rw [hsa0, hui]; simp
    have h0 := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest (entries inc.log).length
    rwa [List.take_length] at h0
  -- `ecn_sync` (S3): read from the run on an advancing ACK, in and outside a SACK entry into recovery.
  have hecn' : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hadv : c.send.una.val < ack.val
    · have hft' : HasFourTuple c'.state := by
        rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
      have hrto0 : (rtoAfter tcpEndpointConfig.rto inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)).rto ≤ (c'.rtt.rto.val : Rat) :=
        ((hadv_rto hadv).1 hft').1
      rw [procInc_entries] at hrto0
      obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
      rw [hlift] at hlift0
      have hack_eq : ack0 = ack := (TcpLayerArrive.ok_inj hlift0).symm
      rw [hack_eq] at hlo0 hhi0
      obtain ⟨_, hst2, hrecv2, _, hun2, _, _, _, _⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo0, hhi0⟩ hgo
      have hc2open : c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
        cases hsf : c.send.fin with
        | Sent at' =>
          simp only [hfw1, hsf] at hst2
          by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
          · simp only [hcond, decide_true, ↓reduceIte] at hst2; exact Or.inr hst2
          · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2; exact Or.inl hst2
        | None | Queued => simp only [hfw1, hsf] at hst2; exact Or.inl hst2
      have hc2tw : c2.state ≠ .TimeWait := by
        rcases hc2open with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
      have huna_eq : c'.send.una = ack := by rw [htk.send, hun2]; simp [hadv]
      have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
          UInt32.ofNat ack.val := by
        have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
        rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
          huna_eq] at h1
        exact h1
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      by_cases hent : TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack
      · obtain ⟨hoc, hoe, hor⟩ := hpinE hadv hent
        have hes_eq : es = (TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            TcpLayerTopDataProcBurst.optEntry (exitCong c2) (Entry.congestion x.t)) ++
            (Entry.lossDetected x.t (UInt32.ofNat c'.send.una.val) ::
              Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
                c'.congestion.mss.val⟩ ::
              TcpLayerTopDataProcBurst.optCwnd
                (pinEntryRed c c2 sg) x.t) := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor]
          exact burstEs_exit_eq _ _ _ _ _
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_entry_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo hc2tw htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id fun hui => ⟨hcongNone hui, hready⟩) rfl hcex rfl
          hlift hadv huna_rx hrb.ecn_off_quiet hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
          (fun hF => by
            rcases hsa with hiu | hui
            · have hss0 := hmatch0.snd_sync hft hiss_max
              exact TcpLayerTopDataArriveQuietInputs.est_adv_saved_loss_flight hR hcs_nm hmatch0 hft
                (by unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl) hF
            · exact absurd hent.1 (peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift
                hpos hlo1 hhi1 hadv).2.2.2.1)
      · obtain ⟨hoc, hoe, hor⟩ := hpin hadv hent
        have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
            [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
              c'.congestion.mss.val⟩] ++
            TcpLayerTopDataProcBurst.optCwnd
              (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
          show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
          rw [hoc, hoe, hor, burstEs_some_eq]
        rw [hes_eq] at hrto0
        rw [hes_eq]
        exact peerFin_adv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
          (hfiniss := hrec.2.1.fin_past_iss)
          (hcv := by show c'.congestion.cwnd.val = _; rw [htk.congestion])
          (hfinmax := open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
          env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hgo (fun _ => hc2tw)
          htk.agreed htk.send htk.rtt
          (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
            (by rw [hrecv2]; exact env.next_lim) hfromtw2)
          (fun hntw => (hntw_t hntw).1) (hsa.imp id hcongNone) rfl hcex rfl hlift hadv huna_rx
          hrb.ecn_off_quiet hrb.ecn_may_mark hrto0 hent (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
    · -- an ACK of nothing new: the same-ACK walk, in and outside a SACK entry
      -- (`peerFin_nonAdv_ecn_sync`); SND.UNA stays past ISS
      obtain ⟨hoc, hoe⟩ :=
        (pin_facts (c := c) (c2 := c2) (c' := c') (ack := ack) (sg := sg) (t := c.now.val)).2.2.2 hadv
      have hr0 : optRtt = none := by unfold optRtt rttOf; simp [hadv]
      have hes_eq : es = pinReaction c c2 c' ack sg c.now.val := by
        show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
        rw [hr0, ← hocDef, ← hcrDef, hoc, hoe, ← hrsDef]
        simp [burstEs, TcpLayerTopDataProcBurst.optEntry]
      rw [hes_eq]
      have hiu : c.send.iss.val < c.send.una.val := hsa.resolve_right fun hui => hadv (hadv_iss hui)
      have hestL : established inc.agreed inc.proto = true := by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft hiss_max).2.2.2.1, decide_eq_true hiu]; rfl
      have k_una : c'.send.una = c.send.una := by rw [htk.send, hun2']; simp [hadv]
      obtain ⟨_, _, hrecv2, -⟩ :=
        open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
          (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo1, hhi1⟩ hgo
      have hfromtw2 : c2.reopen.from_tw = false := by rw [← htk.reopen]; exact hftw
      have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := now) (bts := bts)
        (arv := arv) (m := m) (sg := sg) hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
      have hcex : x.d.ceHonored =
          ((if sackUsed c decoded sg arv.ce then arv.ce else false) && ecnOn c) :=
        (TcpLayerTopDataArriveQuietInputs.ce_and_ecnOn_eq c
          (fun h0 => by split at h0 <;> first | exact h0 | exact absurd h0 Bool.false_ne_true)
          (fun hc hecn =>
            TcpLayerTopDataArriveQuietInputs.sackUsed_ce_back c decoded sg arv.ce hc hecn)).symm
      exact peerFin_nonAdv_ecn_sync (l' := l ++ r_evs) (nm' := slotRecordId at_ c) (x := x) (m := m)
        env hmatch0 (Or.inr (Or.inl hfw1)) hseg hsyn hfin hgo hlift hadv g_agr k_una g_max
        hfin'
        (htk.rtt.trans (peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hopen env hseg
          (Or.inl hfin) hgo hlift hadv).1)
        (peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) hfromtw2)
        (fun hntw => (hntw_t hntw).1) (fun htw => (hTW htw).1.retransmit) hiss_max hestL hready rfl
        hcex rfl
        (peerFin_nonAdv_una_kept (mem := mem) (laws := laws) env hmatch0 hft hiss_max hseg hack hgo
          hlift hadv _ _ _)
        hrb.ecn_off_quiet hrb.ecn_may_mark
        g_iss (by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1) hrec.2.1.fin_past_iss
        (open_fin_lt_max hR hRows hslot hcs_nm hmatch0 hrec.2.1.recv_fin_state env.state)
        hrec.2.1.fast_una_le htk.congestion
  -- `cong_sync`: past our SYN from `hleaf`; at SND.UNA = ISS the ACK of our SYN on an
  -- unestablished log (`synRecv_go_cong_sync`), which takes no SACK entry (`peerFin_fw1_iss_ack`).
  have hcong' : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r_evs) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)) := by
    rcases hsa with hiu | hui
    · exact hcongPast hiu
    have hadv := hadv_iss hui
    have hss0 := hmatch0.snd_sync hft hiss_max
    obtain ⟨-, hmss2, hdup2, hnf2, hprev2, hrecover2, -⟩ :=
      peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
    obtain ⟨hoc, hoe, hor⟩ := hpin hadv (fun hE => hnf2 hE.1)
    have hes_eq : es = TcpLayerTopDataGeneralGoAdvCong.headEs x.t optRtt none ++
        [Entry.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩] ++
        TcpLayerTopDataProcBurst.optCwnd
          (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) x.t := by
      show burstEs x.t optRtt none optCong emitCwndRed ++ rs = _
      rw [hoc, hoe, hor, burstEs_some_eq]
    have hcongR := (hrec.2.1.fw1_syn_cong (Or.inl hfw1) hui).1
    have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨net0, -, -, htr0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
    have hnest : established inc.agreed inc.proto = false := by
      unfold established; rw [hss0.2.2.2.1, hui]; simp
    have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
      TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
        htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest
    have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment
      htr0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest hmatch0.no_pending_obl
    have hft' : HasFourTuple c'.state := by rcases hcl_tw with h0 | h0 <;> rw [h0] <;> trivial
    have huna_rx : (sndState inc.agreed (inc.proto ++ [.received x])).una =
        UInt32.ofNat c'.send.una.val := by
      have h1 := (hsnd hft' (by rw [g_iss, g_max]; exact hiss_max)).2.1
      rw [proto_procInc, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes)]
        at h1
      exact h1
    have hnew : acksNew inc.agreed inc.proto x = true := by
      rw [peerFin_go_acks_new (mem := mem) (laws := laws) (bts := bts) env
        (by rw [hss0.1]; rfl) hseg hack hgo hlift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
      rw [g_lastw]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    rw [hes_eq]
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync hmatch0 hrec.1 hft
      (by rw [hfw1]; intro h0; cases h0) hcongR.mss_eq hcongR.prev_loss_zero noLoss noCong hui
      (by have := env.flight_le; omega) rfl hack hnew huna_rx
      (by rw [huna_syn hui]; exact hadv) (Nat.le_trans g_un g_nm) g_max g_agr g_ends
      (by rw [htk.congestion]; exact hmss2) (by rw [htk.congestion]; exact hdup2)
      (by rw [htk.congestion]; exact hnf2)
      (by rw [htk.send_cold, hprev2, hcongR.prev_loss_zero])
      (fun _ => by rw [htk.congestion]; exact hrecover2) g_has hlastw
  -- an active epoch after the ACK of our SYN means TIME-WAIT: an ACK at most ISS + 1 keeps the
  -- epoch of a row whose SYN is unacknowledged (inactive, `rowCubicSync`), one at ISS + 2
  -- acknowledges our FIN at ISS + 1, which CLOSING excludes (`hcl_nacked`)
  have hsynEpoch : c.send.una = c.send.iss → c'.cc.cubic.epoch_active = true →
      c'.state = .TimeWait := by
    intro hui active
    rcases hcl_tw with hcl | htw
    · exfalso
      have hadv := hadv_iss hui
      have huiv : c.send.una.val = c.send.iss.val := congrArg UScalar.val hui
      by_cases hai : ack.val ≤ c.send.iss.val + 1
      · obtain ⟨-, -, -, -, -, -, epoch, -⟩ :=
          peerFin_fw1_iss_ack hRows hslot hmatch0 hrec env hfw1 hui hgo hlift hpos hlo1 hhi1 hadv
        have c2Active : c2.cc.cubic.epoch_active = true := by rwa [htk.cc] at active
        have sync := hmatch0.cubic_sync (by rw [hfw1]; trivial) (by rw [hfw1]; exact nofun)
          (epoch hai c2Active)
        have := sync.2.2.2.1
        omega
      · have hmax2 := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hmatch0 hfw1 hui
        have nacked := hcl_nacked hcl ack hlift
        cases hf : c.send.fin with
        | Sent at' =>
          rw [hf] at nacked
          have hat := (hflight at' hf).2
          simp only [hadv, ↓reduceIte] at nacked
          have hgt : ack.val > at'.val := by omega
          simp [hgt] at nacked
        | None =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
        | Queued =>
          have hmb := hRows.send_max_le_buf at_ c hslot (by rw [hfw1]; trivial)
          have hlenv : c.send_buffer.len.val = 0 := by
            have h0 := congrArg UScalar.val
              (hmatch0.syn_unacked_no_text (by rw [hfw1]; trivial) hui hfw1)
            have hz : (0#usize : Usize).val = 0 := rfl
            omega
          unfold textStart at hmb
          simp only [hf] at hmb
          omega
    · exact htw
  have hmatch' := peerFin_rowMatchesInc (r := r_evs) hrel hR hRows hslot hopen hcs_nm hmatch0 env
    hnow hrecv hseg hdisc hnet hloc hdst hsrc hret hrst hsyn hack (Or.inl hverd) hactOk hgo htk
    arv.ce (fun h0 => h0) (fun h0 _ _ => h0) samp hsamp_ok
    hrq (peerFin_crossingAckCompatible (mem := mem) (laws := laws) hRows hslot hopen hmatch0 env offers
      (fun hfw1' hu =>
        TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hfw1' hu))
    (fun _ h => by cases h)
    (fun _ _ uOff hu _ _ => by rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto _ hurg] at hu; cases hu)
    hreact_full hrs hstep hst'3 hrfin' hnow' hfin' g_iss g_max g_uge g_agr g_ends g_set g_has g_lastw
    hnag' hop' htos' hhop' hkam' hutm' (by rw [hunack']; exact ⟨Nat.le_refl _, Nat.le_succ _⟩)
    (fun hntw => Or.inl (hntw_t hntw).2.1) (fun htw => (hTW htw).1.retransmit) (fun htw => (hTW htw).1.ack)
    htw_kao' (fun htw => (hTW htw).2.2) hcl_fin
    (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)
    hsnd hst_sync hrecv' hts'
    ⟨hcong', hecn', howed', hrlku.2.2.2.1, halive', hretrans', hrlku.1, hrt_ge', hrlku.2.1, hrlku.2.2.1⟩
    (by
      intro hiu' hact _
      rw [← hrsDef, ← hocDef]
      exact pin_single (fun hA hE => by
        have h0 := peerFin_adv_entry_epoch hR hcs_nm hmatch0 env (open_data_state6 hopen) hiu' hgo hlift hA hE
        rw [← htk.cc, hact] at h0
        cases h0))
    hsynEpoch
  obtain ⟨hearly_rows, _⟩ := peerFin_bare_early_and_outstanding hRows hslot env (Or.inr (Or.inl hfw1))
    hfresh hroom hseg hrst hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
  have hearly_cap : config.runs.val ≤ ((runsLaw laws).view c'.early.rows).length := by
    have w_rc := (hRows.slot_wf at_ c hslot).2.2.2.2.1
    rw [hearly_rows]; exact w_rc
  have hearly_runs : TcpLayerSackInv.RunsInv (runsLaw laws) c'.early c'.recv.next.val
      (min c'.recv.edge.val
        (c'.recv.next.val +
          (((bufLaw laws).view c'.recv_buffer.storage).length - c'.recv_buffer.len.val))) :=
    ⟨by rw [hearly0]; exact Nat.zero_le _,
      by simp [TcpLayerSackInv.boardOf, hearly0, TcpProtoSpec.SackRecovery.Apart],
      fun _ hx => by simp [TcpLayerSackInv.boardOf, hearly0] at hx⟩
  have htw_ex : c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro htw
    have htw_cw : TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopCloseArriveClosingGoTimers.twAnchor_cwnd inc.agreed (inc.proto ++ [.received x])
        (proj es) (cwndOnly_proj hes)
    have hagr_inc' : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
    rw [hagr_inc', proto_procInc, htw_cw]
    exact (hTW htw).2.1
  refine ⟨?_, hrlku.2.2.2.2⟩
  exact peerFin_procRowOk_of_match hR hRows hNB hslot hopen hcs_nm hmatch0 env hgo htk hrs hgen
    hst'3 hack_owed' howes' hcms' (by rw [hrep']) (peerFin_ring_of_eq hRows hslot hopen
      (hbuf_k.trans (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg _ _ hgo).1)
      hedge' (by omega))
    hearly_cap hearly_runs hirs' hedge' (by omega)
    (by have : c.recv.next.val < c.recv.edge.val := hroom; omega)
    had_eq hch_eq hsum_eq hlen_eq hfin_flight
    (fun _ => ⟨(fun h0 => by rcases h0 with h0 | h0 <;> rcases hcl_tw with h1 | h1 <;>
        rw [h1] at h0 <;> cases h0),
      (fun hui' => by exfalso; have := congrArg UScalar.val hui'; have := congrArg UScalar.val g_iss; omega)⟩)
    hrto_fl hpers_fl hpers_w htw_ex
    (fun hntw => ⟨(hntw_t hntw).2.2.2.1, (hntw_t hntw).2.2.2.2⟩) hut_v hidle_pos hidle_ex hwake_eq
    hftw hkam_wf hutm_wf hidle_iff hrlo hrhi hkaf hus hos hlh hps hmatch'
    (peerFin_ecn_hold_clock hRows hslot hopen env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le hnow' hrhi
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))
    (peerFin_retransmit_armed hRows hDue hslot hopen hcs_nm hmatch0 env hgo htk
      (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) hclk hnow_le howes'
      (fun _ => by
        obtain ⟨ack0, hlift0, hlo0, hhi0⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
        obtain ⟨_, _, hrecv2, -⟩ :=
          open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot)
            (hRows.cold_mask_sound _ _ hslot) hlift0 ⟨hlo0, hhi0⟩ hgo
        have htail := peerFin_tail_ecn env hseg hrst hsyn hack hverd hchecks.1 hchecks.2 hgo hrun
          (by rw [hrecv2]; exact env.next_lim) (by rw [← htk.reopen]; exact hftw)
        rw [htail]
        exact (TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe_cwr c2 sg _).2.2.1)
      (fun hntw => (hntw_t hntw).1))

end PerSlice

#print axioms peerFin_iss_lt_max_of_ready

#print axioms peerFin_finWait1_bare_state_sync

#print axioms peerFin_finWait1_procRowOk

end TcpLayerTopCloseArrivePeerFinResidual
