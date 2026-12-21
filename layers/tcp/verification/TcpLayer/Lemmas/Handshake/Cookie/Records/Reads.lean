import TcpLayer.Lemmas.Handshake.Cookie.Records.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Main
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Rest
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoEcnSync
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.Row.Iw.Ack
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced

/-!
# The final row's reads after a seated cookie confirmation

RFC 4987 section 3.6, RFC 9293 section 3.10.7.4: the seated row
`c = cookieSynAckSent seatedRow sent` takes the confirming <ACK> on the
SYN-RECEIVED go path to the final row `c'`, against the record's new log
`openInc ..` (the seated log `seatInc ..`, the <ACK> `y` and its reaction
entries `es`).

`seated_final_rowReads` is the row reads of `c'` against `openInc ..`, as the
SYN-RECEIVED producer (`TcpLayerTopRowsInvPlusArriveSynRecvGoReads.goRowReads`)
proves them for an ordinary SYN-RECEIVED row: the go path keeps what the reads
read (`GoKeeps`, `synRecv_go_tail_rows`, `synRecv_go_ecn_native`,
`synRecv_go_cong_native`, `synRecv_go_floor`), SND.UNA moves past the ISS to
SND.MAX = ISS + 1, and the clauses read of the old row are the seated row's
own (part (a): `seated_ka_off_probes`, `seated_probe_sync`,
`seated_challenge_sync`, `seated_synack_head`, `seated_cwnd_le_largest`,
`seated_cwnd_floor`, `seated_mss_pos`, `seated_shift_off`). The seated row
meets those, though not `RowReads` as a whole (`seated_not_rowReads_of_owed`:
its owed ACK has no owed reply on the log, and no retransmission timer is
armed for its <SYN,ACK>); the final row meets every clause.

Native check (`cookie_seat_fact.rs`, 210,698 seated
confirmations): no keep-alive counted, no ECN-Echo owed, the challenge window
at or below the clock with count 0, no probe seen, SMSS positive and at most
cwnd, the probe clock off on every final row with a zero window (52,803).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The final row's reads** (see the module comment). -/
theorem seated_final_rowReads
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    {ym : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    TcpLayerTopRowReads.RowReads deviceMtu c' (openInc inc p a r rm s sm y ym es) := by
  obtain ⟨c2, g⟩ := seated_go run op bits hbytes hrun
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hcdef
  set incB := seatInc inc p a r rm s sm with hincB
  set inc' := openInc inc p a r rm s sm y ym es with hinc'
  have k := g.keep
  have f := g.facts
  obtain ⟨-, hu1, hmax', hiss', hmx⟩ := g.una_max
  have hui : c.send.una.val = c.send.iss.val := congrArg UScalar.val f.una
  have hag : inc'.agreed = incB.agreed := rfl
  have hlog : entries inc'.log = entries incB.log ++ (Entry.received y ym :: es) :=
    TcpLayerTopDataGeneralGoLog.procInc_entries incB (.received y ym :: es)
  have hproto : inc'.proto = incB.proto ++ [.received y] ++ proj es := by
    show proj (entries inc'.log) = proj (entries incB.log) ++ _ ++ _
    rw [hlog, TcpLayerTopDataRfc.proj_append, List.append_assoc]
    rfl
  have hps : (peerSyn incB.proto).isSome = true := by
    rw [op.proto, TcpLayerCookieTrace.peerSyn_rs op.shape]; rfl
  have hidle : c'.send.max.val ≤ c'.send.una.val := by
    rw [hmax']; omega
  have hpast : c'.send.una ≠ c'.send.iss := by
    intro e
    have := congrArg UScalar.val e
    rw [hiss'] at this
    omega
  have hfinNS : ∀ at' : U64, c'.send.fin ≠ conn.Fin.Sent at' := by
    intro at' e
    rw [k.fin] at e
    rcases g.recv.hfin0 with h | h <;> rw [h] at e <;> cases e
  have hstates : c'.state ∈ [.Established, .FinWait1, .CloseWait, .Closing] := by
    rcases k.live_state with e | e | e | e | e <;> rw [e] <;> simp
    obtain ⟨at', h⟩ := k.fw2_sent e
    exact absurd h (by rcases g.recv.hfin0 with h' | h' <;> rw [h'] <;> intro c <;> cases c)
  have hftE : HasFourTuple c.state := by rw [show c.state = .SynReceived from g.state]; trivial
  have hntwE : c.state ≠ .TimeWait := by
    rw [show c.state = .SynReceived from g.state]; intro e; cases e
  have hnssE : c.state ≠ .SynSent := by
    rw [show c.state = .SynReceived from g.state]; intro e; cases e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hch, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpa, -,
    hidleOff, hidleOn, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_tail_rows g.state g.wf g.recv.hlo g.recv.hwnd
      g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst g.syn g.ack (fun _ => g.recv.hfin0)
      g.goVerdict g.recv.hrfin g.recv.hnoKept hbytes g.go hrun
  have ecnN := TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_ecn_native g.state g.wf g.recv.hlo
    g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst g.syn g.ack
    (fun _ => g.recv.hfin0) g.goVerdict g.recv.hrfin g.recv.hnoKept hbytes g.go hrun
  have notFast : c.congestion.recovery ≠ .Fast := by rw [f.recovery]; intro h; cases h
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native g.state g.wf g.recv.hlo
    g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst g.syn g.ack g.goVerdict
    g.recv.hrfin g.recv.hnoKept hbytes g.go hrun notFast f.prevLoss f.una (Nat.le_of_eq f.max)
  have gk : TcpLayerTopOpenGoReads.GoKeeps c c' :=
    { probes_on := fun h => (hidleOn h).1
      probes_off := hidleOff
      challenge := hch
      now := k.now
      agreed := k.agreed
      iss := k.iss
      una_le := Nat.le_of_lt k.una_gt
      probe_seen := k.probe_seen
      answered := hpa
      ece := fun h => by
        rw [ecnN.1] at h
        cases hon : c.agreed.ecn with
        | On => exact Or.inr rfl
        | Off =>
          left
          simp only [TcpLayerTopDataGeneralGoTextRecv.ecnOn, TcpLayerTopDataGeneralGo.ecnB, hon,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
          exact h }
  have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  refine TcpLayerTopRowReads.RowReads.of_states _ hstates ?_
  states_rest
  case ka_off_probes =>
    intro _ hka
    have hka' : c.keep_alive_ms = seq.FAR := k.keep_alive_ms.symm.trans hka
    cases hid : c.idle with
    | On => exact gk.probes_on hid
    | Off => exact (gk.probes_off hid).trans (seated_ka_off_probes run hftE hka')
  case ecn_off_quiet =>
    intro _ off
    rw [gk.agreed] at off
    cases h : c'.ecn.ece_owed with
    | false => rfl
    | true =>
      rcases gk.ece h with e | e
      · have h0 := seated_ecn_off_quiet run hftE off
        rw [e] at h0
        cases h0
      · rw [e] at off
        cases off
  case challenge_sync =>
    intro _
    obtain ⟨hw, hcount⟩ := seated_challenge_sync run hftE
    refine ⟨by rw [gk.challenge, gk.now]; exact hw, fun rb key => ?_⟩
    rw [gk.challenge, hag, hlog]
    exact Nat.le_trans (hcount rb key)
      (TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _)
  case probe_sync =>
    intro _
    have h : (c.retrans.probe_seen = true ↔ TcpLayerTopRowReads.effProbeAny incB.agreed incB.proto = true) ∧
        (c.probe_answered = conn.Answered.Yes → c.retrans.probe_seen = true) :=
      seated_probe_sync run op.toSeating hftE
    have eff : TcpLayerTopRowReads.effProbeAny inc'.agreed inc'.proto = TcpLayerTopRowReads.effProbeAny incB.agreed incB.proto := by
      rw [hag, hproto]
      exact TcpLayerTopOpenGoReads.eff_received_cwnd hcw
    show (c'.retrans.probe_seen = true ↔ TcpLayerTopRowReads.effProbeAny inc'.agreed inc'.proto = true) ∧
      (c'.probe_answered = conn.Answered.Yes → c'.retrans.probe_seen = true)
    rw [gk.probe_seen, eff]
    refine ⟨h.1, fun ya => ?_⟩
    rcases gk.answered with e | ⟨-, seen⟩
    · rw [e] at ya; exact h.2 ya
    · exact seen
  case rto_armed => exact TcpLayerTopRowReads.rtoArmed_of_idle hidle
  case fin_past_iss => exact TcpLayerTopRowReads.finPastIss_of_not_sent hfinNS
  case fast_una_le => exact TcpLayerTopRowReads.fastUnaLe_of_not_fast cg.not_fast
  case cwnd_le_largest =>
    intro _
    obtain ⟨h1, h2⟩ := seated_cwnd_le_largest run hftE
    exact ⟨Nat.le_trans cg.cwnd_le h1, Nat.le_trans cg.ssthresh_le h2⟩
  case cwnd_floor =>
    intro _
    obtain ⟨fss, fcw, -⟩ := seated_cwnd_floor run hftE
    have hcw' : c.congestion.mss.val ≤ c.congestion.cwnd.val := fcw (Or.inl notFast)
    obtain ⟨m', cw', ss'⟩ := TcpLayerTopRowIwAck.synRecv_go_floor g.state g.wf g.recv.hlo
      g.recv.hwnd g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst g.syn g.ack g.goVerdict
      g.recv.hrfin g.recv.hnoKept hbytes g.go hrun notFast f.prevLoss f.una (Nat.le_of_eq f.max)
      hcw' fss
    have hpa' : c'.retrans.probe_at = seq.FAR := by rw [k.probe_at]; exact f.probeAt
    refine ⟨?_, fun _ => ?_, Or.inl hpa'⟩
    · rw [m']; exact ss'
    · rw [m']; exact cw'
  case mss_pos =>
    intro _
    rw [cg.mss]
    exact seated_mss_pos run hftE
  case fast_recover_lt_ru => exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast cg.not_fast
  case timer_resend_cursor =>
    exact TcpLayerTopRowReads.timeoutResendCursor_of_not_timeout
      (by rw [cg.recovery_none]; intro h; cases h)
  case ecn_may_mark =>
    intro _ _ _ on
    rw [k.agreed, f.ecn] at on
    cases on
  case shift_off =>
    intro _ _ off
    rw [k.agreed] at off ⊢
    exact seated_shift_off run hftE hnssE off
  case fin_ack_owed =>
    intro _ _ fin _
    exact k.fin_ack fin
  case syn_unseen =>
    intro _
    refine TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una ?_
    rw [hiss']
    omega
  case synack_head =>
    intro _ _
    unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [hag, hproto]
    exact TcpLayerTopRowSynUnacked.head_append_cwnd hcw
      (TcpLayerTopRowSynUnacked.head_snoc_received_synced hps
        (fun answered => by rw [op.ackTaken] at answered; cases answered)
        (seated_synack_head op.toSeating hftE hntwE))
  case closing_no_text => exact fun _ hu => absurd hu hpast
  case first_syn_ack =>
    intro _
    refine ⟨fun _ hu => absurd hu hpast, fun _ => ⟨fun e => ?_, fun _ hu => absurd hu hpast⟩⟩
    rw [e] at hstates
    simp at hstates
  case closing_tw_early =>
    rintro (closing | tw)
    · exact k.closing_early closing
    · rw [tw] at hstates
      simp at hstates
  case synack_ack => exact TcpLayerTopRowReads.synAckAck_of_acked hpast
  case fw1_syn_cong => exact TcpLayerTopRowReads.fw1SynCong_of_past hpast
  case recv_fin_state =>
    refine ⟨fun st => k.recv_fin.mpr (Or.inl st), fun st => ?_⟩
    cases hf : c'.recv.fin with
    | false => rfl
    | true =>
      rcases k.recv_fin.mp hf with e | e <;> rw [e] at st <;> cases st
  case iss_guard => exact TcpLayerTopRowReads.issGuard_of_past hpast

#print axioms seated_final_rowReads

end TcpLayerCookieRecords
