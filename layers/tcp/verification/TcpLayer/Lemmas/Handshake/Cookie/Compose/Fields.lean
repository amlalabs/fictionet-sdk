import TcpLayer.Lemmas.Handshake.Cookie.Compose.Hyps
import TcpLayer.Lemmas.Handshake.Cookie.Final.GoReact
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Classify
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.LogPremises
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Timers
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Rest
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Proto
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Open.SynRecvGoOpenFields
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps

/-!
# The final row's open fields after a seated cookie confirmation

RFC 4987 §3.6 with RFC 9293 §3.10.7.4: the seated SYN-RECEIVED row `c` takes
the confirming <ACK> `y` on the go path to the final row `c'`. Its open
fields against the final log (`SynRecvGoOpenFields`: owed replies, RTO,
congestion, Cubic and ECN state) are the SYN-RECEIVED go step's
(`synRecv_go_open_fields`), which reads of the seated row only its match but
`karn_sync` (`seated_butKarn`), four of its row reads and the recovery
point. On the seated row:

* nothing is owed on the seated log (`owedReplies_rs`), so no owed <SYN,ACK>
  needs an ACK;
* the seated log has no timer expiry, so no RTO recovery point
  (`rtoRecoveryPoint_noTimer`);
* the <ACK> acknowledges our SYN: SND.UNA moves from ISS to SEG.ACK
  (`sndState_rsy_una`), which is the final row's SND.UNA, ISS + 1;
* the accepted row's estimator is empty and the seated log has no sample
  (`seated_contained`);
* no RTT sample (Karn off, no Timestamps), no CE honored (no ECN), and the
  ACK owed stays owed (`synRecv_go_ack_armed`).

`seatFieldsHyp` discharges `SeatFieldsHyp`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieCompose

/-- A log with no timer expiry has no RTO recovery point. -/
theorem rtoRecoveryPoint_noTimer {M : Type} (a : Agreed) {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ∀ t, e ≠ .timerExpired t) : rtoRecoveryPoint a tr = none := by
  unfold rtoRecoveryPoint
  have key : ∀ (ps : List (List (Entry M) × Entry M)), (∀ pe ∈ ps, pe.2 ∈ tr) →
      ps.foldl (fun acc pe => match pe.2 with
        | .timerExpired _ =>
          if (earliestOutstanding a (proj pe.1)).isSome then
            let nxt := (sndState a (proj pe.1)).nxt
            match acc with
            | none => some nxt
            | some rp => some (if lt32 rp nxt then nxt else rp)
          else acc
        | .received x _ =>
          match acc with
          | none => none
          | some rp =>
            let afterUna := (sndState a (proj (pe.1 ++ [pe.2]))).una
            if acksNew a (proj pe.1) x && le32 rp afterUna then none else acc
        | _ => acc) none = none := by
    intro ps
    induction ps with
    | nil => intro _; rfl
    | cons pe ps ih =>
      intro hmem
      rw [List.foldl_cons]
      have hin := hmem pe List.mem_cons_self
      have step : (match pe.2 with
          | .timerExpired _ =>
            if (earliestOutstanding a (proj pe.1)).isSome then
              let nxt := (sndState a (proj pe.1)).nxt
              match (none : Option UInt32) with
              | none => some nxt
              | some rp => some (if lt32 rp nxt then nxt else rp)
            else none
          | .received x _ =>
            match (none : Option UInt32) with
            | none => none
            | some rp =>
              let afterUna := (sndState a (proj (pe.1 ++ [pe.2]))).una
              if acksNew a (proj pe.1) x && le32 rp afterUna then none else none
          | _ => none) = (none : Option UInt32) := by
        cases he : pe.2 with
        | timerExpired t => exact absurd he (h _ hin t)
        | _ => rfl
      rw [step]
      exact ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
  exact key _ (fun pe hpe => TcpLayerCookieTrace.prefixes_mem hpe)

/-- The <ACK> acknowledges our SYN: SND.UNA after it is SEG.ACK. -/
theorem sndState_rsy_una {r : Rx} {s : Tx} {y : Rx} (a : Agreed) (sh : TcpLayerCookieTrace.Shape r s y) (yt : y.d.action = .process) :
    (sndState a [.received r, .sent s, .received y]).una = y.seg.header.ack := by
  rw [show [Event.received r, .sent s, .received y] = [.received r, .sent s] ++ [.received y] from rfl,
    TcpLayerCookieTrace.sndState_snoc']
  obtain ⟨hiss, huna, hnxt, hsa⟩ := TcpLayerCookieTrace.sndState_rs a sh
  have hk : s.seg.header.seq + 1 = y.seg.header.ack := by rw [sh.s_seq]; simp
  unfold sndStep
  simp only [yt, sh.y_ack, hiss, beq_self_eq_true, Bool.true_and, Option.isSome_some, ↓reduceIte]
  rw [huna, hnxt, hk, sh.s_seq, TcpLayerCookieTrace.lt32_pred, TcpLayerCookieTrace.le32_self']
  simp

/-- **The final row's open fields.** -/
theorem seatFieldsHyp : SeatFieldsHyp := by
  intro M Bf Rn Rw Ow mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted free
    seatedRow sent nm inc net tag localMss p a r rm s sm y bytes sack sackLen ce reply c' ym ctx htr
  obtain ⟨run, op, named, localPort, ack, -⟩ := ctx
  set c := TcpEffect.cookieSynAckSent seatedRow sent eff with hc
  have sh := op.shape
  obtain ⟨st0, -, -, -, -, now0, -, -, -, -, hiss0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss
      run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  have recv := seated_receive run
  have timers := seated_timers run
  have logs := seated_log run op.toSeating (l' := l) (nm' := nm)
  have env := seated_synRecvEnv run op.toSeating
  have f := run.seatedFacts
  have hproto := op.proto
  have hm := TcpLayerCookieFinal.seated_butKarn run op localPort
  obtain ⟨-, hverd, ⟨hrst, hsyn, hackf⟩, -, -, -, -, -, c2, -, -, -, -, -, -, -, -, -, -, hgo, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      ack.bits op.ackSeg sack sackLen
  obtain ⟨start0, -, -, hseat⟩ := run.closed
  -- SND.UNA after the <ACK>
  have kk := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep st0 wf recv.hlo recv.hwnd recv.hruns
    recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hackf (fun _ => recv.hfin0) hverd recv.hrfin recv.hnoKept
    ack.fit hgo ack.run
  obtain ⟨-, hu1, -⟩ := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_una_max kk recv.hui
    timers.hsynmax
  have hsnd := sndState_rsy_una a sh op.ackTaken
  have huna' : (sndState (seatInc inc p a r rm s sm).agreed
      ((seatInc inc p a r rm s sm).proto ++ [.received y])).una = UInt32.ofNat c'.send.una.val := by
    show (sndState a ((seatInc inc p a r rm s sm).proto ++ [.received y])).una = _
    rw [hproto]
    show (sndState a [.received r, .sent s, .received y]).una = _
    rw [hsnd, op.ackSeg.ack]
    apply UInt32.toNat_inj.mp
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hak : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    have hiss : c.send.iss.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 := hiss0
    simp only [UInt32.toNat_ofNat']
    rw [hu1, hiss, hcyc]
    omega
  have hnew : acksNew (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto y = true := by
    show acksNew a (seatInc inc p a r rm s sm).proto y = true
    rw [hproto]
    unfold acksNew
    rw [show [Event.received r, .sent s] ++ [.received y] = [.received r, .sent s, .received y] from rfl,
      hsnd, (TcpLayerCookieTrace.sndState_rs a sh).2.1, sh.s_seq]
    exact TcpLayerCookieTrace.lt32_pred _
  -- the seated log owes nothing, and has no RTO recovery point
  have synAckOwed : Reply.synAck ∈ owedReplies (seatInc inc p a r rm s sm).agreed
      (seatInc inc p a r rm s sm).proto → (ourSyns (seatInc inc p a r rm s sm).proto).any (·.isSynAck) = false →
      c.ack_owed = true := by
    intro hr0 _
    rw [hproto, show (seatInc inc p a r rm s sm).agreed = a from rfl, owedReplies_rs a sh] at hr0
    cases hr0
  have clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
    TcpLayerCookieTrace.listenEntry_of_listenEntryOk (op.clean.2.2.1 e he)
  have rtoRec : HasFourTuple c.state → c.send.iss.val < c.send.max.val →
      ∀ rp, rtoRecoveryPoint (seatInc inc p a r rm s sm).agreed (entries (seatInc inc p a r rm s sm).log) =
          some rp →
        rp = UInt32.ofNat (c.congestion.recover.val + 1) ∧
        c.send.una.val ≤ c.congestion.recover.val ∧
        c.congestion.recover.val + 1 ≤ c.send.max.val := by
    intro _ _ rp hrp
    rw [rtoRecoveryPoint_noTimer _ (fun e he t ht => by
      rw [seatInc_entries] at he
      rcases List.mem_append.mp he with he | he
      · subst ht; exact clean _ he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> cases ht)] at hrp
    cases hrp
  -- no RTT sample: Karn off, no Timestamps
  have noSample : ∀ ackv : U64, seq.lift_seq c.send.una sg.ack = ok ackv →
      c.send.una.val < ackv.val → ∀ tv : U32,
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      (none : Option Nat) = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ackv tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val := by
    intro ackv _ _ tv _
    have karn := run.karnOff
    have noStamps : c.incarnation.agreed.stamps = .Off := by
      rw [hc, hseat]; exact run.acceptedFacts.stamps
    have none' : TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ackv tv = none := by
      unfold TcpLayerTopCloseArriveAckSpec.ackRttSample
      have karn' : c.incarnation.karn.active = false := karn
      simp [karn', noStamps]
    rw [none']; rfl
  -- the estimator: empty on the accepted row, no sample on the seated log
  have contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto (seatInc inc p a r rm s sm).agreed
        (entries (seatInc inc p a r rm s sm).log)).estimate := by
    obtain ⟨_, empty, _, _⟩ := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_estimator_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) { row with now := eff } accepted (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff deviceMtu
      run.listening run.accept
    have hest : established (seatInc inc p a r rm s sm).agreed
        (proj (entries inc.log ++ [Entry.received r rm] ++ [Entry.sent s sm])) = false := by
      rw [List.append_assoc, TcpLayerCookieTrace.proj_append',
        show proj (entries inc.log) = [] from op.clean.1]
      exact TcpLayerCookieTrace.established_rs _ sh
    have hsnoc : rtoAfter tcpEndpointConfig.rto (seatInc inc p a r rm s sm).agreed
        (entries inc.log ++ [Entry.received r rm] ++ [Entry.sent s sm]) =
        rtoAfter tcpEndpointConfig.rto (seatInc inc p a r rm s sm).agreed
          (entries inc.log ++ [Entry.received r rm]) := by
      unfold rtoAfter
      rw [TcpLayerCookieTrace.prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil]
      unfold rtoStep
      dsimp only
      rw [hest]
      simp only [Bool.and_false, Bool.false_and]
      rfl
    rw [seatInc_entries, show entries inc.log ++ [Entry.received r rm, Entry.sent s sm] =
      entries inc.log ++ [Entry.received r rm] ++ [Entry.sent s sm] by simp, hsnoc,
      TcpLayerTopHandshakeArriveListenSyn.rtoAfter_listen_syn _ _ op.clean.2.2.1 r rm]
    rw [hc, hseat]
    change RttSpec.Precision.ContainsEstimate (RttProofs.tcp accepted.rtt).estimate none
    simp only [RttProofs.tcp, empty, Option.map_none, RttSpec.Precision.ContainsEstimate]
  -- the ACK owed stays owed
  have hxt : y.t = c.now.val := by rw [op.ackAt, now0]
  have hkeep := (TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_ack_armed (l' := l) (clock' := 0)
    st0 wf hm (by rw [hproto]; exact env) (by rw [hproto]; exact logs.hph) recv.hui recv.hfin0
    (by rw [hproto]; exact logs.hshift) recv.hlo recv.hwnd recv.hruns recv.hroom recv.hnot op.ackSeg
    hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hackf hverd recv.hrfin recv.hnoKept ack.fit hgo ack.run (x := y) (m := ym) rfl ack.data
    op.ackTaken ack.verdict ack.rcvNxt ack.rcvWnd ack.queued hxt
    (by rw [hproto]; exact logs.old_armed 0)).2
  have fields := TcpLayerTopHandshakeSynRecvGoOpen.synRecv_go_open_fields
    (l' := seatCalls l nm p r rm s sm ++ TcpLayerTopDataGeneralProcEvs.procEv nm p y ym ::
      cookieRest nm y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (cvOf c'))
    (nm' := nm) (x := y) (m := ym) (optRtt := none)
    (optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg)
    htr st0 wf hm (seated_synrecv_max run) (seated_syn_recv_fresh run) (seated_ecn_may_mark run)
    synAckOwed rtoRec (by rw [hproto]; exact env) (by rw [hproto]; exact logs.hshift) recv.hlo
    recv.hwnd recv.hruns recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hackf hverd recv.hrfin recv.hnoKept
    ack.fit hgo ack.run rfl op.ackTaken ack.verdict ack.rcvNxt hxt
    (by rw [ack.ceHonored]; simp [TcpLayerTopDataGeneralGoTextRecv.ecnOn, f.ecn]) hnew huna' noSample timers.old_cfg.2 contained hkeep
    (by rw [hproto]; exact TcpLayerCookieSeatedPremises.ectEver_rs op.synAckEct)
    (fun _ => f.eceOwed) ack.throttled
  have hes : (TcpLayerTopDataGeneralGoAdvCong.headEs y.t none
      (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) ++ [Entry.congestion y.t (cvOf c')] ++
      TcpLayerTopDataProcBurst.optCwnd (decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut c sg)) y.t :
        List (Entry Msg)) =
      TcpLayerCookieHost2.cookieEs y.t (TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg) (cvOf c') := by
    rw [TcpLayerCookieFinal.seated_no_cut run sg]
    simp [TcpLayerTopDataGeneralGoAdvCong.headEs, TcpLayerCookieHost2.cookieEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [← hes]
  exact fields

#print axioms seatFieldsHyp

end TcpLayerCookieCompose
