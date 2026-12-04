import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.Rto
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read
/-! # TcpLayerTopDataGeneralGoHost: the Timestamps clock, the RTT measurement and the RTT observation on the slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoHost
open TcpLayerArrive (ok_inj)

section C2Keep
open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)
open TcpProtoSpec.SackRecovery
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)
open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog in
open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst in

/-- The native row clock agrees with the timestamp clock configured for its pair. -/
theorem tx_tsval_config_clock {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (src dst : UInt16)
    {c : conn.Conn B E} {tv : U32}
    (offset : c.send_cold.ts_offset.val = tcpTsOffset key net src dst % 4294967296)
    (read : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    UInt32.ofNat tv.val = (tcpLocalConfigOf rb key).tsValue net src dst c.now.val := by
  obtain ⟨native, nativeRun, nativeClock⟩ :=
    TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  rw [read] at nativeRun
  obtain rfl := Result.ok_injective nativeRun
  rw [nativeClock, offset]
  apply UInt32.toNat_inj.mp
  simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq, UInt32.toNat_add,
    UInt32.toNat_ofNat', Nat.mod_mod]
  omega

open TcpLayerTopCloseArriveAckSpec in
/-- Record the native modular timestamp measurement in the processed receive
decision using the actual decoded option and connection clock. -/
theorem rttm_ok_open_native_timestamp {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event}
    {sg : arrive.Seg} {arv : Arrival} {bytes : Bytes} {ce : Bool} {queued : List UInt32}
    {tv value echo : U32}
    (decode : SegRel sg arv.segment) (stamps : sg.stamps = some (value, echo))
    (enabled : c.agreed.stamps = .On) (negotiated : tsOkNow a p = true)
    (noSyn : arv.segment.header.flags.syn = false) (noRst : arv.segment.header.flags.rst = false)
    (isAck : arv.segment.header.flags.ack = true)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (advancing : acksNew a p (openRx c c.now.val bytes arv .process ce queued
      (some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))) = true) :
    RttmOk net (tcpLocalConfigOf rb key) a p
      (openRx c c.now.val bytes arv .process ce queued
        (some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val))) := by
  let ticks := UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val
  let rx := openRx c c.now.val bytes arv .process ce queued (some ticks)
  have optionHead : arv.segment.tsValues.head? =
      some (UInt32.ofNat value.val, UInt32.ofNat echo.val) := by
    simpa only [stamps, Option.map_some] using decode.stamps.symm
  have inStamps := List.mem_of_head? optionHead
  have chosen : rx.d.tsVal = some (UInt32.ofNat value.val) := by
    change rxTsVal c arv.segment = _
    unfold rxTsVal rxTsOn
    simp only [enabled, Bool.true_eq, ↓reduceIte, List.head?_map, optionHead, Option.map_some]
  have clock := tx_tsval_config_clock rb key net
    arv.segment.header.dstPort arv.segment.header.srcPort offset tsval
  have measured : ticks =
      UInt32.ofNat tv.val - UInt32.ofNat echo.val := by
    apply UInt32.toNat_inj.mp
    have period : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
      rfl
    have tvBound : tv.val < 4294967296 := tv.hBounds
    have echoBound : echo.val < 4294967296 := echo.hBounds
    have ticksBound : (core.num.U32.wrapping_sub tv echo).val < 4294967296 :=
      (core.num.U32.wrapping_sub tv echo).hBounds
    dsimp only [ticks]
    rw [UInt32.toNat_ofNat_of_lt' ticksBound, UInt32.toNat_sub,
      UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_ofNat_of_lt' echoBound,
      core.num.U32.wrapping_sub_val_eq, period]
    omega
  refine TcpLayerTopDataProcRecvOk.rttmOk_open net (tcpLocalConfigOf rb key) a p rx noSyn ?_
  intro result observed
  change some ticks = some result at observed
  obtain rfl := Option.some.inj observed
  exact ⟨rfl, isAck, noRst, negotiated, advancing, _, inStamps, chosen, measured.trans (by rw [clock]; rfl)⟩

#print axioms rttm_ok_open_native_timestamp

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst TcpLayerTopDataProcBurstObs
  TcpLayerTopDataProcNoPend TcpLayerTopFrame in

/-- Record the selected native sample after the receive and transfer the Karn
and timeout fields to the resulting endpoint history. -/
theorem record_received_rtt_sample {B E : Type} {Secret : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {l l' : List (CallsEv Msg)} {nm : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {sample : fictionet_core.rtt.TcpSample}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (establishedBefore : established inc.agreed inc.proto = true)
    (establishedAfter : established inc.agreed (inc.proto ++ [.received x]) = true)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.received x m]) inc.start.isReopened)
    (pending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (process : x.d.action = .process)
    (order : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (valid : (RttProofs.config c.rtt_config).Valid)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (native : NativeReceiveRttSample c after inc x sample valid)
    (sameRtt : row.rtt = after.rtt) (sameKarn : row.karn = after.karn) :
    let es := [Entry.received x m, Entry.rtt x.t (sample.acknowledged_at.val - sample.sent_at.val)]
    let inc' := procInc inc es
    EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc.start.isReopened ∧
    Fld.karn_sync.holds lwB lwE l' nm row inc' ∧
    Fld.rto_sync.holds lwB lwE l' nm row inc' ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  obtain ⟨update, eligible, cleared, witness⟩ := native
  have rowUpdate : RttProofs.tcp row.rtt = RttSpec.FiniteTcp.observe
      ⟨RttProofs.config c.rtt_config, valid⟩ (RttProofs.tcp c.rtt) (RttProofs.sample sample) := by
    rw [sameRtt]
    exact update
  have rowCleared : row.karn.active = false := by rw [sameKarn]; exact cleared
  let r := sample.acknowledged_at.val - sample.sent_at.val
  let received := entries inc.log ++ [Entry.received x m]
  have establishedReceived : established inc.agreed (proj received) = true := by
    rw [show proj received = inc.proto ++ [.received x] from
      TcpLayerTopDataRfcRx.proj_snoc_received (entries inc.log) x m]
    exact establishedAfter
  have keep : rtoAfter tcpEndpointConfig.rto inc.agreed received =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
    rtoAfter_snoc_unchanged_est _ _ _ _ establishedBefore trivial
  have horizon : (rtoAfter tcpEndpointConfig.rto inc.agreed (received ++ [.rtt x.t r])).rto
      ≤ (RttSpec.clockLimit : Rat) := by
    rw [rtoAfter_snoc_rtt_est _ _ _ _ _ establishedReceived]
    dsimp only
    change min (60000 : Rat) _ ≤ _
    exact le_trans (min_le_left _ _) (by decide)
  obtain ⟨estimate, short, conservative⟩ := rtoAfter_snoc_rtt_observe _
    inc.agreed received x.t r ⟨RttProofs.config c.rtt_config, valid⟩
    (RttProofs.tcp c.rtt) (RttProofs.tcp row.rtt) (RttProofs.sample sample)
    establishedReceived rfl rfl (by dsimp; rw [config]; rfl)
    (by dsimp; rw [config]; rfl) (by dsimp; rw [config]; rfl)
    (by rw [keep]; exact contained) (by rw [keep]; exact (matched.rto_sync four).2)
    eligible rfl rowUpdate horizon
  let logged := procInc inc [Entry.received x m, Entry.rtt x.t r]
  have logEq : entries logged.log = received ++ [.rtt x.t r] := by
    dsimp only [logged, received]
    rw [procInc_entries, List.append_assoc, List.singleton_append]
  have agreement : logged.agreed = inc.agreed := rfl
  change EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig logged.agreed
      (entries logged.log) inc.start.isReopened ∧
    Fld.karn_sync.holds lwB lwE l' nm row logged ∧
    Fld.rto_sync.holds lwB lwE l' nm row logged ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto logged.agreed (entries logged.log)).estimate
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logEq, agreement]
    exact proc_rx_rtt_trace_ok trace pending process order witness
  · exact karn_cleared_by_rtt_reaction lwB lwE rowCleared
      (fun e h => by simp at h; subst e; exact Or.inl ⟨x.t, r, rfl⟩) (j := 0) rfl
  · dsimp only [Fld.holds]
    intro _
    rw [logEq, agreement]
    exact ⟨conservative, short⟩
  · rw [logEq, agreement]
    exact estimate

#print axioms record_received_rtt_sample

open TcpLayerTopCloseArriveAckSpec in
/-- The advancing ACK's actual sample through a receive tail that keeps its estimator. -/
theorem go_ack_rtt_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 row : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val) (synAcked : c.send.iss.val < c.send.una.val)
    (frame : ackView row = ackView c2) (sameRtt : row.rtt = c2.rtt) :
    AckRttObservation iR iM eR eM c sg.stamps ack row.rtt env.rtt_valid := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observations⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  rw [sameRtt]
  exact (observations synAcked).2

#print axioms go_ack_rtt_observation

open TcpLayerTopCloseArriveAckSpec in
/-- Read the selected RTT observation at the actual receive writeback. -/
theorem go_slice_advancing_rtt_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (synAcked : c.send.iss.val < c.send.una.val) :
    AckRttObservation iR iM eR eM c sg.stamps ack c'.rtt env.rtt_valid := by
  obtain ⟨frame, sameRtt, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  exact go_ack_rtt_observation lwB lwE env hest hgo lifted advancing synAcked frame sameRtt

#print axioms go_slice_advancing_rtt_observation

end C2Keep

end TcpLayerTopDataGeneralGoHost
