import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.Go.Ack.Buf
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec
import TcpLayer.Lemmas.Data.General.Go.Host.Persist
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.Read
/-! # TcpLayerTopDataGeneralGoHost: the RTO range and floor, rto_sync, Karn, the unacked RTO and the send fields of an advancing ACK -/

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
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataProcBurst TcpLayerTopDataProcBurstObs
  TcpLayerTopDataProcNoPend TcpLayerTopFrame in

private theorem observed_rto_range (before after : fictionet_core.rtt.Tcp)
    (cfg : fictionet_core.rtt.TcpConfig) (valid : (RttProofs.config cfg).Valid)
    (sample : RttSpec.Tcp.Sample)
    (config : cfg =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ before.rto.val) (cap : before.rto.val ≤ 60000)
    (run : RttProofs.tcp after = RttSpec.FiniteTcp.observe
      ⟨RttProofs.config cfg, valid⟩ (RttProofs.tcp before) sample) :
    1000 ≤ after.rto.val ∧ after.rto.val ≤ 60000 := by
  have timeout := congrArg (fun state : RttSpec.FiniteTcp.State => state.rto) run
  by_cases eligible : sample.Eligible
  · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, RttSpec.FiniteTcp.measure,
      RttSpec.Precision.timeout, config, RttProofs.config] at timeout
    change after.rto.val = min (2^64) (min 60000 (max 1000 _)) at timeout
    omega
  · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte] at timeout
    change after.rto.val = before.rto.val at timeout
    omega

open TcpLayerTopCloseArriveAckSpec in
/-- The selected native ACK sample stays within the configured retransmit range. -/
theorem rto_range_of_ack_observation {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c row : conn.Conn B E} {sg : arrive.Seg} {ack : U64}
    {valid : (RttProofs.config c.rtt_config).Valid}
    (observation : AckRttObservation iR iM eR eM c sg.stamps ack row.rtt valid)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000) :
    1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 := by
  obtain ⟨tv, native, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
  have sample := observation tv native
  cases chosen : ackRttSample c sg.stamps ack tv with
  | none =>
    simp only [chosen] at sample
    rw [sample]
    exact ⟨floor, cap⟩
  | some observed =>
    simp only [chosen] at sample
    exact observed_rto_range c.rtt row.rtt c.rtt_config valid (RttProofs.sample observed)
      config floor cap sample

open TcpLayerTopCloseArriveAckSpec in
/-- The selected native ACK observation retains the actual configured RTO
floor and cap through the receive tail, including advancing ACKs. -/
theorem go_slice_rto_range {B E : Type}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (synAcked : c.send.iss.val < c.send.una.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000) :
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
  obtain ⟨_, sameRtt, _⟩ := go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  rw [sameRtt]
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, lift, outside, inside, _, _, _, _, _, _, _, observations, _⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  have range : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra wrong
    have impossible := (outside (by omega)).1
    cases impossible
  by_cases advancing : c.send.una.val < ack.val
  · have hstate : c.state = .Established ∨ c.state = .FinWait1 :=
      hkf1.adv_state lift hest advancing
    have observation := ((TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv lwB lwE env hgo
      ⟨hstate, hkf1⟩ lift range (fun _ => synAcked)).1 synAcked advancing).2
    exact rto_range_of_ack_observation (sg := sg) observation config floor cap
  · rw [(TcpLayerTopDataGeneralGoTakesText.takesText_ack_same lwB lwE env hest hgo hkf1 lift range
      advancing).1.1]
    exact ⟨floor, cap⟩

#print axioms go_slice_rto_range

/-- A full ECE ACK that keeps the ECN hold supplies the actual receive
row's timeout floor using its post-sample timeout, without retaining an old
estimator equality. -/
theorem go_slice_full_ece_rto_floor {B E : Type}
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (synAcked : c.send.iss.val < c.send.una.val)
    (config : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ c.rtt.rto.val) (cap : c.rtt.rto.val ≤ 60000)
    (lifted : seq.lift_seq c.send.una sg.ack = ok c.send.max)
    (outstanding : c.send.una.val < c.send.max.val)
    (ece : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((sg.flags &&& arrive.ECE) != 0#u8)) = true)
    (held : c'.ecn.timer_hold = true) :
    ∃ t, t ≤ c'.now.val ∧
      min (t + max 1000 c'.rtt.rto.val) seq.FAR.val ≤ c'.timers.retransmit.val := by
  obtain ⟨view, sameRtt, sameNow, sameTimer, _, _, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, sameHold⟩ := view
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  have native := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_full_ece_deadline
    iR iM eR eM lwB lwE c sg sack sack_len c.send.max
    (by have := env.una_le_max; omega) env.cold env.send_buf env.sacked env.iss_lo
    (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded flight c2 hest synAcked outstanding rfl lifted hgo ece
    (sameHold.symm.trans held)
  have rtoSame : TcpLayerTopCloseSpec.connRtoU64 c' = TcpLayerTopCloseSpec.connRtoU64 c2 := by
    unfold TcpLayerTopCloseSpec.connRtoU64
    rw [sameRtt]
  have bound : (core.num.U64.saturating_add c'.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤ c'.timers.retransmit.val := by
    rw [sameNow, rtoSame, sameTimer]
    exact native
  have range := go_slice_rto_range lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes synAcked config floor cap
  have far : 60000 ≤ seq.FAR.val := by
    unfold seq.FAR
    decide
  have clamp : min c'.rtt.rto.val seq.FAR.val = c'.rtt.rto.val := Nat.min_eq_left (by omega)
  rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far, TcpLayerTopDataGeneralGo.connRtoU64_val_far, clamp] at bound
  refine ⟨c'.now.val, le_rfl, ?_⟩
  simpa only [Nat.max_eq_right range.1] using bound

#print axioms go_slice_full_ece_rto_floor

open TcpLayerTopCloseArriveAckSpec TcpLayerTopDataGeneralGoLog
  TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in

/-- When the native ACK selects no sample, the receive and its reaction keep
both the timeout relation and the estimator containment. -/
theorem advancing_ack_rto_sync_without_sample {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c row : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    {stamps : Option (U32 × U32)} {ack : U64} {tv : U32}
    {valid : (RttProofs.config c.rtt_config).Valid}
    (matched : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (beforeEstablished : established inc.agreed inc.proto = true)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (reaction : ∀ e ∈ es, ReactEntry e) (noSamples : ∀ e ∈ es, e.isRtt = false)
    (observation : AckRttObservation iR iM eR eM c stamps ack row.rtt valid)
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (selected : ackRttSample c stamps ack tv = none)
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate) :
    let logged := procInc inc (.received x m :: es)
    Fld.holds lwB lwE l' nm' row logged .rto_sync ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto logged.agreed (entries logged.log)).estimate := by
  have native := observation tv tsval
  rw [selected] at native
  exact rto_sync_receive_react_no_sample matched four beforeEstablished afterEstablished
    reaction noSamples native contained

#print axioms advancing_ack_rto_sync_without_sample

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
/-- The selected advancing ACK and the receive writeback preserve the
matched Karn history when the marker stays active or was already inactive. -/
theorem go_slice_advancing_karn_received {B E : Type}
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
    {x : Rx} {m : RecvMore} {l' : List (CallsEv Msg)} {es : List (Entry Msg)}
    (inactive : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = false)
    (reaction : ∀ e ∈ es, ReactEntry e) :
    Fld.karn_sync.holds lwB lwE l' nm c' (procInc inc (.received x m :: es)) := by
  obtain ⟨frame, _, _, _, _, marker, stamps, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨inRange, _, _, una, maxSeq, _, _, _, agreed, _, -⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  have four : HasFourTuple c.state := hest.hasFourTuple
  -- Karn's marker across the advancing ACK, our SYN acknowledged before or by it
  -- (`arrive_ack_with_advancing_karn_spec`)
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨_, c3, run3, karn⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _ lwB lwE c sg
      sack sack_len ack lifted ⟨by omega, inRange⟩ env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight advancing
  rw [hgo] at run3
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run3)
  exact advancing_ack_karn_received lwB lwE hm four karn marker una
    (Nat.le_of_lt advancing) maxSeq (by rw [stamps, agreed]) inactive reaction

#print axioms go_slice_advancing_karn_received

open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs in
/-- The actual processed receive history determines whether an advancing ACK
leaves a retransmission obligation, including the full acknowledgment case. -/
theorem go_slice_advancing_unacked_rto_armed {B E : Type}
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
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (reaction : ∀ e ∈ es, ReactEntry e)
    -- SND.UNA and SND.NXT after the arrival (`snd_sync` of the processed row)
    (observedUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (observedNxt : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val) :
    ∀ y, earliestOutstanding (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto = some y →
      c'.now = c.now ∧ c'.send.una.val < c'.send.max.val ∧
        TcpLayerTopCloseArriveAckSpec.AckRtoArmed c c' := by
  obtain ⟨frame, _, finalNow, _, _, _⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, afterNow, _, una, maxSeq, _, _, _, _⟩ :=
    advancing_ack_send_readback lwB lwE env hest hgo lifted advancing frame
  have history :
      sndState (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto =
      sndState (procInc inc [Entry.received x m]).agreed
        (procInc inc [Entry.received x m]).proto := by
    change sndState inc.agreed _ = sndState inc.agreed _
    rw [proto_procInc, proto_procInc, sndState_cwnd _ _ _ (cwndOnly_proj reaction)]
    simp only [proj, List.filterMap_nil, List.append_nil]
  intro y outstanding
  have unequal : UInt32.ofNat ack.val ≠ UInt32.ofNat c.send.max.val := by
    intro equal
    simp only [earliestOutstanding, history] at outstanding
    rw [proto_procInc, show (procInc inc [Entry.received x m]).agreed = inc.agreed from rfl] at outstanding
    simp only [proj, List.filterMap_nil, List.append_nil] at outstanding
    rw [observedUna, observedNxt, equal] at outstanding
    simp at outstanding
  have remaining : ack.val < c.send.max.val := by
    by_contra absent
    have equal : ack.val = c.send.max.val := by omega
    exact unequal (congrArg UInt32.ofNat equal)
  have clock : c'.now = c.now := finalNow.trans afterNow
  have armed := go_slice_advancing_retransmit_armed_geometry lwB lwE env hm hwf hruns hroom hle hedge
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes lifted advancing remaining
  refine ⟨clock, ?_, armed⟩
  rw [una, maxSeq]
  exact remaining

#print axioms go_slice_advancing_unacked_rto_armed

open TcpLayerTopDataGeneralGoAckBuf TcpLayerTopDataGeneralGoAckObs
  TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in

/-- An advancing ACK and the subsequent send-side frame supply the final row's
written count and send-buffer bytes for the receive reaction. -/
theorem advancing_ack_send_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (frame : ackView row = ackView after)
    (reaction : ∀ e ∈ es, ReactEntry e)
    (sendBound : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.holds lwB lwE l' nm' row inc' .written_eq ∧
      Fld.holds lwB lwE l' nm' row inc' .send_buf_bytes := by
  obtain ⟨inFlight, _, iss, una, maxSeq, fin, length, bytes, _⟩ :=
    advancing_ack_send_readback lwB lwE env established run lifted advancing frame
  have length' : row.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [length]
    simp only [advancing, ↓reduceIte]
    omega
  have bytes' (k : Nat) (hk : k < row.send_buffer.len.val) :
      ringByteAt lwB row.send_buffer k =
        ringByteAt lwB c.send_buffer (k + if c.send.una.val < ack.val then
          min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val else 0) := by
    rw [bytes k hk]
    simp only [advancing, ↓reduceIte]
    congr 1
    omega
  have four : HasFourTuple c.state := established.hasFourTuple
  have syn : c.send.iss.val < c.send.max.val := by have := env.iss_le_una; omega
  have maxFar : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have una' : row.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    simp only [advancing, ↓reduceIte]
    exact una
  dsimp only [Fld.holds]
  exact ⟨written_eq_go matched four reaction syn env.iss_le_una env.una_le_max maxFar
      sendBound finPosition inFlight iss maxSeq una' length',
    send_buf_bytes_go matched four reaction syn env.iss_le_una env.una_le_max maxFar
      sendBound finPosition inFlight iss fin una' length' bytes'⟩

#print axioms advancing_ack_send_fields

open TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in
/-- The actual ACK, the matched endpoint history and the send-side frame
establish the outstanding send history of the processed row. -/
theorem advancing_ack_sent_before {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c after row : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {seg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore}
    (trace : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (established : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg)
    -- SND.UNA after the arrival (`snd_sync` of the processed row)
    (observed : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen = ok (.Go, after))
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (advancing : c.send.una.val < ack.val)
    (frame : ackView row = ackView after)
    (finPosition : ∀ at' : U64, c.send.fin = .Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    -- at SND.UNA = ISS no text is queued (`syn_unacked_no_text`)
    (synText : c.send.una.val = c.send.iss.val → c.send_buffer.len.val = 0) :
    Fld.holds lwB lwE l' nm' row (procInc inc [Entry.received x m]) .sent_before := by
  have four : HasFourTuple c.state := established.hasFourTuple
  obtain ⟨inFlight, _, iss, una, maxSeq, _, length, _⟩ :=
    advancing_ack_send_readback lwB lwE env established run lifted advancing frame
  have synSent : c.send.iss.val < c.send.max.val := by have := env.iss_le_una; omega
  have send : row.send = after.send := congrArg (fun fields => fields.2.1) frame
  have oldIss := (matched.snd_sync four synSent).1
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      trace.1 trace.events_ok with
    ⟨missing, _, _⟩ | ⟨oldSyn, U, _, stream, _⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at oldIss
    cases oldIss
  · dsimp only [Fld.holds]
    intro rowFour
    exact TcpLayerTopDataGeneralGoAckBuf.sent_before_advancing_go matched four stream
      env.snd_una observed env.iss_le_una synText advancing inFlight env.flight_le
      (Nat.le_trans (Nat.le_of_lt env.max_lim) (by unfold seq.LIMIT seq.FAR; decide))
      finPosition iss una maxSeq length rowFour

#print axioms advancing_ack_sent_before

end C2Keep

end TcpLayerTopDataGeneralGoHost
