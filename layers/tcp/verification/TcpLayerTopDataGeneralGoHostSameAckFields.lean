import TcpLayerCalls
import TcpLayerTopDataGeneralGoDuplicate
import TcpLayerTopDataGeneralGoIdle
import TcpLayerTopDataGeneralGoAckBuf
import TcpLayerTopDataSend
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralDefs
import TcpLayerTopDataGeneralGoTextBounds
import TcpLayerTopDataProcBurstObsRto
import TcpLayerTopCloseArriveTextSpecTextSteps
import TcpLayerTopDataArriveRfcCore
import TcpLayerTopHandshakeSynSentDropSpec

/-! # TcpLayerTopDataGeneralGoHost: the send, agreed and RTO fields and the last send on a same-ACK slice -/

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

open TcpLayerTopDataGeneralGo in
open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
theorem same_ack_send_fields {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (t_iss : c'.send.iss = c.send.iss) (t_una : c'.send.una = c.send.una)
    (t_max : c'.send.max = c.send.max) (t_send_buf : c'.send_buffer = c.send_buffer)
    (t_fin_eq : c'.send.fin = c.send.fin) :
    let inc' := procInc inc [Entry.received x m]
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .sent_before ∧
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .written_eq ∧
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .send_buf_bytes := by
  intro inc'
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] :=
    TcpLayerTopDataGeneralGoLog.procInc_entries inc _
  have hagreed : inc'.agreed = inc.agreed := rfl
  have hsame_una := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  have htext_start : textStart c' = textStart c := by unfold textStart; rw [t_iss, t_una]
  obtain ⟨hsend_stream, hsent_new⟩ := TcpLayerTopDataGeneralGoAckBuf.stream_after_burst
    inc.agreed (entries inc.log) x m [] (fun _ h => by cases h)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Fld.holds]
    rw [hproto, hagreed, htext_start, t_send_buf, t_una, t_max]
    intro _ y hlo hhi
    have hsent_octets : sentOctets inc.agreed (inc.proto ++ [.received x]) =
        sentOctets inc.agreed inc.proto := by
      rw [TcpLayerTopDataProcSnd.sentOctets_snoc_receive, hsame_una,
        TcpProtoSpec.SendStream.lt32_self]
      rfl
    unfold TcpProtoSpec.sentBefore
    rw [hsent_octets]
    exact hmatch0.sent_before hft y hlo hhi
  · dsimp only [Fld.holds]
    intro _
    rw [hentries, hagreed, hsent_new, htext_start, t_send_buf, t_max]
    unfold TcpProtoSpec.written
    rw [hsend_stream]
    exact hmatch0.written_eq hft
  · dsimp only [Fld.holds]
    intro _
    rw [hentries, hsend_stream, t_fin_eq, t_una, t_iss, htext_start, t_send_buf]
    exact hmatch0.send_buf_bytes hft

open TcpLayerTopDataGeneralGoLog (procInc) in
open TcpLayerTopFrame (Fld) in
theorem same_ack_agreed_rto_fields {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hest_old : established inc.agreed inc.proto = true) (hno_syn : x.seg.header.flags.syn = false)
    (t_agr : c'.agreed = c.agreed) (t_ends : c'.ends = c.ends) (t_rtt : c'.rtt = c.rtt) :
    let inc' := procInc inc [Entry.received x m]
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .agreed_sync ∧
    Fld.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' .rto_sync ∧
    (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate) := by
  intro inc'
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    change (procInc inc [Entry.received x m]).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hentries : entries inc'.log = entries inc.log ++ [Entry.received x m] :=
    TcpLayerTopDataGeneralGoLog.procInc_entries inc _
  have hagreed : inc'.agreed = inc.agreed := rfl
  obtain ⟨-, hpeer_syns, hcrossing, hours, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  have rtoEq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    rw [hentries, hagreed,
      TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest_old trivial]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [Fld.holds]
    intro _ _
    rw [t_agr, t_ends, hagreed, hproto]
    obtain ⟨hmss, hrcv, hsnd, hts, hpaws, hsettled⟩ :=
      hmatch0.agreed_sync hft hnss
    refine ⟨hmss, hrcv, hsnd, hts, hpaws, fun _ hc => ?_⟩
    rw [hcrossing] at hc
    have ho := hsettled hest_old hc
    unfold crossingOptionsSettled at ho ⊢
    rw [hours, hpeer_syns]
    rcases Bool.or_eq_true_iff.mp ho with h | h
    · exact Bool.or_eq_true_iff.mpr
        (Or.inl (TcpLayerTopDataProcSnd.crossingAckSeen_mono_snoc_rx inc.proto x h))
    · exact Bool.or_eq_true_iff.mpr (Or.inr h)
  · dsimp only [Fld.holds]
    intro _
    rw [t_rtt, rtoEq]
    exact hmatch0.rto_sync hft
  · rw [t_rtt, rtoEq]
    exact fun h => h

/-- A received segment moves neither ISS nor SND.NXT of the log's send variables. -/
theorem sndState_snoc_rx_iss_nxt (a : Agreed) (p : List Event) (x : Rx) :
    (sndState a (p ++ [.received x])).iss = (sndState a p).iss ∧
      (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  rw [TcpLayerTopDataUserHelpers.sndState_snoc]
  unfold sndStep
  simp only
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- `RowMatchesInc.last_send_rto` after an ACK of SND.UNA: the arrival sends nothing,
takes no sample and leaves the RTO of the established log, ISS, SND.UNA and SND.NXT. -/
theorem same_ack_last_send_rto {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hest : established inc.agreed inc.proto = true)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false) :
    TcpLayerTopFrame.Fld.last_send_rto.holds lwB lwE l' nm' c' inc' := by
  dsimp only [TcpLayerTopFrame.Fld.holds]
  intro _ _ y t0 r0 hout hls
  rw [hentries, hagreed, TcpLayerTopDataProcRetransObs.lastSend_snoc_nonSent_nonRtt
    tcpEndpointConfig.rto inc.agreed (entries inc.log) (Entry.received x m) _ trivial
    (synRtoReinit_false_of_established _ hest)] at hls
  rw [hentries, hagreed, TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hest
    trivial]
  rw [hproto, hagreed] at hout
  obtain ⟨hiss, hnxt⟩ := sndState_snoc_rx_iss_nxt inc.agreed inc.proto x
  have huna := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  unfold outstanding at hout
  rw [hiss, hnxt, huna] at hout
  exact hm.last_send_rto hft hest y t0 r0 hout hls

#print axioms same_ack_last_send_rto

/-- `same_ack_last_send_rto` on the ESTABLISHED slice: the row's SYN is acknowledged, so the
log is established. -/
theorem same_ack_last_send_rto_slice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {nm' : Nat} {c c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs : ReceiveState}
    {x : Rx} {m : RecvMore}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hiu : c.state ≠ .Established → c.send.iss.val < c.send.una.val)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hentries : entries inc'.log = entries inc.log ++ [Entry.received x m])
    (hagreed : inc'.agreed = inc.agreed)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false) :
    TcpLayerTopFrame.Fld.last_send_rto.holds (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hsa : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    have hle0 := env.iss_le_una
    by_contra hge
    by_cases hE : c.state = .Established
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hne heq with h | h | h | h <;> rw [hE] at h <;> cases h
    · exact hge (hiu hE)
  have hest_old : established inc.agreed inc.proto = true := by
    have hs := (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hsa env.una_le_max)).2.2.2.1
    unfold established
    rw [env.peer_syn, hs, decide_eq_true hsa]
    rfl
  exact same_ack_last_send_rto hmatch0 hft hentries hagreed hproto hest_old
    (by rw [env.snd_una]; exact hnoadv)

#print axioms same_ack_last_send_rto_slice

end TcpLayerTopDataGeneralGoHost
