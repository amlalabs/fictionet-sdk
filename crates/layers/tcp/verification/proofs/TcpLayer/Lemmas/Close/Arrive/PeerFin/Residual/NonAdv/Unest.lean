import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The non-advancing receive's RTO, Karn and urgent fields on an unestablished log
(`TcpLayerTopCloseArrivePeerFinResidualNonAdvUnest`)

`TcpLayerTopCloseArrivePeerFinResidual.peerFin_nonAdv_rto_last_karn_urgent` for a log that is not
established after the receive (the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left, SND.UNA = ISS,
RFC 9293 section 3.10.4, at an ACK of nothing new): no RTO state changes (RFC 6298 section 5.7
fires only once the log is established), and `last_send_rto` says nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArrivePeerFinResidual

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidualNonAdvUnest

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Reaction entries leave establishment as it was (they observe no ACK and no SYN). -/
theorem established_append_react_eq (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, ReactEntry e) :
    established a (proj (tr ++ es)) = established a (proj tr) := by
  rw [TcpProtoSpec.SendStream.proj_append]
  unfold established peerSyn
  rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ (cwndOnly_proj hes),
    TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ (cwndOnly_proj hes)]

/-- Reaction entries without an RTT sample keep the RTO state of a log that is not
established (`rtoAfter_snoc_unest`). -/
theorem rtoAfter_append_react_unest (p : RtoProfile) (a : Agreed) (tr es : List (Entry Msg))
    (hun : established a (proj tr) = false)
    (hes : ∀ e ∈ es, ReactEntry e) (hno : ∀ e ∈ es, e.isRtt = false) :
    rtoAfter p a (tr ++ es) = rtoAfter p a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have hpre : ∀ y ∈ pre, ReactEntry y := fun y hy => hes y (List.mem_append_left _ hy)
    have hpre' : ∀ y ∈ pre, y.isRtt = false := fun y hy => hno y (List.mem_append_left _ hy)
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    have he' := hno e (List.mem_append_right _ List.mem_cons_self)
    have hun' : established a (proj ((tr ++ pre) ++ [e])) = false := by
      rw [List.append_assoc, established_append_react_eq a tr (pre ++ [e]) hes]; exact hun
    rw [← List.append_assoc, TcpLayerTopCloseArriveClosingGoTiming.rtoAfter_snoc_unest p a _ e
      (by
        rcases he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
        · cases he'
        all_goals trivial) hun', ih hpre hpre']

section PerSlice

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`peerFin_nonAdv_rto_last_karn_urgent` on an unestablished log**: a receive whose ACK
acknowledges nothing new, on a log not established after it. -/
theorem nonAdv_rto_last_karn_urgent_unest {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ack : U64} {es : List (Entry Msg)} {ceHon : Bool}
    (_hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (_hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true ∨ sg.text ≠ 0#usize)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hunestAfter : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon [] none)]) = false)
    (hes : ∀ e ∈ es, ReactEntry e) (hnortt : ∀ e ∈ es, e.isRtt = false)
    (old : TcpLayerTopRowRecovery.RtoEst c inc) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    let inc' := procInc inc (Entry.received x m :: es)
    Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.last_send_rto.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.karn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    Fld.urgent_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' ∧
    TcpLayerTopRowRecovery.RtoEst c' inc' := by
  intro x inc'
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, hin2, -, -, -, -, -, -, -, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hstep'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'; obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hmax2 := inRangeFacts.max_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hidle2 := inRangeFacts.idle_kept
  have hnonadv_c2 := peerFin_nonAdv_c2_kept (mem := mem) (laws := laws) hst env hseg hfin hgo hlift hnadv
  have hrtt' : c'.rtt = c.rtt := by rw [htk.rtt]; exact hnonadv_c2.1
  have hurgs' : c'.send_cold.urgent = c.send_cold.urgent ∧
      c'.send_cold.urgent_active = c.send_cold.urgent_active := by
    rw [htk.send_cold]; exact ⟨hnonadv_c2.2.1, hnonadv_c2.2.2.1⟩
  have hiss' : c'.send.iss = c.send.iss := by rw [htk.send, hiss2]
  have huna' : c'.send.una = c.send.una := by rw [htk.send, huna2]; simp [hnadv]
  have hmax' : c'.send.max = c.send.max := by rw [htk.send, hmax2]
  have hagr' : c'.agreed = c.agreed := htk.agreed.trans hagr2
  obtain ⟨hkseq', hksent', hkact'⟩ := htk.karn.symm ▸ hnonadv_c2.2.2.2
  have hlog : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [procInc_entries]; simp
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  have hws := cwndOnly_proj hes
  have hrto_eq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    change rtoAfter tcpEndpointConfig.rto inc.agreed _ = _
    rw [hlog]
    have hrec_rto : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [Entry.received x m]) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) :=
      TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est tcpEndpointConfig.rto inc.agreed
        (entries inc.log) x m hunestAfter
    have hun_rec : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = false := by
      rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact hunestAfter
    rw [rtoAfter_append_react_unest tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ [Entry.received x m]) es hun_rec hes hnortt, hrec_rto]
  have hss0 := hmatch0.snd_sync hft hiss_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew_f : acksNew inc.agreed inc.proto x = false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false hnadv
  have huna_same : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      (sndState inc.agreed inc.proto).una := by
    have hlt_f : lt32 (sndState inc.agreed inc.proto).una
        (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
    have h1 := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack
      hiss_some).1
    rw [h1] at hlt_f ⊢
    cases hc : (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) with
    | false => rfl
    | true =>
      simp only [hc, ↓reduceIte] at hlt_f
      have hlt_t := (Bool.and_eq_true_iff.mp hc).1
      rw [hlt_t] at hlt_f; cases hlt_f
  have hnxt_same : (sndState inc.agreed (inc.proto ++ [.received x])).nxt =
      (sndState inc.agreed inc.proto).nxt :=
    (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).2.2
  have hiss_same : (sndState inc.agreed (inc.proto ++ [.received x])).iss =
      (sndState inc.agreed inc.proto).iss :=
    (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto x rfl hack hiss_some).2.1
  have hout_eq : ∀ y, outstanding (sndState inc.agreed inc'.proto) y =
      outstanding (sndState inc.agreed inc.proto) y := by
    intro y
    rw [hproto, TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws]
    unfold outstanding; rw [hiss_same, huna_same, hnxt_same]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `rto_sync`
    intro _
    have kept : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log) =
        rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := hrto_eq
    rw [hrtt']
    change (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log)).rto ≤ _ ∧
      _ = (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc'.log)).shortSyn ∧
      _ ≤ TcpLayerRtoWhole.wholeRto tcpEndpointConfig.rto inc.agreed (entries inc'.log)
    rw [hlog, List.append_assoc] at kept ⊢
    exact TcpLayerRtoWhole.stored_kept kept (List.forall_mem_cons.mpr ⟨rfl, hnortt⟩) (hmatch0.rto_sync hft)
  · -- `last_send_rto`: the log after the receive is not established
    intro _ hest'
    exfalso
    have hun' : established inc.agreed inc'.proto = false := by
      rw [hproto]
      unfold established peerSyn
      rw [TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _ hws]
      exact hunestAfter
    have hag' : inc'.agreed = inc.agreed := rfl
    rw [hag', hun'] at hest'
    cases hest'
  · -- `karn_sync`
    intro _
    obtain ⟨hk1, hk2⟩ := hmatch0.karn_sync hft
    rw [hkseq', hksent', hkact', huna', hmax', hagr']
    have hlen_old : (entries inc.log).length ≤ (entries inc'.log).length := by rw [hlog]; simp
    have hget_old : ∀ i, i < (entries inc.log).length →
        (entries inc'.log)[i]? = (entries inc.log)[i]? := by
      intro i hi; rw [hlog, List.append_assoc, List.getElem?_append_left hi]
    have htake_old : ∀ i, i ≤ (entries inc.log).length →
        (entries inc'.log).take i = (entries inc.log).take i := by
      intro i hi; rw [hlog, List.append_assoc, List.take_append_of_le_length hi]
    have hno_sent : ∀ i, (entries inc.log).length ≤ i → i < (entries inc'.log).length →
        ∀ s0 n0, (entries inc'.log)[i]? ≠ some (.sent s0 n0) := by
      intro i hge hlt s0 n0 heq
      rw [hlog, List.append_assoc, List.getElem?_append_right hge] at heq
      cases hi0 : i - (entries inc.log).length with
      | zero => rw [hi0] at heq; simp at heq
      | succ j =>
        rw [hi0] at heq
        change es[j]? = some (.sent s0 n0) at heq
        have hmem := List.mem_of_getElem? heq
        rcases hes _ hmem with ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, _, h0⟩ | ⟨_, h0⟩ | ⟨_, _, h0⟩ <;> cases h0
    refine ⟨fun hact => ?_, fun hoff hinact i s0 n0 hilt hget hck hss hso y hlo hhi hocc => ?_⟩
    · obtain ⟨h1, h2, i, s0, n0, hi, hget, ht, hss, hso, hocc⟩ := hk1 hact
      refine ⟨h1, h2, i, s0, n0, Nat.lt_of_lt_of_le hi hlen_old, by rw [hget_old i hi]; exact hget,
        ht, by rw [htake_old i (Nat.le_of_lt hi)]; exact hss, ?_, hocc⟩
      intro j hj hne z m0 hgetj
      by_cases hlt0 : j < (entries inc.log).length
      · rw [hget_old j hlt0] at hgetj
        intro hssj y hy houts
        exact hso j hlt0 hne z m0 hgetj
          (by rw [← htake_old j (Nat.le_of_lt hlt0)]; exact hssj) y hy
          (fun l hl1 hl2 => by
            have hl_le : l ≤ (entries inc.log).length := by omega
            rw [← htake_old l hl_le]; exact houts l hl1 hl2)
      · exact False.elim (hno_sent j (by omega) hj z m0 hgetj)
    · have hi : i < (entries inc.log).length := by
        by_contra hge; exact hno_sent i (by omega) hilt s0 n0 hget
      rw [hget_old i hi] at hget
      rw [htake_old i (Nat.le_of_lt hi)] at hss
      have hso0 : sentOnce inc.agreed (entries inc.log) i s0 := by
        intro j hj hne z m0 hgetj hssj y hy houts
        exact hso j (Nat.lt_of_lt_of_le hj hlen_old) hne z m0
          (by rw [hget_old j hj]; exact hgetj)
          (by rw [htake_old j (Nat.le_of_lt hj)]; exact hssj) y hy
          (fun l hl1 hl2 => by
            have hl_le : l ≤ (entries inc.log).length := by omega
            rw [htake_old l hl_le]; exact houts l hl1 hl2)
      rcases hk2 hoff hinact i s0 n0 hi hget (karnCookie_prefix hck) hss hso0 y hlo hhi hocc with
        ⟨k, tk, rk, hik, hklt, hkget⟩ | ⟨k, ek, hik, hklt, hkget, hkind⟩
      · exact Or.inl ⟨k, tk, rk, hik, Nat.lt_of_lt_of_le hklt hlen_old, by rw [hget_old k hklt]; exact hkget⟩
      · refine Or.inr ⟨k, ek, hik, Nat.lt_of_lt_of_le hklt hlen_old, by rw [hget_old k hklt]; exact hkget, ?_⟩
        cases ek with
        | lossDetected _ _ | timerExpired _ => exact hkind
        | sent z _ =>
          rw [htake_old k (Nat.le_of_lt hklt)]; exact hkind
        | _ => exact hkind
  · -- `urgent_sync`
    intro _
    have hurgE : urgentEndOffset (entries inc'.log) = urgentEndOffset (entries inc.log) := by
      rw [hlog, TcpLayerTopDataGeneralGoAdvRow.urgentEndOffset_react _ es hes,
        TcpLayerTopDataArriveRfcCore.urgentEndOffset_snoc_rx]
    have hcw_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x] ++ proj es) =
        ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) :=
      TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => ackedStreamOffset inc.agreed p)
        (fun p t => TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_cwndReduced inc.agreed p t)
        _ _ hws
    have hrx_off : ackedStreamOffset inc.agreed (inc.proto ++ [.received x]) =
        ackedStreamOffset inc.agreed inc.proto := by
      have h := TcpLayerTopCloseArriveOpenFinRfc.ackedStreamOffset_snoc_received inc.agreed inc.proto x
      have hlt_f : lt32 (sndState inc.agreed inc.proto).una
          (sndState inc.agreed (inc.proto ++ [.received x])).una = false := hnew_f
      simp only [hlt_f, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hold := hmatch0.urgent_sync hft
    change match urgentEndOffset (entries inc'.log) with | none => _ | some _ => _
    cases hurg0 : urgentEndOffset (entries inc.log) with
    | none => simpa [hurgE, hurg0, hurgs'.2] using hold
    | some u =>
      simp only [hurg0] at hold
      have hagr_inc' : inc'.agreed = inc.agreed := rfl
      simp only [hurgE, hurg0, hurgs'.1, hurgs'.2, hiss', hagr_inc', hproto, hcw_off, hrx_off]
      exact hold
  · -- the RTO estimate: no sample, the old row's estimate (`RowRecovery.rto_est_sync`)
    intro _; rw [hrto_eq, hrtt']; exact old hft

#print axioms nonAdv_rto_last_karn_urgent_unest

end PerSlice

end TcpLayerTopCloseArrivePeerFinResidualNonAdvUnest
