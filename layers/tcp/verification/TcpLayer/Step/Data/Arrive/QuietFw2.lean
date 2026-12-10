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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.EnterSackRecoveryRk
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.SameAckRetransWalk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # FIN-WAIT-2 arms of `other_go` (`TcpLayerTopDataArriveQuietFw2`)

RFC 9293 section 3.10.7.4, FIN-WAIT-2 STATE: our FIN is acknowledged, so nothing is in flight
(`TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max`: SND.UNA = SND.MAX). Fast recovery
(RFC 6582 section 3.2, RFC 6675 section 5) needs data in flight:

- `finWait2_not_fast`: a FIN-WAIT-2 row is not in fast recovery. In fast recovery SND.UNA is at
  most `recover` (`RowReads.fast_una_le`) and `recover` is below SND.MAX
  (`RowRecovery.newreno_sync`), so SND.UNA < SND.MAX.
- `finWait2_no_nonadv_entry`: an ACK of nothing new does not enter fast recovery on a
  FIN-WAIT-2 row: both entries (the third duplicate ACK, the SACK loss entry) need
  SND.UNA < SND.MAX (`AckSackStage.nonadvancing_recovery`).
- `finWait2_vacuous`: so every `other_go` slice on FIN-WAIT-2 whose row is in fast recovery, or
  whose ACK check enters it on an ACK of nothing new, is empty.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataArriveQuietResidual (OtherGoKeptStepOf)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietFw2

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- **A FIN-WAIT-2 row is not in fast recovery** (SND.UNA = SND.MAX; in fast recovery
SND.UNA ≤ `recover` < SND.MAX). -/
theorem finWait2_not_fast {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw2 : c.state = .FinWait2) :
    c.congestion.recovery ≠ .Fast := by
  intro hf
  obtain ⟨hum, -, -⟩ :=
    TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
  have humv : c.send.una.val = c.send.max.val := congrArg UScalar.val hum
  have hft : HasFourTuple c.state := by rw [hfw2]; trivial
  have hne := TcpLayerTopDataGeneralGoTakesText.takesText_una_ne_iss hRows hslot
    (Or.inr (Or.inr hfw2)) (by rw [hfw2]; intro h0; cases h0)
  have hiu : c.send.iss.val < c.send.una.val := by
    have h0 := env.iss_le_una
    have h1 : c.send.una.val ≠ c.send.iss.val := fun h2 => hne (UScalar.eq_of_val_eq h2)
    omega
  have hle := hrec.2.1.fast_una_le hft hf
  obtain ⟨hsome, hnone⟩ := hrec.1.newreno_sync hft (by omega)
  cases hn : newRenoRecoveryEnd inc.agreed (entries inc.log) with
  | none => have := hnone hn; omega
  | some e =>
    rcases (hsome e hn).2.2 with h3 | ⟨_, _, h3⟩
    · omega
    · exact h3 hf

#print axioms finWait2_not_fast

/-- **An ACK of nothing new does not enter fast recovery on a row with nothing in flight**
(SND.UNA = SND.MAX): the third duplicate ACK needs SND.MAX > SND.UNA (`duplicateAckTest`), the
SACK loss entry SND.UNA < SND.MAX (`AckSackStage.nonadvancing_recovery`); otherwise the ACK
check keeps the recovery state. -/
theorem no_nonadv_entry_of_una_eq_max {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hum : c.send.una = c.send.max) (hnf : c.congestion.recovery ≠ .Fast)
    (hnadv : ¬ c.send.una.val < ack.val) :
    c2.congestion.recovery ≠ .Fast := by
  have humv : c.send.una.val = c.send.max.val := congrArg UScalar.val hum
  obtain ⟨ack', hlift', hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have flight' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨_step, c3, r, hrun3, -, stage, -, -, -, -, hcr⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack hlift
      (TcpEffect.inside_of_go _ _ _ _ hgo hlift) env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight'
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hc3
  have hpos : 0 < c.send.una.val := by
    have h0 := env.iss_lo
    have h1 := env.iss_le_una
    have h2 : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    omega
  rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery _ _ _ _ stage hnadv
      hpos with ⟨first, -, -⟩ | ⟨-, ⟨-, hkept⟩ | ⟨-, -, -, hflight, -, -⟩⟩
  · have ht := first.1
    simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    have hgt : c.send.una.val < c.send.max.val := ht.1.2
    omega
  · rw [hcr.1, hkept]; exact hnf
  · omega

#print axioms no_nonadv_entry_of_una_eq_max

/-- **The empty FIN-WAIT-2 slices of `other_go`**: a slice whose row is in FIN-WAIT-2 and in fast
recovery, or whose ACK check enters fast recovery on an ACK of nothing new, holds on no step
(`finWait2_not_fast`, `no_nonadv_entry_of_una_eq_max`). -/
theorem finWait2_vacuous
    {slice : (M Bf Rn Rw Ow : Type) → (mem : memory.Memory M Bf Rn Rw Ow) → TcpStorageLaws mem →
      conn.Conn Bf Rn → conn.Conn Bf Rn → conn.Conn Bf Rn → Arrival → arrive.Seg → U64 → Prop}
    (hvac : ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
      {laws : TcpStorageLaws mem} {c c2 c' : conn.Conn Bf Rn} {arv : Arrival} {sg : arrive.Seg}
      {ack : U64}, slice M Bf Rn Rw Ow mem laws c c2 c' arv sg ack →
        c.state = .FinWait2 ∧ (c.congestion.recovery = .Fast ∨
          (c2.congestion.recovery = .Fast ∧ ¬ c.send.una.val < ack.val))) :
    (OtherGoKeptStepOf cookieKey) slice := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hs _hrel hR hRows _hNB _hDue hslot _hst hcs_nm hmatch0
    hrec env _hnow _hrecv _hdec _hsg _hbts _harv _hrep _hdisc _hce _hce_back _hnet _hloc _hdst _hsrc
    _hrr _hv1 _hv2 _hrst _hsyn _hack _hfin _hingress _hact hgo _hrun hlift
  obtain ⟨hfw2, hcase⟩ := hvac hs
  have hnf := finWait2_not_fast hR hRows hslot hcs_nm hmatch0 hrec env hfw2
  rcases hcase with hf | ⟨hf2, hnadv⟩
  · exact (hnf hf).elim
  · obtain ⟨hum, -, -⟩ :=
      TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hmatch0 hfw2
    exact (no_nonadv_entry_of_una_eq_max env hgo hlift hum hnf hnadv hf2).elim

#print axioms finWait2_vacuous

end TcpLayerTopDataArriveQuietFw2
