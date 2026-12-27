import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.ValidTrace
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopDataGeneralGo: the slice's endpoint log and host reading with SEG.ACK = SND.UNA, and GoStep on the slice for ProcRowOk (one module: the urgent steps restate the reads' match) -/

/-! The crossed-handshake settlement an ACK may bring (`CrossingAckCompatible`): the
lowest stage that reads it is the slice's endpoint log below. -/

/-- An ACK that first settles crossed SYN options agrees with both sides'
offers already present in the trace. -/
def CrossingAckCompatible (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  crossingSyns p = true → crossingOptionsSettled p = false →
  crossingAckSeen (p ++ [.received x]) = true →
  (windowScaleSeen p = false → a.rcvShift = 0 ∧ a.sndShift = 0) ∧
    ((!((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
        (ourSyns p).any (fun o => !o.tsValues.isEmpty))) = true → a.tsOk = false)

theorem crossingAckCompatible_of_settled {a : Agreed} {p : List Event} {x : Rx}
    (settled : crossingSyns p = true → crossingOptionsSettled p = true) :
    CrossingAckCompatible a p x := by
  intro crossed unsettled _
  rw [settled crossed] at unsettled
  cases unsettled

/-- Append a processed receive that keeps the agreed options. -/
theorem validTraceUntimed_snoc_process {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (agreed : ∀ {v : IpVersion} {r : Nat}, AgreedOk v r p a → AgreedOk v r (p ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have event : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨agreed (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid), hend,
      (fun h => by rw [hnar] at h; cases h),
      (fun h => by rw [hnpa] at h; cases h),
      (fun h acked => by rw [hla h] at acked; cases acked),
      (fun h => by rw [hntw] at h; cases h),
      hrecv⟩
  exact TcpLayerTopDataRfcRx.validTraceUntimed_snoc_received hvalid hports
    (fun cap someCap => by rw [hcap_none] at someCap; cases someCap) htime event

/-- Append a processed non-SYN receive that can first settle crossed SYN options. -/
theorem validTraceUntimed_snoc_process_open_compatible {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hno_syn : x.seg.header.flags.syn = false)
    (hcompat : CrossingAckCompatible a p x)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) :=
  validTraceUntimed_snoc_process hvalid hend hnar hnpa hla hntw hports hcap_none htime
    (fun agreed => TcpLayerTopCloseArriveTwRfc.agreedOk_snoc_tw_nonSyn hno_syn agreed hcompat) hrecv

#print axioms validTraceUntimed_snoc_process_open_compatible

variable {M Bf Rn Rw Ow : Type}

/-- Read negotiation from the matched row (any synchronized state with a
four-tuple) when the incoming ACK first settles a crossed handshake. The disabled send shift is the native
agreement readback for a peer that did not offer scaling. -/
theorem crossing_settlement_options
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (notSynSent : row.state ≠ .SynSent)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (sendShiftOff : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0)
    (crossed : crossingSyns inc.proto = true)
    (unsettled : crossingOptionsSettled inc.proto = false) :
    (windowScaleSeen inc.proto = false → inc.agreed.rcvShift = 0 ∧ inc.agreed.sndShift = 0) ∧
      ((!((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty))) = true →
        inc.agreed.tsOk = false) := by
  obtain ⟨_, recvShift, sendShift, stamps, _, settled⟩ := matched.agreed_sync four notSynSent
  have notEstablished : established inc.agreed inc.proto = false := by
    cases state : established inc.agreed inc.proto
    · rfl
    · have contradiction := settled state crossed
      rw [unsettled] at contradiction
      cases contradiction
  obtain ⟨ourScale, bothStamps⟩ := offers notEstablished crossed unsettled
  constructor
  · intro noScale
    have scalingOff : row.agreed.scaling = .Off := by
      cases scale : row.agreed.scaling with
      | Off => rfl
      | On =>
        have peerScale :=
          TcpLayerTopInv.any_of_peerWsOffered ((matched.agreed_scaling_sync four notSynSent).1.mp scale)
        simp [windowScaleSeen, ourScale, peerScale] at noScale
    have recvZero := rows.receive_shift_sync i row slot four
    rw [scalingOff] at recvZero
    cases state : row.state <;> simp [HasFourTuple, state] at four notSynSent
    all_goals exact ⟨recvShift.trans (by simpa [state] using recvZero), sendShift.trans (sendShiftOff scalingOff)⟩
  · intro noStamps
    cases enabled : row.agreed.stamps with
    | Off => simpa [enabled] using stamps
    | On =>
      obtain ⟨peer, ours⟩ := bothStamps enabled
      simp [peer, ours] at noStamps

#print axioms crossing_settlement_options

end TcpLayerTopDataGeneralGoAdvReact

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible crossingAckCompatible_of_settled
  validTraceUntimed_snoc_process_open_compatible crossing_settlement_options)

variable {M Bf Rn Rw Ow : Type}

/-- **`CrossingAckCompatible` on a row that takes text**: the crossed handshake is settled on an
established log (ISS < SND.UNA), and read off the row at SND.UNA = ISS (the FIN-WAIT-1 row a
CLOSE in SYN-RECEIVED left; `crossing_settlement_options`). -/
theorem crossingAckCompatible_of_row
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState} {x : Rx}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i c)
    (four : HasFourTuple c.state) (notSynSent : c.state ≠ .SynSent)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (sendShiftOff : c.send.una = c.send.iss → c.agreed.scaling = .Off →
      c.agreed.send_shift.val = 0) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  intro hcross hunset _
  by_cases hu : c.send.una = c.send.iss
  · exact crossing_settlement_options rows slot four notSynSent hm (hm.crossing_offers four)
      (sendShiftOff hu) hcross hunset
  · have hiu : c.send.iss.val < c.send.una.val := by
      have hle := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hu (UScalar.eq_of_val_eq e)
      omega
    have hss := hm.snd_sync four (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hest : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hset := (hm.agreed_sync four notSynSent).2.2.2.2.2 hest hcross
    rw [hset] at hunset
    cases hunset

section SliceTrace

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
/-- `CrossingAckCompatible` past our SYN (ISS < SND.UNA): the log is established, so a crossed
handshake is already settled. -/
theorem crossingAckCompatible_of_iss_lt {lwB : PoolProofs.Lawful iR iM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {x : Rx}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs) (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hiu : c.send.iss.val < c.send.una.val) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  exact crossingAckCompatible_of_settled ((hm.agreed_sync hft hnss).2.2.2.2.2 hestL)

/-- `CrossingAckCompatible` on a row that takes text under `TextIss`: SND.UNA = ISS only outside
ESTABLISHED (`RowsInv.syn_una_iss_sync`), so our SYN is acknowledged and the log established. -/
theorem crossingAckCompatible_of_textIss
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i c) c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c) (x : Rx) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · by_cases he : c.state = .Established
      · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
        rcases (rows.syn_una_iss_sync i c slot hft).2 heq with h0 | h0 | h0 | h0 <;>
          rw [he] at h0 <;> cases h0
      · exact absurd (hkiss he) (by omega)
  exact crossingAckCompatible_of_iss_lt env hm hest hiu

open TcpLayerTopCloseArriveAckSpec in
open TcpLayerTopFrame in
open TcpLayerTopFrame in

/-- On an open row, no position the log calls outstanding lies below SND.UNA. -/
theorem not_lt32_una_of_outstanding (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (y : UInt32)
    (hout : outstanding (sndState a p) y = true) : lt32 y (sndState a p).una = false := by
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat (sndState a p)
    c.send.una.val c.send.max.val y env.snd_una env.snd_nxt env.una_le_max
    (by have := env.flight_le; omega) hout
  rw [env.snd_una, TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have := env.flight_le
  simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]
  intro h0
  omega

end SliceTrace
end TcpLayerTopDataGeneralGo
