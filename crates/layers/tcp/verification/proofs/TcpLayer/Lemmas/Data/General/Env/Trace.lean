import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Acked
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The log facts of an open row (`TcpLayerTopDataGeneralEnvTrace`)

`TcpLayerTopDataGeneralEnv.EnvTrace` holds of the record's last log: the
facts about the log of an open row (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2,
CLOSE-WAIT, CLOSING or LAST-ACK) that come from its endpoint trace.

From `RowsInv`, `HostReads` and the row's match with its record's last log,
with nothing else:

* `iss_lt_max_of_slot`: SND.NXT is past the ISS. A synchronized log has our
  SYN in it (`ourSyns_ne_nil_of_synchronized`), and a row whose SND.NXT is the
  ISS has sent none (`unsent_syn_no_syns`).
* `lr_le_of_slot`: the last-record time is at most the last-segment time.
* `in_window_of_slot`, `eff_wnd_of_slot`: every window announced so far ends
  within RCV.NXT + RCV.WND (`rcv_sync`), so the in-window verdict and the
  effective window are the row's own.

* `snd_shift_of_slot`: once our SYN is acknowledged, Snd.Wind.Shift in force
  is the row's send shift.

`ts_now` and `rcv_shift` follow from `AgreedOk` once the options of the
handshake are settled. `RowMatchesInc.agreed_sync` settles them for a crossed
handshake once the connection is established. The one case it leaves open is
FIN-WAIT-1 with SND.UNA = ISS after a simultaneous open, before the peer's
<SYN,ACK> or a completing ACK: `AgreedOk` then says nothing about the shift or
Snd.TS.OK while an offer is missing, and no field of the invariant says that
our SYN offered window scaling and, with Timestamps on, that both sides
offered them. `envTrace_of_slot_of_crossingOffers` proves every field
given that fact for that case (`CrossingOffers`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralEnvTrace

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

private theorem open_of {row : conn.Conn Bf Rn}
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck) :
    HasFourTuple row.state ∧ row.state ≠ .SynSent ∧ rowPhase row = .synchronized := by
  rcases hst with h | h | h | h | h | h <;> rw [rowPhase, h] <;>
    exact ⟨trivial, (by intro hh; cases hh), rfl⟩

/-- The record's last log meets `ValidTraceUntimed`, has our SYN in it and
the peer's SYN processed. -/
private theorem slot_trace
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    ∃ net, ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net 0 inc.agreed inc.proto ∧
      ourSyns inc.proto ≠ [] ∧ (peerSyn inc.proto).isSome = true := by
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; exact (open_of hst).2.2
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 (slotRecordId i row) hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  exact ⟨net0, hvu,
    TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hm.not_ended hph,
    TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph⟩

theorem iss_lt_max_of_slot
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hslot : SlotSome mem s i row)
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    row.send.iss.val < row.send.max.val := by
  obtain ⟨hft, -, -⟩ := open_of hst
  obtain ⟨-, -, hsyns, -⟩ := slot_trace hR hst hlast hm
  have hY := (hRows.slot_wf i row hslot).connected
  obtain ⟨-, hiss_una, huna_nxt, hnxt_max, -⟩ := hY hft
  by_contra hge
  exact hsyns (hm.unsent_syn_no_syns hft (by omega)).1

theorem lr_le_of_slot
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    ∀ tc, tsState inc.agreed inc.proto = some tc → tc.lastRecordMs ≤ tc.lastSegmentMs := by
  obtain ⟨_, hvu, -, -⟩ := slot_trace hR hst hlast hm
  intro tc htc
  exact (TcpLayerTopDataProcRecvOk.tsState_lastRecord_le_lastSegment _ _ hvu.2.2.2.2.2.2.1 tc htc).1

/-- Every window announced so far, read at RCV.NXT, starts there and is at
most RCV.WND wide (`rcv_sync`). -/
private theorem remaining_le
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    ∀ sa ∈ sentAcks inc.agreed inc.proto, ∀ w, remainingWindow (rxRcvNxt row) sa = some w →
      w.1 = rxRcvNxt row ∧ w.2 ≤ rxRcvWnd row := by
  obtain ⟨hft, hnss, -⟩ := open_of hst
  obtain ⟨-, -, -, -, -, -, -, hrem, -⟩ := hm.rcv_sync hft hnss
  exact hrem

theorem in_window_of_slot
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    ∀ s, InWindowOkFlags true true
      { rcvNxt := rxRcvNxt row, rcvWnd := rxRcvWnd row, sentAcks := sentAcks inc.agreed inc.proto }
      s (rxInWin row s) := fun s =>
  TcpLayerTopDataProcRecvOk.inWindowOk_of_remainingWindow_le _ s (remaining_le hst hm)

theorem eff_wnd_of_slot
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc) :
    ∀ x : Rx, x.d.rcvNxt = rxRcvNxt row → x.d.rcvWnd = rxRcvWnd row →
      effectiveRcvWnd inc.agreed inc.proto x = rxRcvWnd row := by
  intro x hn hw
  rw [← hw]
  apply TcpLayerTopDataProcRecvOk.effectiveRcvWnd_eq_of_remainingWindow_le
  rw [hn, hw]
  exact remaining_le hst hm

/-- `ts_now` and `rcv_shift`, given `CrossingOffers` for the case the
invariant leaves open. -/
theorem ts_now_rcv_shift_of_slot_of_crossingOffers
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hslot : SlotSome mem s i row)
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hco : CrossingOffers row inc.agreed inc.proto) :
    tsOkNow inc.agreed inc.proto = rxTsOn row ∧
      rcvShiftNow inc.agreed inc.proto = row.agreed.receive_shift.val := by
  obtain ⟨hft, hnss, -⟩ := open_of hst
  obtain ⟨net0, hvu, hsyns, hps⟩ := slot_trace hR hst hlast hm
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    rw [hps]
    cases h : ourSyns inc.proto with
    | nil => exact absurd h hsyns
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h; rw [h] at hps; simp [peerSyn, rxs] at hps)
  obtain ⟨hws, hts⟩ := hAg.2 hhs
  obtain ⟨-, hag_rcv, -, hag_ts, -, hag_set⟩ := hm.agreed_sync hft hnss
  -- Not settled while crossed: then not established, the case of `CrossingOffers`.
  have hopen : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = false →
      established inc.agreed inc.proto = false := by
    intro hcs hset
    cases he : established inc.agreed inc.proto
    · rfl
    · have := hag_set he hcs; rw [hset] at this; cases this
  refine ⟨?_, ?_⟩
  · have hon : rxTsOn row = inc.agreed.tsOk := by unfold rxTsOn; exact hag_ts.symm
    rw [hon]
    unfold tsOkNow
    rw [hhs, Bool.true_and]
    cases htk : inc.agreed.tsOk
    · simp
    · simp only [Bool.true_and]
      cases hcs : crossingSyns inc.proto
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hts
        rcases hts with ⟨hf, -⟩ | ⟨-, hth, hou⟩
        · rw [htk] at hf; cases hf
        · rw [hth, hou]; rfl
      · simp only [hcs, ↓reduceIte] at hts
        cases hb : ((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
            (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty))
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hts
          cases hset : crossingOptionsSettled inc.proto
          · have hst_on : row.agreed.stamps = .On := by
              cases hs : row.agreed.stamps with
              | On => rfl
              | Off => rw [hs, htk] at hag_ts; cases hag_ts
            obtain ⟨h1, h2⟩ := (hco (hopen hcs hset) hcs hset).2 hst_on
            rw [h1, h2] at hb; cases hb
          · simp only [hset, ↓reduceIte] at hts; rw [htk] at hts; cases hts
        · rfl
  · unfold rcvShiftNow
    rw [hhs, Bool.true_and]
    by_cases hw : windowScaleSeen inc.proto = true
    · simp only [hw, ↓reduceIte]; exact hag_rcv
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      cases hcs : crossingSyns inc.proto
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hws
        rcases hws with ⟨⟨h0, -⟩, -⟩ | ⟨-, ⟨ps, hps', sc, hsc, -⟩, hours⟩
        · rw [← hag_rcv, h0]
        · exfalso
          apply hw
          unfold windowScaleSeen
          rw [Bool.and_eq_true]
          exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps', by cases h : ps.wsValues <;> simp_all⟩⟩
      · simp only [hcs, hw, Bool.false_eq_true, ↓reduceIte] at hws
        cases hset : crossingOptionsSettled inc.proto
        · -- Our SYN offered scaling and scaling is not seen, so the peer
          -- offered none: scaling is off and the shift is 0.
          have hours := (hco (hopen hcs hset) hcs hset).1
          have hpeer : ¬ (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true := by
            intro hpeer; apply hw; unfold windowScaleSeen; rw [hours, hpeer]; rfl
          have hoff : row.agreed.scaling = .Off := by
            cases hsc : row.agreed.scaling with
            | On => exact absurd (any_of_peerWsOffered ((hm.agreed_scaling_sync hft hnss).1.mp hsc)) hpeer
            | Off => rfl
          have h := hRows.receive_shift_sync i row hslot hft
          rw [hoff] at h
          rcases hst with h' | h' | h' | h' | h' | h' <;> rw [h'] at h <;> exact h.symm
        · simp only [hset, ↓reduceIte] at hws; rw [← hag_rcv, hws.1]

/-- Snd.Wind.Shift in force is the row's send shift once our SYN is
acknowledged: the connection is then established, so a crossed handshake has
settled its options (`agreed_sync`) and `AgreedOk` fixes the shift
(`TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled`). -/
theorem snd_shift_of_slot
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hsa : row.send.iss.val < row.send.una.val) (hum : row.send.una.val ≤ row.send.max.val) :
    sndShiftNow inc.agreed inc.proto = row.agreed.send_shift.val := by
  obtain ⟨hft, hnss, -⟩ := open_of hst
  obtain ⟨net0, hvu, hsyns, hps⟩ := slot_trace hR hst hlast hm
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    rw [hps]
    cases h : ourSyns inc.proto with
    | nil => exact absurd h hsyns
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h; rw [h] at hps; simp [peerSyn, rxs] at hps)
  obtain ⟨-, -, hag_snd, -, -, hag_set⟩ := hm.agreed_sync hft hnss
  have hest : established inc.agreed inc.proto = true := by
    obtain ⟨-, -, -, hsa', -⟩ := hm.snd_sync hft (by omega)
    unfold established
    rw [hps, hsa', decide_eq_true hsa]
    rfl
  exact (TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled hAg hhs
    (hag_set hest)).2.1.trans hag_snd

/-- The log facts of an open row, from the invariant and the endpoint trace,
given `CrossingOffers` for the one case the invariant leaves open. -/
theorem envTrace_of_slot_of_crossingOffers
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hslot : SlotSome mem s i row)
    (hst : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hco : CrossingOffers row inc.agreed inc.proto) :
    TcpLayerTopDataGeneralEnv.EnvTrace (bufLaw laws) row inc.agreed inc.proto :=
  have hts := ts_now_rcv_shift_of_slot_of_crossingOffers hRows hR hslot hst hlast hm hco
  have sent := iss_lt_max_of_slot hRows hR hslot hst hlast hm
  { ts_now := hts.1
    lr_le := lr_le_of_slot hR hst hlast hm
    in_window := in_window_of_slot hst hm
    eff_wnd := eff_wnd_of_slot hst hm
    rcv_shift := hts.2
    iss_lt_max := sent
    acked := acked_of_slot hRows hR hslot hst hlast hm sent }

#print axioms iss_lt_max_of_slot
#print axioms lr_le_of_slot
#print axioms in_window_of_slot
#print axioms eff_wnd_of_slot
#print axioms ts_now_rcv_shift_of_slot_of_crossingOffers
#print axioms envTrace_of_slot_of_crossingOffers
#print axioms snd_shift_of_slot

end TcpLayerTopDataGeneralEnvTrace
