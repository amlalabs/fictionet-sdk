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
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Arrive
import TcpLayer.Lemmas.Handshake.SynSent.Est.Burst
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.React.SynAckRttOff
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentEstReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts)

section RttOn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstFacts (stampedBy)
open TcpLayerTopHandshakeSynSentEstArrive (synAckSample)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The RTT inputs of `SynAckBareReact` for a `<SYN,ACK>` that agrees
Timestamps (`stampedBy c seg = true`, RFC 7323 section 3.2): with a sample
(`synAckSample`), the native estimator observes the TSval less the TSecr and
the log's RTT entry is the decision's own sample, the age below 2^31 (RFC 7323
section 4.1); with none, the native estimator stays as `begin_data` leaves it,
and the TSecr echoes no TSval this end sent less than 2^31 ms before
(`hecho`, read through `ack_timestamp_elapsed`), so no sample is owed. -/
theorem synAck_rtt_on
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool} {tv : U32}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (noProc : NoProc inc.proto)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (clock : c.now.val < seq.FAR.val)
    (silent : ∀ ack finAt, flight.Flight.sent_once eR eM c.flight c.send.iss ack finAt =
      ok flight.RESENT)
    (hon : stampedBy c seg = true)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (htime : x.t = c.now.val) (ht : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (htv : conn.Conn.tx_tsval bR bM eR eM c = ok tv)
    (hsamp : x.d.rttSampleTicks = synAckSample c seg tv)
    (htsOk : tsOkNow a' (inc.proto ++ [.received x]) = stampedBy c seg)
    (hecho : ∀ v echo, seg.stamps = some (v, echo) →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ ts, ts ≤ c.now.val ∧ c.now.val - ts < 2147483648 ∧
        UInt32.ofNat echo.val = UInt32.ofNat ts + UInt32.ofNat c.send_cold.ts_offset.val) :
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) ∧
      (rtt = none → stampedBy c seg = false → ¬ KarnSelected c ack) := by
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hissAck : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have hackMax : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
  have hackv : ack.val = c.send.iss.val + 1 := by omega
  have hs := TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match hm hst sent maxBound una
  have hacks : acksNew a' (proj (entries inc.log)) x = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_acksNew (p := inc.proto) inc.agreed a' noProc hact
      hackf
      (by rw [hs.iss, hs.una]) (by rw [hs.nxt, hs.una])
      (by rw [hackw, hs.una, hackv, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ])
  have hts : tsOkNow a' (proj (entries inc.log) ++ [.received x]) = true := htsOk.trans hon
  obtain ⟨hsome, hnone⟩ := synAck_sample h hdata valid bounded clock silent hissAck htv
  by_cases hka : c.incarnation.karn.active = true
  · have four : HasFourTuple c.state := by rw [hst]; trivial
    obtain ⟨-, hk2, i0, s0, n0, -, hget0, ht0, -, -, -⟩ := (hm.karn_sync four).1 hka
    have hle := ht _ (List.mem_of_getElem? hget0)
    simp only [Entry.time] at hle
    have sel : KarnSelected c ack := ⟨hka, by show c.karn.seq.val ≤ ack.val; omega,
      by show c.karn.sent_at.val ≤ c.now.val; rw [← htime, ← ht0]; exact hle⟩
    refine ⟨some (c.now.val - c.incarnation.karn.sent_at.val),
      Or.inr ⟨c.now.val - c.incarnation.karn.sent_at.val,
        RttProofs.sample
          { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
            retransmitted := false, timestamp_disambiguated := false },
        valid, rfl, ⟨sel.2.2, Or.inl rfl⟩, rfl, hsome sel⟩, fun r hr => ?_, (fun hn => by cases hn),
        (fun hn => by cases hn)⟩
    obtain rfl := (Option.some.inj hr).symm
    obtain ⟨hacks, i, s, n, hi, hget, hss, hcov, hdt, honce⟩ :=
      synAck_karn_witness (a' := a') hm hst sent maxBound una noProc hact hackf hackw hackv htime sel
    exact ⟨hacks, Or.inl ⟨i, s, n, hi, hget, hss, hcov, hdt, honce⟩⟩
  · have hina : c.incarnation.karn.active = false := by cases hk : c.incarnation.karn.active <;> simp_all
    have hstamps : seg.stamps.isSome = true := by
      unfold stampedBy at hon
      simp only [Bool.and_eq_true] at hon
      exact hon.2
    obtain ⟨⟨v, echo⟩, hst'⟩ := Option.isSome_iff_exists.mp hstamps
    have echoed := hnone fun sel => hka sel.1
    simp only [hon, hst'] at echoed
    by_cases hlt : (core.num.U32.wrapping_sub tv echo).val < 2147483648
    · have hticks : x.d.rttSampleTicks =
          some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val) := by
        rw [hsamp]
        unfold synAckSample
        simp only [hon, hina, Bool.not_false, Bool.and_true, hst', hlt, ↓reduceIte]
      have hval : (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val).toNat =
          (core.num.U32.wrapping_sub tv echo).val := by
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (by decide))]
      refine ⟨some (core.num.U32.wrapping_sub tv echo).val,
        Or.inr ⟨(core.num.U32.wrapping_sub tv echo).val,
          RttProofs.sample
            { sent_at := 0#u64,
              acknowledged_at := core.convert.num.FromU64U32.from (core.num.U32.wrapping_sub tv echo),
              retransmitted := false, timestamp_disambiguated := true },
          valid, rfl, ⟨Nat.zero_le _, Or.inl rfl⟩, ?_, by rw [ite_eq_left hlt] at echoed; exact echoed⟩,
        fun r hr => ?_, (fun hn => by cases hn), (fun hn => by cases hn)⟩
      · change (core.num.U32.wrapping_sub tv echo).val - 0 = _
        rw [Nat.sub_zero]
      · obtain rfl := (Option.some.inj hr).symm
        exact ⟨hacks, Or.inr ⟨hts, _, hticks, by rw [hval]; exact hlt, hval.symm⟩⟩
    · refine ⟨none, Or.inl ⟨rfl, by rw [ite_eq_right hlt] at echoed; exact echoed⟩, fun r hr => (by cases hr), fun _ => ?_,
        fun _ hoff => by rw [hon] at hoff; cases hoff⟩
      dsimp only
      intro _ _ _ _ _ _ _ _ hposs _
      have htake : (entries inc.log ++ [Entry.received x m]).take ((entries inc.log).length + 1) =
          entries inc.log ++ [Entry.received x m] :=
        List.take_of_length_le (by simp)
      have hproj : proj (entries inc.log ++ [Entry.received x m]) = inc.proto ++ [Event.received x] := by
        simp [proj, List.filterMap_append, Entry.event?]; rfl
      have hts1 : tsOkNow a' (proj ((entries inc.log ++ [Entry.received x m]).take
          ((entries inc.log).length + 1))) = true := by
        rw [htake, hproj]
        exact htsOk.trans hon
      obtain ⟨ts, hle, hage, henc⟩ := hecho v echo hst' (hposs.2 hts1)
      have elapsed := TcpLayerTopCloseArriveAckSpec.ack_timestamp_elapsed bR bM eR eM c htv henc hle
      apply hlt
      rw [elapsed, Nat.mod_eq_of_lt (by omega)]
      exact hage

/-- The RTT inputs of `SynAckBareReact` for every `<SYN,ACK>`: `synAck_rtt_off`
when it does not agree Timestamps (`stampsOff` from the SYN-SENT row's
records), `synAck_rtt_on` when it does. -/
theorem synAck_rtt
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss : U64} {cg' : congestion.Congestion}
    {rtt' dataRtt : fictionet_core.rtt.Tcp} {kact : Bool} {tv : U32}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (sent : c.send.iss.val < c.send.max.val) (maxBound : c.send.max.val ≤ c.send.iss.val + 1)
    (una : c.send.una = c.send.iss) (stampsOff : c.agreed.stamps = .Off)
    (noProc : NoProc inc.proto)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff cookie)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (h : TcpLayerTopHandshakeSynSentEstFacts.SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack
      irs nxt ours smss cg' rtt' kact after)
    (hdata : fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt)
    (valid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (clock : c.now.val < seq.FAR.val)
    (silent : ∀ ack finAt, flight.Flight.sent_once eR eM c.flight c.send.iss ack finAt =
      ok flight.RESENT)
    (ha : a' = TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift seg)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val) (htime : x.t = c.now.val)
    (ht : ∀ e ∈ entries inc.log, e.time ≤ x.t)
    (htv : conn.Conn.tx_tsval bR bM eR eM c = ok tv)
    (hsamp : x.d.rttSampleTicks = synAckSample c seg tv)
    (htsOk : tsOkNow a' (inc.proto ++ [.received x]) = stampedBy c seg)
    (hecho : stampedBy c seg = true → ∀ v echo, seg.stamps = some (v, echo) →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ ts, ts ≤ c.now.val ∧ c.now.val - ts < 2147483648 ∧
        UInt32.ofNat echo.val = UInt32.ofNat ts + UInt32.ofNat c.send_cold.ts_offset.val) :
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) ∧
      (rtt = none → stampedBy c seg = false → ¬ KarnSelected c ack) := by
  rcases Bool.eq_false_or_eq_true (stampedBy c seg) with hon | hon
  · exact synAck_rtt_on (m := m) hm hst sent maxBound una noProc good h hdata valid bounded clock silent hon hact hackf
      hackw htime ht htv hsamp htsOk (hecho hon)
  · exact synAck_rtt_off (m := m) hm hst sent maxBound una stampsOff noProc htr good h hdata valid bounded
      clock silent hon ha hact hackf hackw htime ht

end RttOn

section BareRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstFacts (stampedBy)
open TcpLayerTopHandshakeSynSentEstArrive (synAckSample SynAckBareReact)
open TcpLayerTopRowsInvPlus (RowRecords)

variable {M Bf Rn Rw Ow : Type}

/-- `SynAckBareReact` from the SYN-SENT row's records against its record's
last log: the RTT inputs by `synAck_rtt` (Timestamps off from the row reads'
`SynSentFresh`) and the SMSS cap by `synAck_smss_le_cap` (the learned path
from `RowPathCong`). -/
theorem synAck_bare_react {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize} :
    SynAckBareReact deviceMtu mem laws config key cookieKey (fun r inc => RowRecords deviceMtu (runsLaw laws) r inc) := by
  intro _ _ c _ _ net _ x m _ _ _ seg _ ack _ _ _ _ _ _ _ _ _ _ _ _ records hm hst sent maxBound una _ noProc htr hnet hroute _ _ good hf valid
    bounded table limit clock hdata ha hact hackf hsyn hrr hackw htime htsHead htv hsamp htsOk ht offset ports
  have stampsOff : c.agreed.stamps = .Off := (records.2.1.syn_sent hst).stamps_off
  obtain ⟨rtt, hobs, hsome, hnone, hsel⟩ :=
    synAck_rtt (m := m) hm hst sent maxBound una stampsOff noProc htr good hf hdata valid bounded
      clock (TcpLayerFlight.flight_sent_once_syn table limit (Nat.le_refl _)) ha hact hackf hackw htime ht htv hsamp htsOk
      (fun hon _ _ hst' recent => synAck_echo htr (offset (by
        simp only [stampedBy, Bool.and_eq_true] at hon; exact hon.1)) ports hst' htsHead htime recent)
  -- An active marker on the SYN-SENT row times our SYN: SEG.ACK reaches it and it was set by a
  -- send in the log, so no later than now; with no sample it was not active.
  have karnIdle : rtt = none → stampedBy c seg = false → c.incarnation.karn.active = false := by
    intro hn hoff
    cases hact : c.incarnation.karn.active
    · rfl
    · exfalso
      apply hsel hn hoff
      have hgood := good
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
      have four : HasFourTuple c.state := by rw [hst]; trivial
      obtain ⟨_, seqMax, i, s, n, hi, hget, hts, -⟩ := (hm.karn_sync four).1 hact
      have hle := ht _ (List.mem_of_getElem? hget)
      have hle' : s.t ≤ x.t := hle
      refine ⟨hact, ?_, ?_⟩
      · have hissAck : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
        change c.incarnation.karn.seq.val ≤ c.incarnation.send.max.val at seqMax
        change c.incarnation.send.iss.val < ack.val at hissAck
        change c.incarnation.send.max.val ≤ c.incarnation.send.iss.val + 1 at maxBound
        omega
      · have e1 : s.t = c.incarnation.karn.sent_at.val := hts
        have e2 : x.t = c.now.val := htime
        omega
  exact ⟨rtt, hobs, hsome, hnone, karnIdle,
    synAck_smss_le_cap config.receive_bytes key net hm hst records.2.2.1 hroute hnet
      (TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc noProc) hf ha hsyn hact hrr⟩

/-- **`SynAckReactOk`**: `synAck_bare_react` for every memory. -/
theorem synAckReactOk : (TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk cookieKey deviceMtu) :=
  synAck_bare_react (cookieKey := cookieKey) (deviceMtu := deviceMtu)

end BareRecords

end TcpLayerTopHandshakeSynSentEstReact

#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_rtt_on
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_rtt
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAck_bare_react
#print axioms TcpLayerTopHandshakeSynSentEstReact.synAckReactOk
