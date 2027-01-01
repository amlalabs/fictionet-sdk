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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Est.Host
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the row-level half of the host step

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: the record of a SYN-SENT
row takes a processed `<SYN,ACK>` with no URG (`.received x`), an RTT sample
when there is one and the congestion values (`estTail`), read from then on
under the `Agreed` `a'` the `<SYN,ACK>` fixes (`synAckInc`).

`synAck_procOut`: the `ProcOut` of that arrival
(`TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out` takes it to the
host step): the host's reading (`synAck_hostReads`), our SYNs agreeing
on window scaling (`crossing_syns`), the ACK deadlines
(`crossing_acks`: no earlier received segment needs an ACK, and this one is
not yet due), and the row facts the native steps give. `hok` is the
`ProcRowOk` of the new row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed)
open TcpLayerTopDataGeneralGoReact (reactCall toHostLog_reactCalls)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The host events after the `<SYN,ACK>`'s: its reactions on record `nm`. -/
def synAckRest (nm t : Nat) (rtt : Option Nat) (cg : CongestionVars) : List (CallsEv Msg) :=
  (estTail Msg t rtt cg none).map (reactCall nm)

variable {M Bf Rn Rw Ow : Type}

/-- The `ProcOut` of a processed `<SYN,ACK>` with no URG on a SYN-SENT row's
record; the row goes to ESTABLISHED, or to CLOSE-WAIT when the segment's FIN
is taken (RFC 9293 section 3.10.7.4, eighth check). -/
theorem synAck_procOut
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    (a' : Agreed)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : slotRecordId at_ row ∈ names (toHostLog l))
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hnp : NoProc inc.proto)
    (hend : ended inc.proto = false)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hact : x.d.action = .process) (values : TcpLayerTopInv.FirstOf a' x.seg)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l))
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (cookie := inc.own.any Ev.isRebuilt))
    (hxt : x.t = t)
    (hours : crossingSyns inc.proto = false →
      ∀ s1 ∈ ourSyns inc.proto, ∀ s2 ∈ ourSyns inc.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hgen : after.generation = row.generation) (hends : after.ends = row.ends)
    (hstate : after.state = .Established ∨ after.state = .CloseWait) (hnow : after.now.val = t)
    (step : TcpEffect.TimerStep after { row with now := after.now })
    (hdeferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hreports : after.reports = row.reports)
    (hadvice : after.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckRest (slotRecordId at_ row) x.t rtt cg)
      at_ after (synAckInc inc a' x m rtt cg none))
    (est : TcpLayerTopRowRecovery.RtoEst after (synAckInc inc a' x m rtt cg none))
    (hsettle : after.agreed.stamps = .Off → after.karn.active = false → row.karn.active = true →
      ∃ r, rtt = some r) :
    TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ row after init inc x m
      (synAckRest (slotRecordId at_ row) x.t rtt cg) (synAckInc inc a' x m rtt cg none) none := by
  exact {
    time := hxt
    taken := hact
    rest_internal := by
      intro e he
      obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      refine Or.inl ⟨en, rfl, (TcpLayerTopHandshakeSynSentEstHost.estTail_react x.t rtt cg none en hen).2, ?_⟩
      cases rtt <;> simp only [estTail, List.nil_append, List.append_nil, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at hen
      · subst hen; exact Or.inl ⟨_, _, rfl⟩
      · rcases hen with rfl | rfl
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
        · exact Or.inl ⟨_, _, rfl⟩
    rest_reports := by
      intro e he r hr
      obtain ⟨en, -, rfl⟩ := List.mem_map.mp he
      simp [reactCall] at hr
    rest_urgent := fun n hn => by cases hn
    reads := TcpLayerTopHandshakeSynSentEstHost.synAck_hostReads a' hR hnm hcs hstart hnp hend hph
      htime hact (toHostLog_reactCalls _ _) hfits hdispatch complete (fun n hn => by exact_flag (htr n hn))
    carried := rfl
    agreed := fun hs => absurd hs
      (by rw [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp]; simp)
    takesFirst := fun none_ => by rw [synAckInc_proto]; exact .of_arrival none_ values
    syns := by
      rw [synAckInc_proto]
      exact TcpLayerTopHandshakeSynSentCrossingStep.crossing_syns hnp x hours
    acks := fun _ => by
      rw [synAckInc_proto, synAckInc_agreed]
      obtain ⟨hdeadlines, hsent⟩ := TcpLayerTopHandshakeSynSentCrossingStep.crossing_acks _ _ _ hnp x t hxt
      exact ⟨hdeadlines, fun idx r hi hn hle => Or.inl (hsent idx r hi hn hle)⟩
    gen := hgen
    ends := hends
    not_closed := by rcases hstate with h | h <;> rw [h] <;> intro h' <;> cases h'
    not_listen := by rcases hstate with h | h <;> rw [h] <;> intro h' <;> cases h'
    now_eq := hnow
    timer := step
    deferred := hdeferred
    reports_none := fun _ => ⟨by rw [hreports], by unfold rowPendingReports; rw [hreports]⟩
    reports_some := fun n hn => by cases hn
    advice := hadvice
    ok := hok
    rto_est := est
    burst := by
      refine ⟨TcpLayerTopHandshakeEstRxTrace.estTail Msg x.t rtt cg none, ?_, ?_⟩
      · rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
          TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons]
      · intro e he
        simp only [TcpLayerTopHandshakeEstRxTrace.estTail, List.mem_append, List.mem_singleton] at he
        rcases he with (he | he) | he
        · cases rtt with
          | none => simp at he
          | some r => exact Or.inl ⟨x.t, r, List.mem_singleton.mp he⟩
        · exact Or.inr (Or.inr (Or.inl ⟨x.t, cg, he⟩))
        · simp at he
    karn_settle := by
      intro off cleared act _ _ es hes
      obtain ⟨r, hr⟩ := hsettle off cleared act
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
        TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at hes
      have h2 := List.append_cancel_left hes
      injection h2 with _ h3
      subst h3
      refine ⟨.rtt x.t r, ?_, Or.inl ⟨_, _, rfl⟩⟩
      simp [TcpLayerTopHandshakeEstRxTrace.estTail, hr]
    loss_una := by
      intro es hes t y hy
      rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries,
        TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at hes
      have h2 := List.append_cancel_left hes
      injection h2 with _ h3
      subst h3
      cases rtt <;> cases (none : Option Nat) <;> simp [TcpLayerTopHandshakeEstRxTrace.estTail] at hy
 }
end TcpLayerTopHandshakeSynSentEstOut

#print axioms TcpLayerTopHandshakeSynSentEstOut.synAck_procOut
