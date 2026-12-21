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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Ended
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Effect.Output.RetransmitTimeout

/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenLog`): the LISTEN log after an R2 return

RFC 9293 section 3.10.7.4: a passively opened SYN-RECEIVED connection returns to LISTEN. After
the R2 timeout ends the current log (`endIncListen`). The next log is
`listenAfter inc`, carrying the log as it was in LISTEN with the listener settings
made since (`listenCarried`), no own events yet.

* `listenCarried_append_entries`: entries that are no user call and send or receive nothing,
  appended past `Phase.start`, leave `listenCarried` as it was.
* `listenCarried_endIncListen`: the ended log carries back the listener history.
* `follows_listenAfter_listen`, `incOk_listenAfter`, `startClean_endIncListen`, `incFacts_listenAfter`:
  the next log follows the ended one, is correct for its pair, and the per-log facts.
* `listenRow_r1_match`: the row `listen_again` makes from the row with the R1 marks matches
  `listenAfter inc` (`RowMatchesInc`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickReads (extendMany_log)
open TcpLayerTopTimersTickFrameRe (IncFacts)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow listenRow_match_of)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickReturnListenLog

/-- The record's next log after an R2 return to LISTEN. -/
def listenAfter (c : Inc Msg) : Inc Msg where
  start := .listen
  agreed := c.agreed
  carried := listenCarried c.agreed c.log
  own := []
  pair := c.pair

/-- Entries that are no user call and send or receive nothing, appended past `Phase.start`,
leave what a return to LISTEN carries as it was. -/
theorem listenCarried_append_entries {M : Type} (a : Agreed) (es : List (Entry M)) :
    ∀ (lg : List (Ev M)), phase a (proj (entries lg)) ≠ .start →
    (∀ e ∈ es, ∀ t c, e ≠ .user t c) →
    (∀ e ∈ es, ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) →
    listenCarried a (lg ++ es.map Ev.entry) = listenCarried a lg := by
  induction es with
  | nil => intro lg _ _ _; simp
  | cons e rest ih =>
    intro lg hns hnu hnt
    have he : e ∈ e :: rest := List.mem_cons_self
    have h1 := TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart a lg e hns
      (hnu e he) (hnt e he)
    have hph : phase a (proj (entries (lg ++ [.entry e]))) = phase a (proj (entries lg)) := by
      rw [TcpLayerTopTimersTickRfc.entries_snoc_entry, TcpLayerTopDataRfc.proj_append]
      unfold proj
      simp only [List.filterMap_cons, List.filterMap_nil]
      cases hev : e.event? with
      | none => simp
      | some ev =>
        exact TcpLayerTopTimersTickShared.phase_snoc_nonTxRx a _ ev (hnt e he ev hev)
    have h2 := ih (lg ++ [.entry e]) (by rw [hph]; exact hns)
      (fun e' he' => hnu e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hnt e' (List.mem_cons_of_mem _ he'))
    rw [List.map_cons, show lg ++ Ev.entry e :: rest.map Ev.entry =
      (lg ++ [.entry e]) ++ rest.map Ev.entry by simp, h2, h1]

theorem retListenAll_quiet (t : Nat) (fresh : Bool) (abandoned : Option Nat) :
    (∀ e ∈ TcpLayerTopTimersTickReturnEnded.retListenAll t fresh abandoned, ∀ t' c, e ≠ .user t' c) ∧
    (∀ e ∈ TcpLayerTopTimersTickReturnEnded.retListenAll t fresh abandoned, ∀ ev, e.event? = some ev →
      (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) := by
  constructor
  · intro e he t' c h
    subst h
    rcases TcpLayerTopTimersTickReturnEnded.retListenAll_close t fresh abandoned _ he with
      h | ⟨_, h⟩ | ⟨_, h⟩ | h | h <;> cases h
  · intro e he ev hev
    rcases TcpLayerTopTimersTickReturnEnded.retListenAll_close t fresh abandoned e he with
      rfl | ⟨c, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl <;> simp [Entry.event?] at hev
    subst hev
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem listenCarried_endIncListen (c : Inc Msg) (t : Nat) (fresh : Bool) (abandoned : Option Nat)
    (hph : phase c.agreed c.proto ≠ .start) :
    listenCarried c.agreed (TcpLayerTopTimersTickReturnEnded.endIncListen c t fresh abandoned).log =
      listenCarried c.agreed c.log := by
  unfold TcpLayerTopTimersTickReturnEnded.endIncListen
  rw [extendMany_log]
  exact listenCarried_append_entries c.agreed _ c.log hph
    (retListenAll_quiet t fresh abandoned).1 (retListenAll_quiet t fresh abandoned).2

theorem startClean_endIncListen (c : Inc Msg) (t : Nat) (fresh : Bool) (abandoned : Option Nat)
    (hph : phase c.agreed c.proto ≠ .start)
    (hlc : proj (entries (listenCarried c.agreed c.log)) = []) :
    proj (entries (startPrefix (TcpLayerTopTimersTickReturnEnded.endIncListen c t fresh abandoned).agreed
      (TcpLayerTopTimersTickReturnEnded.endIncListen c t fresh abandoned).log)) = [] := by
  rw [← listenCarried_endIncListen c t fresh abandoned hph, Uniq.proj_listenCarried] at hlc
  exact hlc

theorem follows_listenAfter_listen (before : Option (Conn Msg)) (c : Inc Msg)
    (t : Nat) (fresh : Bool) (abandoned : Option Nat)
    (hph : phase c.agreed c.proto ≠ .start) :
    Follows before (TcpLayerTopTimersTickReturnEnded.endIncListen c t fresh abandoned).toConn
      (listenAfter c).toConn := by
  have hproto := TcpLayerTopTimersTickReturnEnded.proto_endIncListen c t fresh abandoned
  refine ⟨?_, ?_, ?_⟩
  · show ended (TcpLayerTopTimersTickReturnEnded.endIncListen c t fresh abandoned).proto = true
    rw [hproto]; exact TcpLayerTopHandshakeReclaim.ended_snoc_closed _ _ _
  · left
    show Start.listen = _
    symm
    apply nextStart_of_listen_timeout
    rw [hproto, List.getLast?_concat]
  · show (listenAfter c).carried =
        listenCarried c.agreed (TcpLayerTopTimersTickReturnEnded.endIncListen c t fresh abandoned).log
    rw [listenCarried_endIncListen c t fresh abandoned hph]
    rfl

section

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The LISTEN log is correct for its pair: what it carries is the LISTEN log
`RowMatchesInc.syn_recv_listen_carried` keeps. -/
theorem incOk_listenAfter {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (hnet : network inc.pair = some net)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    (listenAfter inc).Ok cfgOf secret 0 tcpEndpointConfig := by
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨-, -, -, -, -, -, hetu⟩ := hf
  refine ⟨net, hnet, fun e he => by simp [listenAfter] at he, ?_⟩
  show EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
    (entries (listenCarried inc.agreed inc.log ++ [])) false
  rw [List.append_nil]
  exact (hetu Secret cfgOf secret net inc.agreed timestamps hv0 hloc).1

/-- The native R2 LISTEN return carries the existing passive listener log.
The timeout checks R2 and the actual no-FIN return predicate before writing
the listener. -/
theorem listenAfter_of_r2 {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (state : row.state = .SynReceived)
    (passive : row.opened = conn.Opened.Passive)
    (noFin : row.incarnation.send.fin = conn.Fin.None)
    {now elapsed : U64} {returned : conn.Conn Bf Rn}
    (elapsedRead : seq.sub0 now
      (TcpLayerRetransmitTimeout.since (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row))) =
      ok elapsed)
    (reached : TcpLayerRetransmitTimeout.r2Due
      (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row)) elapsed = true)
    (returnedRead : arrive.Conn.passive_back_to_listen bR bM eR eM
      (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row))) =
      ok returned)
    (networkRead : network inc.pair = some net)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (valid : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (localAddress : ∀ a, boundToAddr row.bound = some a → net.localAddress = a) :
    output.Conn.retransmit_timeout bR bM eR eM row now = ok returned ∧
      (listenAfter inc).Ok cfgOf secret 0 tcpEndpointConfig := by
  have back : arrive.Conn.returns_to_listen bR bM eR eM
      (TcpLayerRetransmitTimeout.advised (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled row))) =
      ok true := by
    rw [TcpLayerReturnsToListen.returns_to_listen_eq]
    exact congrArg Result.ok ((TcpLayerReturnsToListen.returnsToListen_iff _).mpr ⟨passive, noFin⟩)
  exact ⟨(TcpLayerRetransmitTimeout.retransmit_timeout_effect bR bM eR eM row now returned).mpr
      (.listen (TcpLayerTopTimersTickRto.clearLimitedTransmit_run bR bM eR eM (TcpLayerRetransmitTimeout.retransmitCancelled row))
        elapsedRead reached state back returnedRead),
    incOk_listenAfter cfgOf secret net matched state passive networkRead timestamps valid localAddress⟩

/-- The per-log facts `RowsInv` asks of the LISTEN log. -/
theorem incFacts_listenAfter
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive) :
    IncFacts (listenAfter inc) := by
  have hf := hm.syn_recv_listen_carried hst hop
  dsimp only at hf
  obtain ⟨_, _, _, hproj, _, hall, _⟩ := hf
  have hproto : (listenAfter inc).proto = [] := by
    show proj (entries (listenCarried inc.agreed inc.log ++ [])) = []
    rw [List.append_nil]; exact hproj
  refine ⟨fun y m0 hcar => ?_, fun _ => ?_, fun _ => ?_⟩
  · have hmem : Entry.received y m0 ∈ entries (listenCarried inc.agreed inc.log) := by
      have hc : (listenAfter inc).carried = listenCarried inc.agreed inc.log := rfl
      obtain ⟨initial, split⟩ := List.getLast?_eq_some_iff.mp hcar.2
      rw [← hc, split, TcpLayerTopDataRfc.entries_append]
      simp [entries]
    exact (hall _ hmem).elim
  · show proj (entries (startPrefix inc.agreed (listenCarried inc.agreed inc.log ++ []))) = []
    rw [List.append_nil, Uniq.startPrefix_proj_eq_takeWhile, hproj]
    rfl
  · rw [hproto]
    exact ⟨fun s1 hs1 => by simp [ourSyns, txs] at hs1,
      fun s1 hs1 => by simp [peerSyns, rxs, withPrefix, withPrefixAux] at hs1⟩

/-- The row `listen_again` makes from the row with the R1 marks matches the LISTEN log. -/
theorem listenRow_r1_match {l' : List (CallsEv Msg)} {rowI : conn.Conn Bf Rn}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm rowI inc) (hst : rowI.state = .SynReceived)
    (hop : rowI.opened = conn.Opened.Passive)
    (rs : conn.ReopenState) (cm : U8)
    (hnames : nm ∈ names (toHostLog l'))
    (hawait : awaitsAt nm (toHostLog l') =
      some ⟨boundToAddr rowI.bound, UInt16.ofNat rowI.ends.local_port.val, none⟩)
    {Secret : Type} (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (timestamps : (cfgOf secret).timestampsForNew = tcpEndpointConfig.timestampsForNew)
    (hv0 : ValidTraceUntimed cfgOf secret net 0 inc.agreed [])
    (hloc : ∀ a, boundToAddr rowI.bound = some a → net.localAddress = a) :
    RowMatchesInc deviceMtu lwB lwE l' nm
      (listenRow { (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled rowI)) with
        incarnation.retrans := { rowI.incarnation.retrans with
          retransmissions := TcpLayerTopTimersTickRto.rtoExpiryCount rowI,
          r1_advised := true, negative_advice_owed := true },
        reports := TcpLayerPassiveBackToListen.abandonedReports
          (TcpLayerTopTimersTickReturnRows.r1Reports rowI) (UScalar.cast .U64 rowI.send_buffer.len),
        incarnation.cold_mask := cm } rs) (listenAfter inc) := by
  have h0 := listenRow_match_of (d := listenAfter inc) hm hst hop rfl rfl rfl rfl rs hnames
    hawait cfgOf secret net timestamps hv0 hloc
  exact { h0 with
    cong_sync := fun impossible => False.elim impossible
    cubic_sync := fun impossible => False.elim impossible
    probe_at_sync := (by
        have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inr hst)
        exact TcpLayerTopFrame.probeAt_far hfar (fun hf _ => by cases hf))
    retrans_sync := fun impossible => False.elim impossible }

end

end TcpLayerTopTimersTickReturnListenLog
