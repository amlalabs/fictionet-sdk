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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseInc

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseRel

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem tick_close_rel [noCookie : NoCookieKey cookieKey] {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool} {cause : CloseCause} {r : Report} {crRow : conn.CloseReport}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l)
    (oldDue : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hft : HasFourTuple row.state)
    (hgen : row1.generation = row.generation)
    (hends : row1.ends = row.ends)
    (hbound : row1.bound = row.bound)
    (hreset : row1.reset = row.reset)
    (hst : row1.state = .Closed)
    (hcr : CloseReportOf crRow r)
    (hclose : row1.reports.close = crRow)
    (hpend : row1.reports.pending = true)
    (hurg : row1.reports.urgent = row.reports.urgent)
    (hurgr : row1.reports.urgent_remaining = row.reports.urgent_remaining)
    (hicmp : row1.reports.icmp = row.reports.icmp)
    (habandoned : row1.reports.abandoned = row.reports.abandoned)
    (hr1 : row1.reports.r1 = (row.reports.r1 || fresh))
    (hcause : cause ≠ .toListenTimeout)
    (notHard : ∀ passive, cause ≠ .hardIcmp passive)
    (notHandOff : cause ≠ .handOff)
    (hslot1 : ∀ cs, SlotInv laws config key cookieKey cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∀ (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg)),
        SlotInv laws config key cookieKey cs' l' s.clock (row1.reports.pending || s.reports_owed)
          (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1)
    (hrfc : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg) (net : Network),
      SlotInv laws config key cookieKey cs l s.clock s.reports_owed s.advice_owed at_ row →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) →
      (∀ x ∈ entries inc.log, x.time ≤ now.val) →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened
        (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)
        inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
      RetransmittedOnExpiry inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r) ∧
      ActiveOpenSentOk net inc.agreed
        (entries inc.log ++ closeEntries now.val adv fresh expired cause r)) :
    TcpTopRel mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨hRel', hAt, hOwn, cs', hR', hRows', hnb', hdue', hne, _⟩ :=
    tick_close_rel_of_cs hRel hR hRows oldNotBefore oldDue hnow hslot hmut hft
      hgen hends hbound hreset hst hcr hclose hpend hurg hurgr hicmp habandoned hr1 hcause notHard notHandOff hslot1 (hrfc cs)
  exact ⟨hRel', hAt, hOwn, cs', hR', hRows', hnb', hdue', hne⟩

#print axioms tick_close_rel

end
end TcpLayerTopTimersTickCloseRel
