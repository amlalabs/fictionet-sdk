import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Re.RelOfSlotReincarnateWithRecords
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickFrameLog
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickFrameRe

variable {cookieKey : Option TcpCookieKey}

section

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem rel_of_slot_reincarnate_fit {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    {recordsFit : (Nat → List (Inc Msg)) → Prop}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hreset : row'.reset = row.reset)
    (hst_old : row.state = .SynReceived)
    (hst_new : row'.state = .Listen ∨ row'.state = .TimeWait ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hwire : NoWireClose (toHostLog es))
    (hwire_nrc : NoRttClearLog (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val)
    (hsilent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [])
    (htime : ∀ e ∈ es, e.time = some s.clock.val)
    (howed : ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    (hnew : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s cs l →
      SlotInv laws config key cookieKey cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∃ cs' ie cn,
        ReincarnationHistory (toHostLog l) (toHostLog es) cs cs' (slotRecordId at_ row) ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∀ c ∈ cs' (slotRecordId at_ row),
          c ∈ (cs (slotRecordId at_ row)).dropLast ∨ c = ie ∨ c = cn) ∧
        IncFacts ie ∧ IncFacts cn ∧
        SlotInv laws config key cookieKey cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        ClosedIncOk config key cookieKey (l ++ es) (slotRecordId at_ row) ie ∧
        (row'.state ≠ .Closed →
          RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' cn) ∧
        (row'.state = .Closed → ClosedIncOk config key cookieKey (l ++ es) (slotRecordId at_ row) cn) ∧
        recordsFit cs')
    (hdtw : TcpLayerTopInv.DeferredTwLive s.deferred_at row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive s.deferred_at row' := by dtw_step_at)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey (s') cs' (l ++ es) ∧
      NotBeforeInv mem laws (s') cs' (l ++ es) ∧
      DueInv mem laws (s') cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧ recordsFit cs' := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have before := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  obtain ⟨postCs, ie, cn, history, f1, f2, f3, f4, f5, f6, f7, f8, f9, fitted⟩ := hnew cs hR hRows before
  have fixed := rel_of_slot_reincarnate_with_records (cs' := postCs) (ie := ie) (cn := cn)
    hRel hR hRows hnb hdueBefore hslot hup hro hao hgen hends hbound hreset hst_old hst_new
    hdefer hhost hwire hwire_nrc hxopen hxtime hsilent htime howed hprs hpend
    history ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
  exact ⟨fixed.1, postCs, fixed.2.1, fixed.2.2.1, fixed.2.2.2.1, fixed.2.2.2.2.1,
    fixed.2.2.2.2.2, fitted⟩

theorem rel_of_slot_reincarnate {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {es : List (CallsEv Msg)} {xs : List (Tagged Msg)}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hup : SlotUpdate mem s s' at_ row')
    (hro : s.reports_owed = true → s'.reports_owed = true)
    (hao : s.advice_owed = true → s'.advice_owed = true)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hreset : row'.reset = row.reset)
    (hst_old : row.state = .SynReceived)
    (hst_new : row'.state = .Listen ∨ row'.state = .TimeWait ∨ row'.state = .Closed)
    (hdefer : row'.state ≠ .Closed → (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0)
    (hhost : toHostLog es = xs.map (HostEv.conn (slotRecordId at_ row)))
    (hwire : NoWireClose (toHostLog es))
    (hwire_nrc : NoRttClearLog (toHostLog es))
    (hxopen : ∀ x ∈ xs, x.ev.isOpen = false)
    (hxtime : ∀ x ∈ xs, x.ev.time = some s.clock.val)
    (hsilent : ∀ e ∈ es, e.below = [] ∧ e.above = [] ∧ e.up = [] ∧ e.down = [])
    (htime : ∀ e ∈ es, e.time = some s.clock.val)
    (howed : ∀ st, ∀ e ∈ es, owedStep st e = some st)
    (hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (slotRecordId at_ row, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔
          (((n, r) ∈ prs ∧ n ≠ slotRecordId at_ row) ∨
            (n = slotRecordId at_ row ∧ r ∈ rowPendingReports row')))
    (hpend : row'.reports.pending = true ↔ rowPendingReports row' ≠ [])
    (hnew : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s cs l →
      SlotInv laws config key cookieKey cs l s.clock s.reports_owed s.advice_owed at_ row →
      ∃ cs' ie cn,
        ReincarnationHistory (toHostLog l) (toHostLog es) cs cs' (slotRecordId at_ row) ∧
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        (∀ c ∈ cs' (slotRecordId at_ row),
          c ∈ (cs (slotRecordId at_ row)).dropLast ∨ c = ie ∨ c = cn) ∧
        IncFacts ie ∧ IncFacts cn ∧
        SlotInv laws config key cookieKey cs' (l ++ es) s'.clock s'.reports_owed s'.advice_owed at_ row' ∧
        ClosedIncOk config key cookieKey (l ++ es) (slotRecordId at_ row) ie ∧
        (row'.state ≠ .Closed →
          RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' cn) ∧
        (row'.state = .Closed → ClosedIncOk config key cookieKey (l ++ es) (slotRecordId at_ row) cn))
    (hdtw : TcpLayerTopInv.DeferredTwLive s.deferred_at row → row'.state ≠ .Closed →
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TcpLayerTopInv.DeferredTwLive s.deferred_at row' := by dtw_step_at)
    [noCookie : NoCookieKey cookieKey] :
    TcpTopRel mem laws config key cookieKey s' (l ++ es) h ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey (s') cs' (l ++ es) ∧
      NotBeforeInv mem laws (s') cs' (l ++ es) ∧
      DueInv mem laws (s') cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n  := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨rel, postCs, reads, rows, notBefore, due, off, _⟩ :=
    rel_of_slot_reincarnate_fit (recordsFit := fun _ => True) hRel hR hRows hnb hdueBefore hslot
      hup hro hao hgen hends hbound hreset hst_old hst_new hdefer hhost hwire hwire_nrc hxopen
      hxtime hsilent htime howed hprs hpend (fun cs0 r0 w0 i0 => by
        obtain ⟨postCs, ie, cn, facts⟩ := hnew cs0 r0 w0 i0
        obtain ⟨history, reads, other, members, endedFacts, nextFacts, selected, closed, live, closedNext⟩ := facts
        exact ⟨postCs, ie, cn, history, reads, other, members, endedFacts, nextFacts, selected,
          closed, live, closedNext, trivial⟩)
  exact ⟨rel, postCs, reads, rows, notBefore, due, off⟩

#print axioms rel_of_slot_reincarnate_fit

#print axioms rel_of_slot_reincarnate

end
end TcpLayerTopTimersTickFrameRe
