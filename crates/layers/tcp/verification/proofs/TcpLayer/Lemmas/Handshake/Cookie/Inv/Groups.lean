import TcpLayer.Lemmas.Handshake.Cookie.Inv.Clock
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Queue
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Due

/-!
# The host groups of `TcpTopRel` after a seated cookie confirmation

One `takeGeneral` on host `s` (relation `TcpTopRel s l h`, record logs
`cs`) seats a cookie connection on the LISTEN row `row` in slot `at_` and
takes its confirming <ACK> (RFC 4987 §3.6). It leaves the host `s'` with the
final row `c'` in the slot, owes no reply, and logs the rebuilt <SYN> `r`,
the rebuilt <SYN,ACK> `sx`, the <ACK> `y` and the <ACK>'s reactions `rest`
for the slot's record `nm`, whose last log becomes the cookie open's
`openInc inc p a r rm sx sm y ym es`.

`seated_log_fields`: the log fields of `TcpTopInv` (no wire CLOSE, no RTT
clear, every active OPEN first) after the events.

`seated_groups`: `ClockInv`, `HostQueueInv`, `NotBeforeInv` and `DueInv` of
the new host and log (the last two at the record logs with `nm`'s updated),
and the log fields. The final row's facts come from its `ProcRowOk` (the
SYN-RECEIVED go step's `synRecv_go_procRowOk` on the seated row) and from the
take: its clock is at most the host's, it is not CLOSED, not deferred
(`start_sending` clears `COLD_DEFERRED`), it owes negative advice only under
the host's flag, it keeps the listener's generation, and its reports are the
listener's with the <ACK>'s urgent report, if any. The record's HostReads and
the rows' `RowsInv` after the events are not stated here.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcRow
open TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The log fields of `TcpTopInv` after the events of a seated cookie
confirmation. -/
theorem seated_log_fields {l : List (CallsEv Msg)}
    {nm : Nat} {p : Pair Address} {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore}
    {y : Rx} {ym : RecvMore} {rest : List (CallsEv Msg)}
    (logged : OnlyLogged (toHostLog l))
    (openFirst : OpenedLog (toHostLog l))
    (stays : y.d.action ≠ .reopen)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e) :
    OnlyLogged (toHostLog (l ++ (openEvs nm p r rm sx sm y ym ++ rest))) ∧
      OpenedLog (toHostLog (l ++ (openEvs nm p r rm sx sm y ym ++ rest))) :=
  ⟨logged.appendCalls (onlyLogged_open stays hrest),
    openFirst.appendCalls (noActiveOpen_open hrest)⟩

/-- **The host groups after a seated cookie confirmation.** See the module
comment for the hypotheses. -/
theorem seated_groups
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {nm : Nat} {init : List (Inc Msg)}
    {inc : Inc Msg} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {sx : Tx}
    {sm : SendMore} {y : Rx} {ym : RecvMore} {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hnm : slotRecordId at_ row = nm)
    -- the events, at the call's clock
    (hxt : y.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv nm y.t e)
    (apart : NoneOwed l p)
    (later : y.seg.isInitialSyn = true → y.d.action = .process → y.d.activeOpen = true)
    (hno_rep : urg = none → ∀ e ∈ rest, ∀ r, e ≠ .queueReport nm y.t r)
    (hurgent_events : ∀ n, urg = some n →
      (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
        [.queueReport nm y.t (.urgent n)])
    -- the host the take leaves
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_key : s'.key = s.key)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || c'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_ck : s'.cookies = s.cookies)
    (hs'_dev : s'.device_mtu = s.device_mtu)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    -- the final row
    (hgen : c'.generation = row.generation)
    (hnow' : c'.now.val ≤ s'.clock.val)
    (hst'_cl : c'.state ≠ .Closed)
    (hdef0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hadv' : s'.advice_owed = false → c'.retrans.negative_advice_owed = false)
    (hrep_row : urg = none → c'.reports.pending = row.reports.pending ∧
      rowPendingReports c' = rowPendingReports row)
    (hurgent_row : ∀ n, urg = some n → TcpLayerTopDataGeneralGo.UrgentSet row.reports c'.reports n)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) at_ c'
      (openInc inc p a r rm sx sm y ym es))
    (wake : PersistWake s'.clock c')
    (answered : RetransmittedOnExpiry (openInc inc p a r rm sx sm y ym es).agreed
      (entries (openInc inc p a r rm sx sm y ym es).log))
    (stamps : c'.send_cold.ts_bytes_at = 0#u64)
    (waits : WindowWaits c' (openInc inc p a r rm sx sm y ym es).agreed
      (entries (openInc inc p a r rm sx sm y ym es).log)) :
    ClockInv mem laws config key cookieKey deviceMtu s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) ∧
      HostQueueInv mem laws s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) ∧
      NotBeforeInv deviceMtu mem laws s'
        (Function.update cs nm (init ++ [openInc inc p a r rm sx sm y ym es]))
        (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) ∧
      DueInv deviceMtu mem laws s'
        (Function.update cs nm (init ++ [openInc inc p a r rm sx sm y ym es]))
        (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) ∧
      OnlyLogged (toHostLog (l ++ (openEvs nm p r rm sx sm y ym ++ rest))) ∧
      OpenedLog (toHostLog (l ++ (openEvs nm p r rm sx sm y ym ++ rest))) := by
  have hclk_le : s.clock.val ≤ s'.clock.val := by rw [hs'_clk]; omega
  have matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) (slotRecordId at_ c') c'
      (openInc inc p a r rm sx sm y ym es) := by
    cases state : c'.state with
    | Closed => exact (hst'_cl state).elim
    | Listen => exact (hok.slot_wf.listener state).2.1
    | _ => exact (hok.slot_wf.connected (by rw [state]; trivial)).matched.1
  have stays : y.d.action ≠ .reopen :=
    OnlyLogged.stays_of_live matched.not_ended (m := ym) (by simp [openInc])
  exact ⟨seated_clockInv hrel.clock_inv hxt synAt synAckAt hrest apart later hs'_clk hs'_key hs'_owed
      hs'_start hs'_len hs'_turn hs'_dm hs'_da hs'_ck hs'_dev hs'_cnt hs'_other hs'_at hnow'
      hok.ecn_hold_clock hok.fresh_isn,
    seated_hostQueueInv hrel.host_queue hRows hslot hlis hnm hrest hno_rep hurgent_events
      hs'_owed hs'_start hs'_len hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other hs'_at hgen
      (hok.live_no_reset hst'_cl) hdef0 hadv' hrep_row hurgent_row,
    seated_notBefore hRows hNB hnm hclk_le hs'_cnt hs'_other hs'_at hgen hok wake,
    seated_due hRows hDue hnm hclk_le hs'_cnt hs'_other hs'_at hgen hok answered stamps waits,
    seated_log_fields hrel.only_logged hrel.opened stays hrest⟩

#print axioms seated_groups

end TcpLayerCookieInv
