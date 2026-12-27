import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Handshake.Cookie.Rows.Names
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Slots
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveOblRecordsOfRowsSame

/-!
# The records step of a seated cookie confirmation

RFC 4987 §3.6: one `take_general` on host `s` (record logs `cs`, call log
`l`) seats a cookie connection on the LISTEN row `row` in slot `at_` (record
`nm`) and takes its confirming <ACK>; the host `s2` it leaves holds the final
ESTABLISHED row `c'` in the slot and every other slot as it was, and record
`nm`'s last log becomes `openInc` (`seatedLogs`).

`seated_recordsStep`: the step is a records step (`RecordsStep`, what
`SeatOut` carries) from `cs`, with the witness `seatedLogs`: the host's
reading of the new log (part b2), `RowsInv` after (`seated_rowsInv`),
`NotBeforeInv` and `DueInv` after (part c, stated at `Function.update`, read
at `seatedLogs` by `notBeforeInv_congr` / `dueInv_congr`), and the row
records: every other slot keeps its records by the frame
(`recordsInv_step_named`, the listen-accept step's), and the final row's are
its records against `openInc` (`hrecords`, `hretry`), as the go step takes
them (`arrive_process_step_records`). An ESTABLISHED row owes no orphan
deadline.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataHostBurst TcpLayerCookieShape TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The records step of a seated cookie confirmation.** See the module comment. -/
theorem seated_recordsStep
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {p : Pair Address} {a : Agreed}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    -- The host before the take, and the LISTEN row in slot `at_`.
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    -- The events, at the <ACK>'s time.
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) y.t e)
    -- The host the take leaves.
    (hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some c'))
    (hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hr'_gen : c'.generation = row.generation) (hfour : HasFourTuple c'.state)
    (hnfw2 : c'.state ≠ .FinWait2)
    -- The witness after the take: the host's reading (part b2), `RowsInv`
    -- (`seated_rowsInv`), `NotBeforeInv` and `DueInv` (part c).
    (hreads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
      (TcpLayerCookieHost2.seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym es]))
      (tcpCookieTags cookieKey))
    (hrows' : RowsInv mem laws config key cookieKey deviceMtu s2
      (TcpLayerCookieHost2.seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym es]))
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
    (hNB' : NotBeforeInv deviceMtu mem laws s2
      (Function.update cs (slotRecordId at_ row) (init ++ [openInc inc p a r rm sx sm y ym es]))
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
    (hDue' : DueInv deviceMtu mem laws s2
      (Function.update cs (slotRecordId at_ row) (init ++ [openInc inc p a r rm sx sm y ym es]))
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
    -- The final row's records against the opened log.
    (hrecords : RowRecords deviceMtu (runsLaw laws) c' (openInc inc p a r rm sx sm y ym es))
    (hretry : TcpLayerPathRetry.RowRetry (runsLaw laws) c'
      (init ++ [openInc inc p a r rm sx sm y ym es])) :
    RecordsStep mem laws config key cookieKey deviceMtu s cs s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)) := by
  have hin : slotRecordId at_ row ∈ names (toHostLog l) := by
    obtain ⟨-, inc0, -, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    exact hrm0.in_names
  have agree := seatedLogs_agree_seated (p := p) (rm := rm) (sm := sm) (ym := ym) cs
    (init ++ [openInc inc p a r rm sx sm y ym es]) hin synAt synAckAt hrest
  refine ⟨_, hreads', hrows', TcpLayerCookieHost2.notBeforeInv_congr agree hNB',
    TcpLayerCookieHost2.dueInv_congr agree hDue', fun hold => ?_⟩
  refine TcpLayerTopRowsInvPlusArrive.recordsInv_step_named hold hrows hs2_cnt hs2_ne
    (fun n hn hin' => by simp [TcpLayerCookieHost2.seatedLogs, hn, hin'])
    (fun n hn => by
      by_cases named : n ∈ names (toHostLog l)
      · exact .inl (by simp [TcpLayerCookieHost2.seatedLogs, hn, named])
      · exact .inr (by simp [TcpLayerCookieHost2.seatedLogs, hn, named]))
    hslot hs2_at (fun _ => ?_) (fun _ => .of_four hfour)
  rw [TcpLayerCookieInv.recordId_eq hr'_gen]
  simp only [TcpLayerCookieHost2.seatedLogs, ↓reduceIte]
  exact LastRecords.snoc hrecords (fun _ finWait2 => (hnfw2 finWait2).elim) hretry
    (expiry := .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive (x := r) (m := rm)
      (rest := .sent sx sm :: .received y ym :: es) (by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using
          TcpLayerCookieHost.openInc_entries inc p a r rm sx sm y ym es)))

#print axioms seated_recordsStep

end TcpLayerCookieRows
