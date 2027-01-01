import TcpLayer.Lemmas.Handshake.Cookie.Records.Recovery
import TcpLayer.Lemmas.Handshake.Cookie.Records.Reads
import TcpLayer.Lemmas.Handshake.Cookie.Records.PathSack
import TcpLayer.Lemmas.Handshake.Cookie.Records.Retry
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-!
# The final row's own records after a seated cookie confirmation

RFC 4987 section 3.6 with RFC 9293 section 3.10.7.4: one `takeGeneral`
seats the connection a SYN cookie stood for on a LISTEN row and takes its
confirming <ACK> `y` on the SYN-RECEIVED go path; the final row `c'` is
ESTABLISHED and the record's last log is `openInc ..` (the listener's log,
the rebuilt <SYN> and <SYN,ACK>, `y` and its reaction entries `es`).

`seated_final_records` gives the two premises `seated_recordsStep` (part
(e2)) takes of the final row, as the SYN-RECEIVED go step takes them
(`arrive_process_step_records`): `RowRecords` of `c'` against `openInc ..`
(`seated_final_rowRecovery_of_karn`, `seated_final_rowReads`,
`seated_final_rowPathCong`, `seated_final_rowSackCong`) and `RowRetry` of `c'`
against the record's list (`seated_final_rowRetry`).

Named hypotheses, as the parts give them: the seat and the opening (`run`,
`op`, part (a)), the <ACK> and its arrival on the seated row (`bits`,
`hbytes`, `hrun`, part (d)), the reaction entries (`hes`), the final row's
`ProcRowOk` (`hok`, part (e1)), the go step's named fields (`named`, as
`seated_final_procRowOk` takes them), and the record's pending obligations
Karn's clause (`karn`), the final row's `KarnUnsampled`, taken as a
hypothesis until PL_HISTORY_KARN restates it with the cookie exemption.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The final row's records after a seated cookie confirmation** (see the
module comment): the `hrecords` and `hretry` premises of `seated_recordsStep`. -/
theorem seated_final_records
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    {ym : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e)
    {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)} {at' : Usize} {sizes : RowPlaces}
    (hok : TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places nm) sizes key cookieKey deviceMtu s' l' at' c'
      (openInc inc p a r rm s sm y ym es))
    {l2 : List (CallsEv Msg)} {nm2 : Nat}
    (named : TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoOpenFields deviceMtu (bufLaw laws) (runsLaw laws)
      l2 nm2 c' (TcpLayerTopDataGeneralGoLog.procInc (seatInc inc p a r rm s sm)
        (.received y ym :: es)))
    (karn : TcpLayerTopRowRecovery.KarnUnsampled c' (openInc inc p a r rm s sm y ym es))
    (init : List (Inc Msg)) :
    TcpLayerTopRowsInvPlus.RowRecords deviceMtu (runsLaw laws) c' (openInc inc p a r rm s sm y ym es) ∧
      TcpLayerPathRetry.RowRetry (runsLaw laws) c' (init ++ [openInc inc p a r rm s sm y ym es]) :=
  ⟨⟨seated_final_rowRecovery_of_karn run op bits hbytes hrun hes hok named
      karn,
    seated_final_rowReads run op bits hbytes hrun hes,
    seated_final_rowPathCong run op bits hbytes hrun hes,
    seated_final_rowSackCong run op bits hbytes hrun ym es⟩,
    seated_final_rowRetry run op bits hbytes hrun init ym es⟩

#print axioms seated_final_records

end TcpLayerCookieRecords
