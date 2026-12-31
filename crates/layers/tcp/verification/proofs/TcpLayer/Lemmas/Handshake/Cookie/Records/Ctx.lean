import TcpLayer.Lemmas.Handshake.Cookie.Path.AckGo
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Receive
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.SlotWf
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Facts
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoKeep
import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.ListenEntry
import TcpLayer.Lemmas.Data.General.Go.Log

/-!
# The seated row and its <ACK>, as the record lemmas read them

RFC 4987 section 3.6 with RFC 9293 section 3.10.7.4: one `take_general`
seats the connection a SYN cookie stood for on a LISTEN row
(`TcpLayerCookieSeatedPremises.Run`) and gives the seated row
`c = cookieSynAckSent seatedRow sent` (SYN-RECEIVED, SND.UNA = ISS,
SND.NXT = SND.MAX = ISS + 1) the confirming <ACK> `y` on the SYN-RECEIVED go
path, to the final row `c'` (`hrun`).

`SeatedGo` gathers what part (a) proves of the seated row (its slot
well-formedness, the receive premises, `SeatedFacts`) and what part (d)
proves of the <ACK> on it (`seated_ack_go`: the verdict, the flags, the ACK
at SND.MAX, the ACK stage answering `Go`), with the go path's frame of the
final row (`synRecv_go_keep`). `seated_go` gives it. The record lemmas of the
final row (`Records/`) read it.

`openInc_entries`, `openInc_proto`: the record's log after the confirmation,
the listener's log `inc` with the rebuilt pair, the <ACK> and its reaction
entries `es`; its protocol events are the rebuilt pair, the <ACK> and those of
`es` (the listener's log has none, `ListenEntry`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerCookieSeatedPremises TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieRecords

variable {M Bf Rn Rw Ow : Type}

/-- The seated row `c`, the ACK stage's row `c2` and the final row `c'` of
the <ACK> `sg` (read as `seg`), as the record lemmas read them. -/
structure SeatedGo {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (config : RowPlaces) (c c2 c' : conn.Conn Bf Rn) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (seg : Segment) : Prop where
  state : c.incarnation.state = .SynReceived
  wf : RowSlotWfWith laws config True c
  recv : SeatedReceive laws c
  facts : SeatedFacts c
  verd : rxVerd c seg ≠ .rejectSendAck ∧ rxVerd c seg ≠ .dropMissingTs
  goVerdict : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg
  rst : seg.header.flags.rst = false
  syn : seg.header.flags.syn = false
  ack : seg.header.flags.ack = true
  lift : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧ c.send.una.val < ack.val ∧
    ack.val ≤ c.send.max.val ∧ ack = c.send.max
  go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2)
  keep : TcpLayerTopHandshakeSynRecvGoMatch.SynRecvGoKeep c c' sg seg.header.flags.fin
  next : c.send.next = c.send.max

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The seated row and its <ACK>** (see the module comment). -/
theorem seated_go
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c')) :
    ∃ c2, SeatedGo laws (config.places (slotRecordId at_ row)) (TcpEffect.cookieSynAckSent seatedRow sent eff) c2 c' sg sack sackLen
      y.seg := by
  obtain ⟨st0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept
      run.seatIss run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  have recv := seated_receive run
  obtain ⟨hverd, hgv, ⟨hrst, hsyn, hack⟩, ack, -, -, -, -, c2, hlift, hadv, hmax, -, -, -, -, -, -,
      -, hgo, hackMax⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      bits op.ackSeg sack sackLen
  refine ⟨c2, ⟨st0, wf, recv, run.seatedFacts, hverd, hgv, hrst, hsyn, hack,
    ⟨ack, hlift, hadv, hmax, hackMax⟩, hgo, ?_, rfl⟩⟩
  exact TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep st0 wf recv.hlo recv.hwnd recv.hruns
    recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack (fun _ => recv.hfin0) hgv recv.hrfin
    recv.hnoKept hbytes hgo hrun

end

/-- After the <ACK> nothing is outstanding: SND.UNA = SND.MAX = ISS + 1. -/
theorem SeatedGo.una_max {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {c c2 c' : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {seg : Segment}
    (g : SeatedGo laws config c c2 c' sg sack sackLen seg) :
    c'.send.una = c'.send.max ∧ c'.send.una.val = c.send.iss.val + 1 ∧
      c'.send.max = c.send.max ∧ c'.send.iss = c.send.iss ∧ c.send.max.val = c.send.iss.val + 1 := by
  have hu := g.keep.una_gt
  have hl := g.keep.una_le
  have hm := congrArg UScalar.val g.keep.max
  have hui := congrArg UScalar.val g.facts.una
  have hmx := g.facts.max
  refine ⟨UScalar.eq_of_val_eq (by omega), by omega, g.keep.max, g.keep.iss, hmx⟩


/-- The record's log after the confirmation. -/
theorem openInc_entries (inc : Inc Msg) (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) :
    entries (openInc inc p a r rm s sm y ym es).log =
      entries inc.log ++ [.received r rm, .sent s sm] ++ Entry.received y ym :: es := by
  rw [show openInc inc p a r rm s sm y ym es =
      TcpLayerTopDataGeneralGoLog.procInc (seatInc inc p a r rm s sm) (.received y ym :: es) from rfl,
    TcpLayerTopDataGeneralGoLog.procInc_entries, seatInc_entries]

/-- The record's protocol events after the confirmation, over a listener's log. -/
theorem openInc_proto {inc : Inc Msg} (clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e)
    (p : Pair Address) (a : Agreed) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) (y : Rx) (ym : RecvMore) (es : List (Entry Msg)) :
    (openInc inc p a r rm s sm y ym es).proto = [.received r, .sent s, .received y] ++ proj es := by
  show proj (entries (openInc inc p a r rm s sm y ym es).log) = _
  rw [openInc_entries, List.append_assoc, TcpLayerCookieTrace.proj_listen_append clean]
  rfl

/-- The listener's log of an opening holds listener entries only. -/
theorem _root_.TcpLayerCookieSeatedPremises.Opening.listenClean {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
    {peerMss : U16} {peerIsn : U32} {net : Network} {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address}
    {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y) :
    ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
  TcpLayerCookieTrace.listenEntry_of_listenEntryOk (op.clean.2.2.1 e he)

#print axioms seated_go
#print axioms SeatedGo.una_max
#print axioms openInc_entries
#print axioms openInc_proto

end TcpLayerCookieRecords
