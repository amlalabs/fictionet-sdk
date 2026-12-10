import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.GoBack.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RowRecovery GoBackCover GoBackPending)
open TcpLayerTopRowEmitRecords
set_option autoImplicit false

namespace TcpLayerTopStreamGoBack

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-! # TcpLayerTopStreamGoBack: the go-back records across a row emit

After a retransmission timeout with data outstanding and no processed SACK option since, the
scoreboard holds nothing (`RowSackCong.sack_board` reads it against the SACK blocks since the
last timeout, and a timeout empties those), so an occupying planned segment starts at SND.NXT or
at SND.UNA (`plan_owed_origin`, `plan_first_rfc`, `plan_lost_board_ne_nil`). A send therefore
extends the go-back cover (`GoBackCover`) and takes positions off the owed range
(`GoBackPending`) without a gap. -/

/-! ## The emit -/

/-- **The scoreboard is empty** after a timeout with no SACK since. -/
theorem emit_board_empty
    (C : EmitRecCtx mem laws config key cookieKey s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (nosack : NoSackSinceRto inc.agreed (entries inc.log)) :
    row.sacked.len.val = 0 :=
  row_board_empty C.hRowsP.1 C.hslot C.hfour (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)) nosack

/-- **`EmitStreamOblResidual.timResend_new` at the emit** (RFC 2018 section 5.1, RFC 6675
section 5.1): after a timeout with data outstanding and no SACK since, a data segment that

variable {cookieKey : Option TcpCookieKey}
sends its first octet again starts at SND.NXT, with every position from SND.UNA to it taken by
a stream send after the timeout (`GoBackCover`), or at SND.UNA with nothing below it. -/
theorem emit_timResend_new
    (C : EmitRecCtx mem laws config key cookieKey s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc)
    (htext_acked : 0 < s'.built.plan.text.val → row.send.iss.val < row.send.una.val) :
    let a := inc.agreed
    let tr := entries inc.log
    let x := tx
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      let nxt₀ := (sndState a (proj (tr.take i))).nxt
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj tr)).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj tr) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj tr)).una
          (x.seg.firstDataSeq - (sndState a (proj tr)).una).toNat z = true →
        ∃ k y n, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true := by
  have htxseg : tx.seg = seg := by rw [C.htx]
  exact row_timResend_new (x := tx) C.hRowsP.1 C.hslot C.hfour
    (C.hRowsP.sack C.hslot (by rw [C.hcs_nm]; simp)) h C.ready C.hspan C.hcur C.hrm0
    (by rw [htxseg]; exact C.hseq) (by rw [htxseg]; exact C.hdlen) (by rw [htxseg]; exact C.hsyn)
    htext_acked

#print axioms emit_timResend_new

end TcpLayerTopStreamGoBack
