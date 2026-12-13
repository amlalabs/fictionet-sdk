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
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Stream.Push

/-! # TcpLayerTopTimersRowEmitStreamSendData: the new octets of the segment a row writes

`EmitStreamOblResidual.sendData_new` (RFC 9293 section 3.9.1.2, "Multiple SENDs are served
in first come, first served order"): each octet a segment sends for the first time is the
next octet of what the application gave SEND.

The row's log facts (`RowMatchesInc`: `sent_before`, `written_eq`, `send_buf_bytes`) place
the send buffer in the stream: its octet `k` is the stream's octet `off + k`, the octets
below SND.MAX are the ones sent before, and the octets sent new so far are the stream up to
SND.MAX. A planned segment's text starts at `pl.seq` in `[SND.UNA, SND.UNA + len)`
(`PlanTextSpan`), and `write` copies it from the ring at `pl.seq - SND.UNA`
(`write_ports_rst_and_data`). So its `i`-th octet, when new (at or past SND.MAX), is the
stream's octet `off + (pl.seq - SND.UNA) + i = sentNew + newIndex`.

* `count_past`: how many of `s + j` (`j < i`) are at or past `m`.
* `ring_window_getD`: the octet `write` copies is the ring's octet.
* `row_sendData_new`: `sendData_new` from the row's facts, the plan and the written octets.
* `emit_sendData_new`: the same for the segment a prepared row writes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersRowEmitStreamSendData

/-- Of `s + j` for `j < i`, the ones at or past `m` number `i - (m - s)`. -/
theorem count_past (s m : Nat) : ∀ i : Nat,
    ((List.range i).filter fun j => !decide (s + j < m)).length = i - (m - s)
  | 0 => by simp
  | i + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, count_past s m i]
    by_cases h : s + i < m
    · simp [h]; omega
    · simp [h]; omega

/-- The octet at `i` of the window `write` copies from a ring of capacity `cap` starting at
`start`, from offset `k0`, is the ring's octet at `(start + k0 + i) % cap`. -/
theorem ring_window_getD (st : List U8) (cap start k0 i n : Nat) (hc : st.length = cap)
    (hstart : start < cap) (hi : i < n) (hk : k0 + n ≤ cap) :
    (((st ++ st).drop (if start + k0 < cap then start + k0 else start + k0 - cap)).take
        n)[i]? = st[(start + k0 + i) % cap]? := by
  subst hc
  rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  by_cases hlt : start + k0 < st.length
  · simp only [hlt, ↓reduceIte]
    by_cases hj : start + k0 + i < st.length
    · rw [List.getElem?_append_left hj, Nat.mod_eq_of_lt hj]
    · rw [List.getElem?_append_right (by omega)]
      congr 1
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
    congr 1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **`sendData_new` from the row's facts, the plan and the written octets.** -/
theorem row_sendData_new {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (pl : output.Plan) (seg : Segment)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (h4 : HasFourTuple row.state)
    (hring : RingWf lwB row.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row pl)
    (hiss : 0 < pl.text.val → row.send.iss.val < row.send.una.val)
    (hseq_max : pl.seq.val ≤ row.send.max.val)
    (hceil : row.send.max.val - row.send.una.val ≤ 1073741826)
    (htxt : pl.text.val ≤ 65535)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hlen : seg.data.length = pl.text.val)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hdata : seg.data = tcpOcts ((((lwB.view row.send_buffer.storage).val ++
        (lwB.view row.send_buffer.storage).val).drop
        (if row.send_buffer.start.val + (pl.seq.val - row.send.una.val) <
            (lwB.view row.send_buffer.storage).length
          then row.send_buffer.start.val + (pl.seq.val - row.send.una.val)
          else row.send_buffer.start.val + (pl.seq.val - row.send.una.val) -
            (lwB.view row.send_buffer.storage).length)).take seg.data.length)) :
    ∀ i < seg.data.length,
      sentBefore inc.agreed (proj (entries inc.log)) (seg.firstDataSeq + UInt32.ofNat i) = false →
      (sendStream (entries inc.log))[sentNew inc.agreed (entries inc.log) +
        newIndex inc.agreed (proj (entries inc.log)) seg i]? = some (seg.data.getD i 0) := by
  intro i hi hnew
  have e_una : row.send.una.val = row.incarnation.send.una.val := rfl
  have e_max : row.send.max.val = row.incarnation.send.max.val := rfl
  have e_iss : row.send.iss.val = row.incarnation.send.iss.val := rfl
  have e_ts : textStart row = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) := rfl
  have hp : proj (entries inc.log) = inc.proto := rfl
  rw [hp] at hnew ⊢
  have htpos : 0 < pl.text.val := by omega
  obtain ⟨hune, hend, hsyn0⟩ := hspan htpos
  have hiu := hiss htpos
  have hts : textStart row = row.send.una.val := by unfold textStart; omega
  have hfirst : seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
    unfold Segment.firstDataSeq; rw [hsyn, hsyn0, hseq]; rfl
  -- `sentBefore` at `pl.seq + j` for every `j ≤ i`
  have hsb : ∀ j, j ≤ i → sentBefore inc.agreed inc.proto (seg.firstDataSeq + UInt32.ofNat j) =
      decide (pl.seq.val + j < row.send.max.val) := by
    intro j hj
    rw [hfirst, ← UInt32.ofNat_add]
    exact hrm.sent_before h4 (pl.seq.val + j) (by rw [hts]; omega)
      (Nat.lt_min.mpr ⟨by rw [hts]; omega, by omega⟩)
  have hpast : row.send.max.val ≤ pl.seq.val + i := by
    have := hsb i (Nat.le_refl _)
    rw [hnew] at this
    exact Nat.not_lt.mp (of_decide_eq_false this.symm)
  -- the new index
  have hidx : newIndex inc.agreed inc.proto seg i = pl.seq.val + i - row.send.max.val := by
    unfold newIndex
    rw [List.filter_congr (q := fun j => !decide (pl.seq.val + j < row.send.max.val)) (fun j hj => by
      rw [hsb j (Nat.le_of_lt (List.mem_range.mp hj))]), count_past]
    omega
  -- the stream and the octets sent new
  have hsbb := hrm.send_buf_bytes h4
  dsimp only at hsbb
  obtain ⟨hslen, hbytes⟩ := hsbb
  rw [← Nat.sub_eq_of_eq_add hslen] at hbytes
  have hwr := hrm.written_eq h4
  unfold written at hwr
  rw [hts] at hwr
  change pl.seq.val + pl.text.val ≤ row.send.una.val + row.send_buffer.len.val at hend
  have hk : pl.seq.val - row.send.una.val + i < row.send_buffer.len.val := by omega
  have hmx : max row.send.max.val row.send.una.val = row.send.max.val := by omega
  rw [hmx] at hwr
  have hsum : sentNew inc.agreed (entries inc.log) + newIndex inc.agreed inc.proto seg i =
      (sendStream (entries inc.log)).length - row.send_buffer.len.val +
        (pl.seq.val - row.send.una.val + i) := by
    rw [hidx]; omega
  rw [hsum, hbytes _ hk]
  congr 1
  -- the octet
  obtain ⟨-, hlen_cap, hstart, -⟩ := hring
  have hcpos : 0 < (lwB.view row.send_buffer.storage).length := by
    change row.send_buffer.len.val ≤ (lwB.view row.send_buffer.storage).length at hlen_cap
    omega
  have hstart' : row.send_buffer.start.val < (lwB.view row.send_buffer.storage).length :=
    hstart hcpos
  have hwin := ring_window_getD (lwB.view row.send_buffer.storage).val
    (lwB.view row.send_buffer.storage).length row.send_buffer.start.val
    (pl.seq.val - row.send.una.val) i seg.data.length rfl hstart' hi
    (by change row.send_buffer.len.val ≤ (lwB.view row.send_buffer.storage).length at hlen_cap
        omega)
  have hmod : (row.send_buffer.start.val + (pl.seq.val - row.send.una.val) + i) %
      (lwB.view row.send_buffer.storage).length < (lwB.view row.send_buffer.storage).val.length :=
    Nat.mod_lt _ hcpos
  have hgi := congrArg (fun d : List UInt8 => d[i]?) hdata
  simp only [tcpOcts, List.getElem?_map] at hgi
  rw [hwin, List.getElem?_eq_getElem hmod] at hgi
  have hne0 : ¬ (lwB.view row.send_buffer.storage).length = 0 := by omega
  rw [List.getD_eq_getElem?_getD, hgi]
  simp only [ringByteAt, Option.map_some, Option.getD_some, hne0, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, ← Nat.add_assoc, List.getElem?_eq_getElem hmod]
  rfl

/-- A plan with text goes only once our SYN is acknowledged: at SND.UNA = ISS the row is
SYN-SENT or SYN-RECEIVED (no text planned, `PlanFlagFacts`), or FIN-WAIT-1 or CLOSING with
an empty send buffer, where `PlanTextSpan` leaves no text. -/
theorem text_iss_lt_una {B E : Type} {row : conn.Conn B E} {pl : output.Plan}
    (hff : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row pl)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row pl)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hsync : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
    (hfw : row.state = .FinWait1 → row.send.una = row.send.iss →
      row.send_buffer.len = 0#usize)
    (hcl : TcpLayerTopRowReads.ClosingNoText row) :
    0 < pl.text.val → row.send.iss.val < row.send.una.val := by
  intro hpos
  by_cases hu : row.send.una = row.send.iss
  · exfalso
    have hempty : row.send_buffer.len = 0#usize → False := by
      intro h0
      have h0v : row.send_buffer.len.val = 0 := by rw [h0]; rfl
      obtain ⟨h1, h2, -⟩ := hspan hpos
      change row.send.una.val ≤ pl.seq.val at h1
      change pl.seq.val + pl.text.val ≤ row.send.una.val + row.send_buffer.len.val at h2
      omega
    rcases hsync hu with h | h | h | h
    · have := (hff.synSent_only h).1
      rw [this] at hpos; exact absurd hpos (by decide)
    · have := hff.synRecv_no_text h
      rw [this] at hpos; exact absurd hpos (by decide)
    · exact hempty (hfw h hu)
    · exact hempty (hcl h hu)
  · have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
    omega

/-- **`sendData_new` for the segment a prepared row writes.** -/
theorem emit_sendData_new {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (b : output.Built) (len : Usize) (out out' : Slice U8) (x : Tx)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (h4 : HasFourTuple row.state)
    (hring : RingWf lwB row.send_buffer)
    (hff : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row b.plan)
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) x.seg (tcpOcts out'.val))
    (hseq : x.seg.header.seq = UInt32.ofNat b.plan.seq.val)
    (hdlen : x.seg.data.length = b.plan.text.val)
    (hsyn_bit : x.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hseq_max : b.plan.seq.val ≤ row.send.max.val)
    (hceil : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hsync : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
    (hfw : row.state = .FinWait1 → row.send.una = row.send.iss →
      row.send_buffer.len = 0#usize)
    (hcl : TcpLayerTopRowReads.ClosingNoText row) :
    let p := proj (entries inc.log)
    ∀ i < x.seg.data.length, sentBefore inc.agreed p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      (sendStream (entries inc.log))[sentNew inc.agreed (entries inc.log) +
        newIndex inc.agreed p x.seg i]? = some (x.seg.data.getD i 0) := by
  obtain ⟨-, -, -, -, -, st, hst, hdata⟩ :=
    TcpLayerTopTimersRowEmitInputs.write_ports_rst_and_data bR bM eR eM row b len out out' x.seg
      ready hspan ⟨_, lwB.as_ref row.send_buffer.storage⟩ hwr hencs
  have hst' : st = lwB.view row.send_buffer.storage :=
    (ok_inj ((lwB.as_ref row.send_buffer.storage).symm.trans hst)).symm
  subst hst'
  exact row_sendData_new b.plan x.seg hrm h4 hring hspan
    (text_iss_lt_una hff hspan hiss_una hsync hfw hcl) hseq_max hceil
    (TcpLayerTopTimersRowEmitStreamPush.ready_text_le bR bM eR eM row b len ready hspan)
    hseq hdlen hsyn_bit hdata

end TcpLayerTopTimersRowEmitStreamSendData

#print axioms TcpLayerTopTimersRowEmitStreamSendData.row_sendData_new
#print axioms TcpLayerTopTimersRowEmitStreamSendData.emit_sendData_new
