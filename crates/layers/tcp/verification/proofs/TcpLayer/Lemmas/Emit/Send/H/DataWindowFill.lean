import TcpLayer.Lemmas.Emit.Send.H.FinPlaceFill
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
import TcpLayer.Lemmas.Emit.Plan.Window
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: `DataWindowOk` for the segment a row emits

RFC 9293 section 3.8.6.2.1 and RFC 7323 section 2.4: every data octet the row sends lies in the
peer's window from SND.UNA, or is the one octet of a zero-window probe at SND.UNA.

* `plan_window` (`TcpLayerTopEmitPlanWindow`): every segment `output.Conn.plan` plans (`crates/layers/tcp/src/output.rs`) has no text,
  ends by SND.UNA + SND.WND, or is one octet at or below SND.UNA (the zero-window probe of
  `plan_first`, the persist probe of `plan_no_resend` with SND.MAX = SND.UNA). New text is what
  `sendable_unsent` / `fits` / Limited Transmit allow (within SND.UNA + min(SND.WND, cwnd));
  `plan_first` and `plan_lost` cut a resend at `room = SND.UNA + SND.WND - start`.
* `dataWindow_of_ctx`: text goes only once our SYN is acknowledged, so the specification's send
  window is set (`synAcked_false_of_wnd_none`); its SND.UNA is the row's, and the row's
  `send.window` is the effective width, at most SND.WND (`sndState_effWnd_le_wnd`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopEmitSendHDataWindowFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopEmitPlanWindow (PlanInWindow plan_window off_eq)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- RFC 9293 sections 3.4, 3.8.6.1 and 4: the FIN of the emitted segment lies in the peer's
window, or at SND.UNA into a zero window. -/
theorem finWindow_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (fin : seg.header.flags.fin = true) : FinWindowOk inc.agreed inc.proto (finSeqOf seg) := by
  obtain ⟨position, starts, place, notTimeWait, limit, sent⟩ :=
    TcpLayerTopEmitSendHFinPlaceFill.fin_place_of_ctx C fin
  obtain ⟨-, huna, -, -, -, hwin, -⟩ := C.hrm0.snd_sync C.hft sent
  unfold FinWindowOk
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => simp only [peerAckWindow, hw, Option.map_none]
  | some w =>
    obtain ⟨-, -, heff⟩ := hwin notTimeWait w.1 w.2.1 w.2.2 hw
    have hle := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd inc.agreed inc.proto w hw
    simp only [peerAckWindow, hw, Option.map_some]
    have offset := off_eq row.send.una.val (s'.built.plan.seq.val + s'.built.plan.text.val) 0 starts
    rw [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero] at offset
    rw [position, huna, offset]
    have sync := C.hrm0.edge_sync C.hft notTimeWait
    have literal := sync.taken_eq w hw
    rcases sync.fin_cases (by rw [hw]; exact Option.some_ne_none _) place with inside | inside | atUna
    · left; omega
    · left; omega
    · by_cases zero : w.2.2 = 0
      · right; left; exact ⟨zero, by omega⟩
      · left; omega

/-- RFC 9293 section 3.8.6.2.1, RFC 7323 section 2.4: the emitted segment's data octets lie in
the peer's window, or form a zero-window probe at SND.UNA, and so does its FIN. -/
theorem dataWindow_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    DataWindowOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  show DataWindowOk inc.agreed inc.proto seg
  unfold DataWindowOk
  split
  · trivial
  intro _
  refine ⟨fun i hi => ?_, finWindow_of_ctx C⟩
  have hpos : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  obtain ⟨una_le, end_le, synbit⟩ := C.hspan hpos
  have hsynf : seg.header.flags.syn = false := C.hsyn.trans synbit
  have hft := C.hft
  -- Text goes only once our SYN is acknowledged.
  have hiss : row.send.iss.val < row.send.una.val := by
    have hiss_una : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
    by_cases hu : row.send.una = row.send.iss
    · exfalso
      have hempty : row.send_buffer.len = 0#usize → False := by
        intro h0
        have h0v : row.send_buffer.len.val = 0 := by rw [h0]; rfl
        change row.send.una.val ≤ s'.built.plan.seq.val at una_le
        change s'.built.plan.seq.val + s'.built.plan.text.val ≤
          row.send.una.val + row.send_buffer.len.val at end_le
        omega
      rcases (C.hRows.syn_una_iss_sync at_ row C.hslot hft).2 hu with h | h | h | h
      · have := (C.hff.synSent_only h).1
        rw [this] at hpos; exact absurd hpos (by decide)
      · have := C.hff.synRecv_no_text h
        rw [this] at hpos; exact absurd hpos (by decide)
      · exact hempty (C.hrm0.syn_unacked_no_text hft hu h)
      · exact hempty (C.hreads.closing_no_text h hu)
    · have hne : row.send.una.val ≠ row.send.iss.val := fun h => hu (UScalar.eq_of_val_eq h)
      omega
  have hlt : row.send.iss.val < row.send.max.val := Nat.lt_of_lt_of_le hiss C.ready.una_max
  have hntw : row.state ≠ .TimeWait := C.ready.occupied_not_time_wait (Or.inl hpos)
  obtain ⟨-, huna, -, hsa, -, hwin, -⟩ := C.hrm0.snd_sync hft hlt
  -- The segment's first data octet is its sequence number, the plan's.
  have hfirst : seg.firstDataSeq = UInt32.ofNat s'.built.plan.seq.val := by
    rw [Segment.firstDataSeq, hsynf, C.hseq]; rfl
  -- The plan's text lies in the send window, or is one octet at SND.UNA.
  obtain ⟨source, hsend, -, hplan⟩ := C.ready.plan_origin hpos
  have hnm : source.incarnation.send.next.val ≤ source.incarnation.send.max.val := by
    have := C.ready.next_max
    simp only [conn.Conn.send] at hsend this
    rw [hsend]; exact this
  have hpw := plan_window _ _ _ _ source _ hplan hnm
  simp only [conn.Conn.send] at hsend
  unfold PlanInWindow at hpw
  rw [hsend] at hpw
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none =>
    have := TcpProtoSpec.SendStream.synAcked_false_of_wnd_none inc.agreed inc.proto hw
    rw [hsa] at this
    simp at this
    omega
  | some w =>
    obtain ⟨-, -, heff⟩ := hwin hntw w.1 w.2.1 w.2.2 hw
    have hle := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd inc.agreed inc.proto w hw
    simp only [peerAckWindow, hw, Option.map_some]
    rw [hfirst, huna, off_eq _ _ _ una_le]
    have hit : i < s'.built.plan.text.val := by rw [← C.hdlen]; exact hi
    have literal := (C.hrm0.edge_sync hft hntw).taken_eq w hw
    simp only [conn.Conn.send] at heff una_le hpw literal
    rcases hpw with h0 | hin | ⟨h1, hsu⟩
    · omega
    · have inside := openWindow_cases (send := row.incarnation.send) hin
      left; omega
    · by_cases hz : w.2.2 = 0
      · right; left; exact ⟨hz, by omega⟩
      · left; omega

end TcpLayerTopEmitSendHDataWindowFill
