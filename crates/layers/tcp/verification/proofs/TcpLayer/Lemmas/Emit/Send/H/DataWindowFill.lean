import TcpLayer.Lemmas.Emit.FinSends
import TcpLayer.Lemmas.Emit.Send.H.FinPlaceFill
import TcpLayer.Lemmas.Emit.Send.H.TextPlaceFill
import TcpLayer.Lemmas.Row.Edge.Inside
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback

/-! # Row emit: `DataWindowOk` for the segment a row emits

RFC 9293 section 3.8.6.2.1 and RFC 7323 section 2.4: every data octet the row sends lies in the
peer's window from SND.UNA, or is the octet at SND.UNA sent before, into a zero window.

* `text_place_of_ctx` and `fin_place_of_ctx` place the text and the FIN in the row's window.
* The specification's SND.UNA is the row's (`snd_sync`), and the row's `send.window` is the
  effective width, at most SND.WND (`sndState_effWnd_le_wnd`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopEmitSendHDataWindowFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopEmitPlanWindow (off_eq)
open TcpLayerTopEmitFinSends (finSends_ne_nil_of_ourFinSeq)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- RFC 9293 sections 3.4, 3.8.6.1 and 4: the FIN of the emitted segment lies in the peer's
window, or at SND.UNA into a zero window when it was sent before. -/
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
    rcases sync.fin_cases (by rw [hw]; exact Option.some_ne_none _) place with
      inside | inside | ⟨atUna, finAt, before⟩
    · left; omega
    · left; omega
    · by_cases zero : w.2.2 = 0
      · exact .inr (.inl ⟨zero, by omega,
          finSends_ne_nil_of_ourFinSeq ((C.hrm0.fin_sent_iff C.hft).1 finAt before)⟩)
      · left; omega

/-- RFC 9293 section 3.8.6.2.1, RFC 7323 section 2.4: the emitted segment's data octets lie in
the peer's window, or are the one at SND.UNA sent before, and so does its FIN. -/
theorem dataWindow_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    DataWindowOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  show DataWindowOk inc.agreed inc.proto seg
  unfold DataWindowOk
  split
  · trivial
  intro _
  refine ⟨fun i hi => ?_, finWindow_of_ctx C⟩
  rw [C.hdlen] at hi
  obtain ⟨first, starts, notTimeWait, sent, set, place⟩ :=
    TcpLayerTopEmitSendHTextPlaceFill.text_place_of_ctx C (by omega)
  obtain ⟨-, huna, -, -, -, hwin, -⟩ := C.hrm0.snd_sync C.hft sent
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp set
  obtain ⟨-, -, heff⟩ := hwin notTimeWait w.1 w.2.1 w.2.2 hw
  have hle := TcpLayerTopTimersRtoRfc.sndState_effWnd_le_wnd inc.agreed inc.proto w hw
  have literal := (C.hrm0.edge_sync C.hft notTimeWait).taken_eq w hw
  simp only [peerAckWindow, hw, Option.map_some]
  rw [first, huna, off_eq _ _ _ starts]
  rcases place with inside | ⟨one, atUna, before⟩
  · have := openWindow_cases inside
    left; omega
  · obtain rfl : i = 0 := by omega
    rw [atUna, show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, before]
    by_cases zero : w.2.2 = 0
    · exact .inr (.inl ⟨zero, by omega, rfl⟩)
    · left; omega

end TcpLayerTopEmitSendHDataWindowFill
