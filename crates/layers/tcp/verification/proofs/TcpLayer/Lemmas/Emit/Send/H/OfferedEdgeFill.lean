import TcpLayer.Lemmas.Emit.FinSends
import TcpLayer.Lemmas.Emit.HeldBeforeEdge
import TcpLayer.Lemmas.Emit.Send.H.FinPlaceFill
import TcpLayer.Lemmas.Emit.Send.H.TextPlaceFill
import TcpLayer.Lemmas.Emit.Send.IncTrace
import TcpLayer.Lemmas.Row.Edge.Inside

/-! # Row emit: `OfferedEdgeOk` for the segment a row emits

RFC 9293 sections 3.8 and 3.8.6: every data octet the row sends lies before the highest right edge
the peer offered (`maxOfferedEdge`), and so does the FIN, or it was sent before and goes again at
SND.UNA into a zero window.

* `offeredEdgeOk_of_effWindow`: the clause from `EffEdgeBelowMax` (every octet of the effective
  window `[SND.UNA, SND.UNA + effWnd)` lies `lt32`-before the highest offered edge) and the
  segment's octets lying in the effective window or before that edge.
* `EffEdgeBelowMax` holds on the incarnation's log, whose events meet `EventOk` (`inc_trace`):
  `TcpLayerTopEmitOfferedEdgeInv.effEdge_of_events`.
* `offeredEdge_of_ctx`: the text lies in the row's open window, or is the octet at SND.UNA sent
  before (`text_place_of_ctx`), which lies before the edge (`una_before_edge`). The row's SND.UNA
  and `send.window` are the specification's SND.UNA and effective width (`snd_sync`), and
  `send.edge` is the highest edge offered (`edge_sync`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopEmitSendIncTrace (inc_trace)
open TcpLayerTopEmitFinSends (finSends_ne_nil_of_ourFinSeq)

set_option autoImplicit false

namespace TcpLayerTopEmitSendHOfferedEdgeFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The trace fact `OfferedEdgeOk` needs and no invariant carries: every octet of the effective
send window lies before the highest edge the peer offered. -/
def EffEdgeBelowMax (a : Agreed) (p : List Event) : Prop :=
  ∀ e, maxOfferedEdge a p = some e →
    ∀ j < (sndState a p).effWnd,
      lt32 ((sndState a p).una + UInt32.ofNat j) e = true

/-- `OfferedEdgeOk` from `EffEdgeBelowMax` and the segment's octets lying in the effective
window or before the highest edge itself, and its FIN there too or, sent before, at SND.UNA while
that window is zero. -/
theorem offeredEdgeOk_of_effWindow (a : Agreed) (p : List Event) (s : Segment)
    (hcov : EffEdgeBelowMax a p)
    (hin : ∀ i < s.data.length,
      (∃ j < (sndState a p).effWnd,
        s.firstDataSeq + UInt32.ofNat i = (sndState a p).una + UInt32.ofNat j) ∨
      ∀ e, maxOfferedEdge a p = some e → lt32 (s.firstDataSeq + UInt32.ofNat i) e = true)
    (hfin : s.header.flags.fin = true → peerAckWindow a p ≠ none →
      (∃ j < (sndState a p).effWnd, finSeqOf s = (sndState a p).una + UInt32.ofNat j) ∨
      (finSeqOf s = (sndState a p).una ∧ adoptedZero a p = true ∧ finSends a p ≠ []) ∨
      ∀ e, maxOfferedEdge a p = some e → lt32 (finSeqOf s) e = true) :
    OfferedEdgeOk a p s := by
  unfold OfferedEdgeOk
  split
  · trivial
  · intro _
    split
    · trivial
    · rename_i e he
      refine ⟨fun i hi => ?_, fun fin set => ?_⟩
      · rcases hin i hi with ⟨j, hj, heq⟩ | before
        · rw [heq]; exact hcov e he j hj
        · exact before e he
      · rcases hfin fin set with ⟨j, hj, heq⟩ | hp | before
        · left; rw [heq]; exact hcov e he j hj
        · right; exact hp
        · left; exact before e he

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- Octet `s + i` measured from `u ≤ s`. -/
theorem ofNat_add_split (u s i : Nat) (h : u ≤ s) :
    UInt32.ofNat s + UInt32.ofNat i = UInt32.ofNat u + UInt32.ofNat (s + i - u) := by
  apply TcpProtoSpec.SendStream.u32_eq_of_toNat_eq
  simp only [TcpProtoSpec.SendStream.u32_add_toNat, TcpProtoSpec.SendStream.u32_ofNat_toNat]
  omega

/-- The FIN of the emitted segment lies in the effective window or before the highest edge offered,
or was sent before and lies at SND.UNA while that window is zero. -/
theorem finEdge_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (fin : seg.header.flags.fin = true) (set : peerAckWindow inc.agreed inc.proto ≠ none) :
    (∃ j < (sndState inc.agreed inc.proto).effWnd,
      finSeqOf seg = (sndState inc.agreed inc.proto).una + UInt32.ofNat j) ∨
    (finSeqOf seg = (sndState inc.agreed inc.proto).una ∧ adoptedZero inc.agreed inc.proto = true ∧
      finSends inc.agreed inc.proto ≠ []) ∨
    ∀ e, maxOfferedEdge inc.agreed inc.proto = some e → lt32 (finSeqOf seg) e = true := by
  obtain ⟨position, starts, place, notTimeWait, -, sent⟩ :=
    TcpLayerTopEmitSendHFinPlaceFill.fin_place_of_ctx C fin
  obtain ⟨-, huna, -, -, -, hwin, -⟩ := C.hrm0.snd_sync C.hft sent
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none => exact absurd (by rw [peerAckWindow, hw]; rfl) set
  | some w =>
    obtain ⟨-, -, heff⟩ := hwin notTimeWait w.1 w.2.1 w.2.2 hw
    have split := ofNat_add_split row.send.una.val
      (s'.built.plan.seq.val + s'.built.plan.text.val) 0 starts
    rw [show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, Nat.add_zero] at split
    have sync := C.hrm0.edge_sync C.hft notTimeWait
    by_cases before : s'.built.plan.seq.val + s'.built.plan.text.val < row.send.edge.val
    · right; right
      rw [position]
      exact sync.before_edge starts before
    rw [position, huna]
    rcases sync.fin_cases (by rw [hw]; exact Option.some_ne_none _) place with
      inside | inside | ⟨atUna, finAt, sentBefore⟩
    · exact .inl ⟨_, by omega, split⟩
    · omega
    by_cases zero : (sndState inc.agreed inc.proto).effWnd = 0
    · exact .inr (.inl ⟨congrArg UInt32.ofNat atUna, by simp [adoptedZero, effectiveWindow, hw, zero],
        finSends_ne_nil_of_ourFinSeq ((C.hrm0.fin_sent_iff C.hft).1 finAt sentBefore)⟩)
    · exact .inl ⟨_, by omega, split⟩

/-- RFC 9293 sections 3.8, 3.8.6: the emitted segment's data octets lie before the highest edge
the peer offered, and so does its FIN, or it goes again at SND.UNA. -/
theorem offeredEdge_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    OfferedEdgeOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  show OfferedEdgeOk inc.agreed inc.proto seg
  apply offeredEdgeOk_of_effWindow
  · exact TcpLayerTopEmitOfferedEdgeInv.effEdge_of_events (inc_trace C).events_ok
  rotate_left
  · exact finEdge_of_ctx C
  intro i hi
  rw [C.hdlen] at hi
  obtain ⟨first, starts, notTimeWait, sent, set, place⟩ :=
    TcpLayerTopEmitSendHTextPlaceFill.text_place_of_ctx C (by omega)
  obtain ⟨-, huna, -, -, -, hwin, -⟩ := C.hrm0.snd_sync C.hft sent
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp set
  obtain ⟨-, -, heff⟩ := hwin notTimeWait w.1 w.2.1 w.2.2 hw
  rw [first]
  by_cases before : s'.built.plan.seq.val + i < row.send.edge.val
  · right
    rw [← UInt32.ofNat_add]
    exact (C.hrm0.edge_sync C.hft notTimeWait).before_edge (by omega) before
  rcases place with inside | ⟨one, atUna, outstanding⟩
  · have := openWindow_cases inside
    left
    rw [huna]
    exact ⟨_, by omega, ofNat_add_split row.send.una.val s'.built.plan.seq.val i starts⟩
  · right
    obtain rfl : i = 0 := by omega
    rw [atUna, show UInt32.ofNat 0 = 0 from rfl, UInt32.add_zero, ← huna]
    exact fun e => TcpLayerTopEmitHeldBeforeEdge.una_before_edge (inc_trace C).events_ok
      C.hrm0.our_syns_ws.2.2.2 outstanding

end TcpLayerTopEmitSendHOfferedEdgeFill
