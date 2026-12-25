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
import TcpLayer.Lemmas.Emit.OfferedEdgeInv
import TcpLayer.Lemmas.Emit.Plan.Window
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.IncTrace
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: `OfferedEdgeOk` for the segment a row emits

RFC 9293 sections 3.8 and 3.8.6: every data octet the row sends lies before the highest right edge
the peer offered (`maxOfferedEdge`), or is the one octet of a zero-window probe on the effective
window (`isEffProbe`).

* `offeredEdgeOk_of_effWindow`: the clause from `EffEdgeBelowMax` (every octet of the effective
  window `[SND.UNA, SND.UNA + effWnd)` lies `lt32`-before the highest offered edge) and the
  segment's octets lying in the effective window or forming an effective-window probe.
* `EffEdgeBelowMax` holds on the incarnation's log, whose events meet `EventOk` (`inc_trace`):
  `TcpLayerTopEmitOfferedEdgeInv.effEdge_of_events`.
* `offeredEdge_of_ctx`: the planned text lies in the row's open window, or is one octet at SND.UNA
  (`plan_window`); the row's SND.UNA and `send.window` are the specification's SND.UNA and
  effective width (`snd_sync`), and `send.edge` is the highest edge offered (`edge_sync`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopEmitSendIncTrace (inc_trace)
open TcpLayerTopEmitPlanWindow (PlanInWindow plan_window)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedVariables false

namespace TcpLayerTopEmitSendHOfferedEdgeFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The trace fact `OfferedEdgeOk` needs and no invariant carries: every octet of the effective
send window lies before the highest edge the peer offered. -/
def EffEdgeBelowMax (a : Agreed) (p : List Event) : Prop :=
  ∀ e, maxOfferedEdge a p = some e →
    ∀ j < (sndState a p).effWnd,
      lt32 ((sndState a p).una + UInt32.ofNat j) e = true

/-- `OfferedEdgeOk` from `EffEdgeBelowMax` and the segment's octets lying in the effective
window or before the highest edge itself (or the segment being an effective-window probe). -/
theorem offeredEdgeOk_of_effWindow (a : Agreed) (p : List Event) (s : Segment)
    (hcov : EffEdgeBelowMax a p)
    (hin : ∀ i < s.data.length,
      (∃ j < (sndState a p).effWnd,
        s.firstDataSeq + UInt32.ofNat i = (sndState a p).una + UInt32.ofNat j) ∨
      isEffProbe a p s = true ∨
      ∀ e, maxOfferedEdge a p = some e → lt32 (s.firstDataSeq + UInt32.ofNat i) e = true)
    (hfin : s.header.flags.fin = true → peerAckWindow a p ≠ none →
      (∃ j < (sndState a p).effWnd, finSeqOf s = (sndState a p).una + UInt32.ofNat j) ∨
      (finSeqOf s = (sndState a p).una ∧ adoptedZero a p = true) ∨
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
      · rcases hin i hi with ⟨j, hj, heq⟩ | hp | before
        · left; rw [heq]; exact hcov e he j hj
        · right; exact hp
        · left; exact before e he
      · rcases hfin fin set with ⟨j, hj, heq⟩ | hp | before
        · left; rw [heq]; exact hcov e he j hj
        · right; exact hp
        · left; exact before e he

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- Octet `s + i` measured from `u ≤ s`. -/
theorem ofNat_add_split (u s i : Nat) (h : u ≤ s) :
    UInt32.ofNat s + UInt32.ofNat i = UInt32.ofNat u + UInt32.ofNat (s + i - u) := by
  apply TcpProtoSpec.SendStream.u32_eq_of_toNat_eq
  simp only [TcpProtoSpec.SendStream.u32_add_toNat, TcpProtoSpec.SendStream.u32_ofNat_toNat]
  omega

/-- The FIN of the emitted segment lies in the effective window, at SND.UNA while that window is
zero, or before the highest edge offered. -/
theorem finEdge_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (fin : seg.header.flags.fin = true) (set : peerAckWindow inc.agreed inc.proto ≠ none) :
    (∃ j < (sndState inc.agreed inc.proto).effWnd,
      finSeqOf seg = (sndState inc.agreed inc.proto).una + UInt32.ofNat j) ∨
    (finSeqOf seg = (sndState inc.agreed inc.proto).una ∧ adoptedZero inc.agreed inc.proto = true) ∨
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
    have place := sync.fin_cases (by rw [hw]; exact Option.some_ne_none _) place
    rw [position, huna]
    by_cases zero : (sndState inc.agreed inc.proto).effWnd = 0
    · right; left
      refine ⟨congrArg UInt32.ofNat (by omega), ?_⟩
      simp [adoptedZero, effectiveWindow, hw, zero]
    · left
      exact ⟨_, by omega, split⟩

/-- RFC 9293 sections 3.8, 3.8.6: the emitted segment's data octets lie before the highest edge
the peer offered, or form a zero-window probe on the effective window. -/
theorem offeredEdge_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    OfferedEdgeOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  show OfferedEdgeOk inc.agreed inc.proto seg
  apply offeredEdgeOk_of_effWindow
  · exact TcpLayerTopEmitOfferedEdgeInv.effEdge_of_events (inc_trace C).events_ok
  rotate_left
  · exact finEdge_of_ctx C
  intro i hi
  have hpos : 0 < s'.built.plan.text.val := by rw [← C.hdlen]; omega
  obtain ⟨una_le, end_le, synbit⟩ := C.hspan hpos
  have hule : row.send.una.val ≤ s'.built.plan.seq.val := una_le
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
  have hit : i < s'.built.plan.text.val := by rw [← C.hdlen]; exact hi
  cases hw : (sndState inc.agreed inc.proto).wnd with
  | none =>
    have := TcpProtoSpec.SendStream.synAcked_false_of_wnd_none inc.agreed inc.proto hw
    rw [hsa] at this
    simp at this
    exfalso
    omega
  | some w =>
    obtain ⟨-, -, heff⟩ := hwin hntw w.1 w.2.1 w.2.2 hw
    rw [hfirst, huna]
    simp only [conn.Conn.send] at heff una_le hpw
    have e1 : row.incarnation.send.una.val = row.send.una.val := rfl
    have e2 : row.incarnation.send.window.val = row.send.window.val := rfl
    have sync := C.hrm0.edge_sync hft hntw
    by_cases before : s'.built.plan.seq.val + i < row.send.edge.val
    · right; right
      rw [← UInt32.ofNat_add]
      exact sync.before_edge (by omega) before
    rcases hpw with h0 | hin | ⟨h1, hsu⟩
    · exfalso
      omega
    · have inside := openWindow_cases (send := row.send) hin
      left
      refine ⟨s'.built.plan.seq.val + i - row.send.una.val, ?_,
        ofNat_add_split row.send.una.val s'.built.plan.seq.val i hule⟩
      rw [heff]
      omega
    · by_cases hz : (sndState inc.agreed inc.proto).effWnd = 0
      · right; left
        have hseq : s'.built.plan.seq.val = row.send.una.val := by omega
        have hfd : seg.firstDataSeq = (sndState inc.agreed inc.proto).una := by
          rw [hfirst, huna, hseq]
        have hlen : seg.data.length = 1 := by rw [C.hdlen]; omega
        simp [isEffProbe, adoptedZero, effectiveWindow, hw, hz, hfd, hlen]
      · left
        refine ⟨s'.built.plan.seq.val + i - row.send.una.val, ?_,
          ofNat_add_split row.send.una.val s'.built.plan.seq.val i hule⟩
        omega

end TcpLayerTopEmitSendHOfferedEdgeFill
