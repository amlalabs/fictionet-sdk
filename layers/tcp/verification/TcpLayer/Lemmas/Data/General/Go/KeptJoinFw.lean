import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # Text that reaches a retained FIN on a FIN-WAIT-1 or FIN-WAIT-2 row: the text stage
(`TcpLayerTopDataGeneralGoKeptJoinFw`)

RFC 9293 section 3.10.7.4, eighth check. A FIN-WAIT-1 or FIN-WAIT-2 row holding the peer's FIN
above RCV.NXT (`TcpLayerArrive.KeptFin`) takes that FIN once the text before it arrives (the
native receive path, `join_early_held` then `arrive_fin` in arrive.rs). FIN-WAIT-1: "If our FIN
has been ACKed (perhaps in this segment), then enter TIME-WAIT, start the time-wait timer, turn
off the other timers; otherwise, enter the CLOSING state." FIN-WAIT-2: "Enter the TIME-WAIT
state. Start the time-wait timer, turn off the other timers."

`go_text_stage_joins_retained_fin_fw` is the FIN-WAIT analog of
`TcpLayerTopDataGeneralGo.go_text_stage_joins_retained_fin` (ESTABLISHED to CLOSE-WAIT): the text
stage on the row `c5` the ECN steps left, with the state move (`KeptFinWaitMove`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerSackInv (RunsInv boardOf)
open TcpLayerTopCloseArriveTextSpec (TailFrame OpenTextStep tailFrame_facts)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoKeptJoinFw

variable {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Our FIN is acknowledged on row `c`: sent at `at'` and SND.UNA past it (the test
`arrive_fin` makes in FIN-WAIT-1, arrive.rs). -/
abbrev OurFinAcked (c : conn.Conn B E) : Prop :=
  ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < c.send.una.val

/-- The state move when the peer's FIN is taken from FIN-WAIT-1 or FIN-WAIT-2 (RFC 9293
section 3.10.7.4, eighth check), with the timers each move leaves: FIN-WAIT-1 with our FIN not
acknowledged to CLOSING, the retransmission timer kept; FIN-WAIT-1 with our FIN acknowledged, or
FIN-WAIT-2, to TIME-WAIT with the time-wait timer started and the retransmission, persist and
idle timers, the keep-alive and user-timeout deadlines off (`enter_time_wait`, conn.rs). -/
def KeptFinWaitMove (c5 c6 : conn.Conn B E) : Prop :=
  (c5.state = .FinWait1 ∧ ¬ OurFinAcked c5 ∧ c6.state = .Closing ∧
    c6.timers.retransmit = c5.timers.retransmit) ∨
  (((c5.state = .FinWait1 ∧ OurFinAcked c5) ∨ c5.state = .FinWait2) ∧ c6.state = .TimeWait ∧
    c6.timers.retransmit = seq.FAR ∧ c6.timers.persist = seq.FAR ∧ c6.timers.idle = seq.FAR ∧
    c6.timers.time_wait.val = min (c5.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
    c6.keep_alive_at = seq.FAR ∧ c6.user_timeout_at = seq.FAR ∧
    c6.incarnation.tw_at_far = decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val))

/-- `KeptFinWaitMove` read on rows that agree with `a` and `b` in what it reads. -/
theorem KeptFinWaitMove.congr {a a' b b' : conn.Conn B E} (h : KeptFinWaitMove a b)
    (s : a'.state = a.state) (snd : a'.send = a.send) (nw : a'.now = a.now)
    (rt : a'.timers.retransmit = a.timers.retransmit) (bs : b'.state = b.state)
    (bt : b'.timers = b.timers) (bk : b'.keep_alive_at = b.keep_alive_at)
    (bu : b'.user_timeout_at = b.user_timeout_at)
    (bw : b'.incarnation.tw_at_far = b.incarnation.tw_at_far) : KeptFinWaitMove a' b' := by
  unfold KeptFinWaitMove OurFinAcked
  rw [s, snd, nw, rt, bs, bt, bk, bu, bw]
  exact h

/-- **The text stage on FIN-WAIT-1 or FIN-WAIT-2 when the in-order text reaches the backing run
of a retained FIN** (`KeptFin`; RFC 9293 section 3.10.7.4, eighth check): the FIN is taken, RCV.NXT
one past it, the early runs cleared, the ACK owed, the received octets through the FIN in the ring
(`BackedFinReceiveBytes`), the send side, the congestion state, the clock and the RTT state kept
(`TailFrame`), and the state moved as `KeptFinWaitMove` says. The text stage does not read the
ACK, so this holds for every ACK class. -/
theorem go_text_stage_joins_retained_fin_fw (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {position textPosition : U64}
    (h5recv : c5.recv = c.recv) (h5st : c5.state = .FinWait1 ∨ c5.state = .FinWait2)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hedge : c.recv.edge.val < seq.LIMIT.val) (hrfin : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (finOk : (sg.flags &&& arrive.FIN) = 0#u8 ∨
      TcpLayerTopCloseArrivePeerFinKeptJoin.FinPastKept iR iM lwB c sg textPosition)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (reaches : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val))
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    KeptFinWaitMove c5 c6 ∧ c6.recv.fin = true ∧
    c6.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
    c6.early.len = 0#usize ∧ c6.recv.edge = c.recv.edge ∧ c6.recv.irs = c.recv.irs ∧
    c6.ack_owed = true ∧ c6.now = c5.now ∧ c6.rtt = c5.rtt ∧
    c6.recv.unacknowledged = core.num.U8.saturating_add c5.recv.unacknowledged 1#u8 ∧
    c6.send = c5.send ∧ c6.congestion = c5.congestion ∧ TailFrame c5 c6 ∧ ColdMaskSound c6 ∧
    (∃ u : conn.Conn B E,
      (if ((sg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c5 sg c5.recv.next else ok c5) = ok u ∧
      u = { c5 with
        incarnation.cold_mask := u.cold_mask,
        incarnation.recv := { c5.recv with urgent := u.recv.urgent },
        reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
      ((sg.flags &&& arrive.URG) = 0#u8 → u = c5) ∧ c6.reports = u.reports) ∧
    ∃ beforeFin : conn.Conn B E,
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes
        textPosition ∧
      c6.recv_buffer = beforeFin.recv_buffer ∧ c6.early.rows = beforeFin.early.rows ∧
      (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length := by
  have keptC5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, stageFin]
    exact kept
  have state5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 :=
    Or.inr h5st
  obtain ⟨beforeFin, afterFin, final, arrived, finish, atFin, bState, bSend, bNow, consumed, next,
    received, sameRing, empty, finalEdge, finalIrs, -, shapeBefore, shapeFinal⟩ :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.arrive_text_reaches_backed_fin_past iR iM eR eM lwB lwE
      c5 sg bytes position textPosition state5 mask
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv, stageRing]; exact hruns)
      keptC5 (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hrfin)
      (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
      (by rw [h5recv]; exact newText)
      (finOk.imp id (fun ⟨f1, f2, f3, f4, f5⟩ => ⟨f1, f2, by rw [stageFin]; exact f3,
        by rw [h5recv, stageRing]; exact f4, f5⟩)) hbytes
      (by rw [stageRuns, h5recv, stageRing, stageFin]; exact reaches)
  rw [hc6] at arrived
  obtain rfl := TcpLayerArrive.ok_inj arrived
  have bounded : c5.recv.next.val ≤ c5.recv.edge.val := keptC5.1.trans keptC5.2.le
  have step : OpenTextStep c5 c6 :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_open_frame iR iM eR eM lwB lwE state5 mask
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv, stageRing]; exact hruns)
      bounded (by rw [h5recv]; exact hedge) hbytes hc6
  have c5fin : c5.recv.fin = false := by rw [h5recv]; exact hrfin
  have owed : c6.ack_owed = true := by
    rcases step.fin with ⟨-, e⟩ | ⟨-, o, -⟩
    · rw [consumed, c5fin] at e; cases e
    · exact o
  obtain ⟨-, sendK, nowK, rttK⟩ := tailFrame_facts step.frame
  have congK : c6.congestion = c5.congestion := by rw [step.frame]
  obtain ⟨u, uRun, uShape, uSame, bfShape, bfRows⟩ := shapeBefore
  have bfRep : beforeFin.reports = u.reports := by rw [bfShape]
  rw [uShape] at bfShape
  have bfFin : beforeFin.recv.fin = false :=
    (congrArg (fun x : conn.Conn B E => x.recv.fin) bfShape).trans
      (by change c5.recv.fin = false; exact c5fin)
  have bfNext : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [atFin, stageFin]; exact Nat.lt_trans kept.2 hedge
  obtain ⟨af, afRun, -, afSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM
    beforeFin bfNext
  rw [finish] at afRun
  have eAfter := TcpLayerArrive.ok_inj afRun
  subst eAfter
  obtain ⟨_, _, _, _, _, -, wait1, wait2, -⟩ := afSpec bfFin
  obtain ⟨ao, tm, c6eq, tmRt, tmTw, tmPers, tmIdle, -⟩ := shapeFinal
  have st6 : c6.state = afterFin.state := by rw [c6eq]
  have rows6 : c6.early.rows = afterFin.early.rows := by rw [c6eq]
  have rep6 : c6.reports = afterFin.reports := by rw [c6eq]
  have un6 : c6.recv.unacknowledged =
      core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 := by rw [c6eq]
  have bfUn : beforeFin.recv.unacknowledged = c5.recv.unacknowledged := by rw [bfShape]
  have kaf6 : c6.keep_alive_at = afterFin.keep_alive_at := by rw [c6eq]
  have utf6 : c6.user_timeout_at = afterFin.user_timeout_at := by rw [c6eq]
  have twf6 : c6.incarnation.tw_at_far = afterFin.incarnation.tw_at_far := by rw [c6eq]
  have rt6 : c6.timers.retransmit = afterFin.timers.retransmit := by rw [c6eq]; exact tmRt
  have pe6 : c6.timers.persist = afterFin.timers.persist := by rw [c6eq]; exact tmPers
  have id6 : c6.timers.idle = afterFin.timers.idle := by rw [c6eq]; exact tmIdle
  have tw6 : c6.timers.time_wait = afterFin.timers.time_wait := by rw [c6eq]; exact tmTw
  have bNowV : beforeFin.now.val = c5.now.val := by rw [bNow]
  -- the TIME-WAIT arm, from `enter_time_wait`'s shape
  have intoTw : ∀ tm0 : conn.Timers,
      afterFin.state = .TimeWait → afterFin.timers = tm0 →
      afterFin.keep_alive_at = seq.FAR → afterFin.user_timeout_at = seq.FAR →
      afterFin.incarnation.tw_at_far =
        decide (beforeFin.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) →
      tm0.retransmit = seq.FAR → tm0.persist = seq.FAR → tm0.idle = seq.FAR →
      tm0.time_wait.val = min (beforeFin.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val →
      c6.state = .TimeWait ∧
      c6.timers.retransmit = seq.FAR ∧ c6.timers.persist = seq.FAR ∧ c6.timers.idle = seq.FAR ∧
      c6.timers.time_wait.val = min (c5.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c6.keep_alive_at = seq.FAR ∧ c6.user_timeout_at = seq.FAR ∧
      c6.incarnation.tw_at_far = decide (c5.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    intro tm0 ast atm akf aut atf r p i t
    refine ⟨st6.trans ast, by rw [rt6, atm]; exact r, by rw [pe6, atm]; exact p,
      by rw [id6, atm]; exact i, by rw [tw6, atm, t, bNowV], kaf6.trans akf, utf6.trans aut,
      by rw [twf6, atf, bNowV]⟩
  have closingTimer : afterFin.state = .Closing → c6.timers.retransmit = c5.timers.retransmit := by
    intro ast
    rcases step.timer with t | ⟨tw, -⟩
    · exact t
    · rw [st6, ast] at tw; cases tw
  have move : KeptFinWaitMove c5 c6 ∧ c6.early.rows = beforeFin.early.rows ∧
      c6.reports = beforeFin.reports ∧
      c6.recv.unacknowledged =
        core.num.U8.saturating_add beforeFin.recv.unacknowledged 1#u8 := by
    rcases h5st with h1 | h2
    · obtain ⟨unsent, sent⟩ := wait1 (bState.trans h1)
      cases hxf : c5.send.fin with
      | Sent at' =>
        have bxf : beforeFin.send.fin = .Sent at' := by rw [bSend]; exact hxf
        obtain ⟨acked, pending⟩ := sent at' bxf
        by_cases done : beforeFin.send.una.val > at'.val
        · obtain ⟨tm0, e, r, -, p, i, t, -⟩ := acked done
          have doneC : at'.val < c5.send.una.val := by rw [← bSend]; exact done
          obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := intoTw tm0 (by rw [e]) (by rw [e])
            (by rw [e]) (by rw [e]) (by rw [e]) r p i t
          exact ⟨Or.inr ⟨Or.inl ⟨h1, at', hxf, doneC⟩, a1, a2, a3, a4, a5, a6, a7, a8⟩,
            by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
        · have notAcked : ¬ OurFinAcked c5 := by
            rintro ⟨at2, h2', lt⟩
            rw [hxf] at h2'
            cases h2'
            exact done (by rw [bSend]; exact lt)
          obtain ⟨off, on⟩ := pending done
          cases idle : beforeFin.idle with
          | Off =>
            have e := off idle
            have ast : afterFin.state = .Closing := by rw [e]
            exact ⟨Or.inl ⟨h1, notAcked, st6.trans ast, closingTimer ast⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
          | On =>
            obtain ⟨_, _, e, -⟩ := on idle
            have ast : afterFin.state = .Closing := by rw [e]
            exact ⟨Or.inl ⟨h1, notAcked, st6.trans ast, closingTimer ast⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
      | None =>
        have notAcked : ¬ OurFinAcked c5 := by
          rintro ⟨at2, h2', -⟩; rw [hxf] at h2'; cases h2'
        obtain ⟨off, on⟩ := unsent (Or.inl ((congrArg (fun s => s.fin) bSend).trans hxf))
        cases idle : beforeFin.idle with
        | Off =>
          have e := off idle
          have ast : afterFin.state = .Closing := by rw [e]
          exact ⟨Or.inl ⟨h1, notAcked, st6.trans ast, closingTimer ast⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := on idle
          have ast : afterFin.state = .Closing := by rw [e]
          exact ⟨Or.inl ⟨h1, notAcked, st6.trans ast, closingTimer ast⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
      | Queued =>
        have notAcked : ¬ OurFinAcked c5 := by
          rintro ⟨at2, h2', -⟩; rw [hxf] at h2'; cases h2'
        obtain ⟨off, on⟩ := unsent (Or.inr ((congrArg (fun s => s.fin) bSend).trans hxf))
        cases idle : beforeFin.idle with
        | Off =>
          have e := off idle
          have ast : afterFin.state = .Closing := by rw [e]
          exact ⟨Or.inl ⟨h1, notAcked, st6.trans ast, closingTimer ast⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := on idle
          have ast : afterFin.state = .Closing := by rw [e]
          exact ⟨Or.inl ⟨h1, notAcked, st6.trans ast, closingTimer ast⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
    · obtain ⟨tm0, e, r, -, p, i, t, -⟩ := wait2 (bState.trans h2)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := intoTw tm0 (by rw [e]) (by rw [e])
        (by rw [e]) (by rw [e]) (by rw [e]) r p i t
      exact ⟨Or.inr ⟨Or.inr h2, a1, a2, a3, a4, a5, a6, a7, a8⟩, by rw [rows6, e], by rw [rep6, e], by rw [un6, e]⟩
  refine ⟨move.1, consumed, by rw [next, stageFin], empty, by rw [finalEdge, h5recv],
    by rw [finalIrs, h5recv], owed, nowK, rttK, move.2.2.2.trans (by rw [bfUn]), sendK, congK, step.frame,
    step.sound, ⟨u, uRun, uShape, uSame, move.2.2.1.trans bfRep⟩,
    beforeFin, ?_, sameRing, move.2.1, by rw [bfRows, stageRuns]⟩
  simpa only [TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes, h5recv, stageRing, stageRuns,
    stageFin] using received

end TcpLayerTopDataGeneralGoKeptJoinFw
