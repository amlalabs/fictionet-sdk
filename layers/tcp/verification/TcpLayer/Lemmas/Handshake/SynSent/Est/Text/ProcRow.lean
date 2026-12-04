import TcpLayer.Lemmas.Handshake.SynSent.Est.ProcRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Host.Rto
/-! # SYN-SENT `<SYN,ACK>` with URG, text or FIN: the per-slot clauses of the new row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` whose ACK
acknowledges our SYN moves the connection to ESTABLISHED, and "if there are
other controls or text in the segment, then continue processing at the sixth
step under Section 3.10.7.4 where the URG bit is checked": the urgent pointer
(sixth check), the text (seventh) and the FIN (eighth, to CLOSE-WAIT).

`synAck_text_procRowOk`: `ProcRowOk` of the row such a `<SYN,ACK>` leaves,
for the record after it and the call log with the arrival and any events
after it on the same record (its reactions, and the urgent report when one is
queued). The route is `TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk`'s,
on the row `offered` the steps before the text leave, then across the text
stage (`TcpLayerTopHandshakeSynSentEstText.SynAckAfter`, its `TextShape`, and
`TextKeep` below).

* `TextKeep`, `synAck_text_keep`: `arrive_text` on the ESTABLISHED row the
  steps leave keeps the retransmission, TIME-WAIT and persist timers, the idle
  timer and both idle deadlines as values (`arrive_fin` re-arms them in
  CLOSE-WAIT from the same fields, `arm_idle`), the wake time exact or the
  timers as they were, and the close report; RCV.NXT only moves up, by at most
  the octets it appended to the receive buffer, and the edge stays.
* `synAckTextProcRowOk : SynAckTextProcRowOk`,
  `synAckUrgProcRowOk : SynAckUrgProcRowOk`: the two named inputs of
  `TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves`.
* `synAckTextArriveOk`: `SynAckTextArriveOk` from the shared SYN-SENT facts
  and reactions.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerTopHandshakeSynSentEstText (TextShape note_urgent_early_fin)
open TcpLayerTopCloseArriveSpec (keepAliveVal userTimeoutVal)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextProcRow

section Walk
variable {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## What the text stage keeps -/

/-- The wake time is the earliest of the five timers. -/
def WakeExact (d : conn.Conn B E) : Prop :=
  d.timers.wake.val = min d.timers.retransmit.val (min d.timers.ack.val
    (min d.timers.time_wait.val (min d.timers.persist.val d.timers.idle.val)))

/-- What `arrive_text` keeps of the row `c` it starts from, for the timer,
idle and receive clauses of `ProcRowOk`: the retransmission, TIME-WAIT,
persist and idle timers and the idle deadlines, the wake time exact or the
timers as they were, the close report; RCV.NXT moves up by at least the
octets appended to the receive buffer, the buffer's storage and RCV.WND's
edge stay. -/
structure TextKeep (lwB : PoolProofs.Lawful iR iM) (c d : conn.Conn B E) : Prop where
  retransmit : d.timers.retransmit = c.timers.retransmit
  time_wait : d.timers.time_wait = c.timers.time_wait
  persist : d.timers.persist = c.timers.persist
  idle : d.timers.idle = c.timers.idle
  wake : WakeExact d ∨ d.timers = c.timers
  keep_alive_at : d.keep_alive_at = c.keep_alive_at
  user_timeout_at : d.user_timeout_at = c.user_timeout_at
  close : d.reports.close = c.reports.close
  next : c.recv.next.val ≤ d.recv.next.val
  used : d.recv_buffer.len.val + c.recv.next.val ≤ c.recv_buffer.len.val + d.recv.next.val
  storage : (lwB.view d.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length
  edge : d.recv.edge = c.recv.edge

theorem TextKeep.refl (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E) : TextKeep lwB c c :=
  ⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem TextKeep.trans {lwB : PoolProofs.Lawful iR iM} {a b d : conn.Conn B E}
    (h1 : TextKeep lwB a b) (h2 : TextKeep lwB b d) : TextKeep lwB a d where
  retransmit := h2.retransmit.trans h1.retransmit
  time_wait := h2.time_wait.trans h1.time_wait
  persist := h2.persist.trans h1.persist
  idle := h2.idle.trans h1.idle
  wake := by
    rcases h2.wake with w | w
    · exact Or.inl w
    · rcases h1.wake with v | v
      · left
        unfold WakeExact at v ⊢
        rw [w]
        exact v
      · exact Or.inr (w.trans v)
  keep_alive_at := h2.keep_alive_at.trans h1.keep_alive_at
  user_timeout_at := h2.user_timeout_at.trans h1.user_timeout_at
  close := h2.close.trans h1.close
  next := le_trans h1.next h2.next
  used := by have := h1.used; have := h2.used; omega
  storage := h2.storage.trans h1.storage
  edge := h2.edge.trans h1.edge

/-- The fields the idle deadlines read, kept by `TextShape`. -/
theorem TextShape.idle_fields {c y : conn.Conn B E} (h : TextShape c y) :
    y.keep_alive_owed = c.keep_alive_owed ∧ y.keep_alive_ms = c.keep_alive_ms ∧
    y.send = c.send ∧ y.keep_alive_from = c.keep_alive_from ∧
    y.probes_unanswered = c.probes_unanswered ∧ y.rtt = c.rtt ∧
    y.user_timeout_ms = c.user_timeout_ms ∧ y.probe_answered = c.probe_answered ∧
    y.outstanding_since = c.outstanding_since ∧ y.last_heard = c.last_heard ∧
    y.idle = c.idle ∧ y.last_keep_alive = c.last_keep_alive := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The keep-alive deadline reads the same on an ESTABLISHED row and on an
ESTABLISHED or CLOSE-WAIT row with the same fields (`alive.rs`: both states
are eligible). -/
theorem keepAliveDeadline_open {c d : conn.Conn B E}
    (hc : c.state = .Established) (hd : d.state = .Established ∨ d.state = .CloseWait)
    (owed : d.keep_alive_owed = c.keep_alive_owed) (ms : d.keep_alive_ms = c.keep_alive_ms)
    (send : d.send = c.send) (since : d.keep_alive_from = c.keep_alive_from)
    (probes : d.probes_unanswered = c.probes_unanswered) (rtt : d.rtt = c.rtt)
    (lka : d.last_keep_alive = c.last_keep_alive) :
    keepAliveDeadline d = keepAliveDeadline c := by
  rcases hd with hd | hd <;>
    simp only [keepAliveDeadline, hc, hd, owed, ms, send, since, probes, rtt, lka]

/-- The user-timeout deadline reads the same likewise (`alive.rs`: neither
state is inactive). -/
theorem userTimeoutDeadline_open {c d : conn.Conn B E}
    (hc : c.state = .Established) (hd : d.state = .Established ∨ d.state = .CloseWait)
    (utms : d.user_timeout_ms = c.user_timeout_ms) (send : d.send = c.send)
    (answered : d.probe_answered = c.probe_answered)
    (outstanding : d.outstanding_since = c.outstanding_since)
    (ms : d.keep_alive_ms = c.keep_alive_ms)
    (probes : d.probes_unanswered = c.probes_unanswered) (heard : d.last_heard = c.last_heard)
    (since : d.keep_alive_from = c.keep_alive_from) (rtt : d.rtt = c.rtt) :
    userTimeoutDeadline d = userTimeoutDeadline c := by
  rcases hd with hd | hd <;>
    simp only [userTimeoutDeadline, hc, hd, utms, send, answered, outstanding, ms, probes, heard,
      since, rtt]

/-- `arm_idle` on a CLOSE-WAIT row with the idle fields of an ESTABLISHED row
`c` whose idle deadlines are exact sets the same deadlines and idle timer. -/
theorem arm_values {c c2 : conn.Conn B E} {idl : U64}
    (hidl : idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val)
    (hc : c.state = .Established) (h2 : c2.state = .CloseWait)
    (owed : c2.keep_alive_owed = c.keep_alive_owed) (ms : c2.keep_alive_ms = c.keep_alive_ms)
    (send : c2.send = c.send) (since : c2.keep_alive_from = c.keep_alive_from)
    (probes : c2.probes_unanswered = c.probes_unanswered) (rtt : c2.rtt = c.rtt)
    (utms : c2.user_timeout_ms = c.user_timeout_ms)
    (answered : c2.probe_answered = c.probe_answered)
    (outstanding : c2.outstanding_since = c.outstanding_since)
    (heard : c2.last_heard = c.last_heard)
    (lka : c2.last_keep_alive = c.last_keep_alive)
    (hiss : c.send.iss.val ≤ c.send.una.val)
    (idleMin : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val)
    (idleOn : c.idle = .On → c.keep_alive_at.val = keepAliveDeadline c ∧
      c.user_timeout_at.val = userTimeoutDeadline c)
    (hon : c.idle = .On) :
    keepAliveVal c2 = c.keep_alive_at ∧ userTimeoutVal c2 = c.user_timeout_at ∧
      idl = c.timers.idle := by
  have hka : keepAliveDeadline c2 = keepAliveDeadline c :=
    keepAliveDeadline_open hc (Or.inr h2) owed ms send since probes rtt lka
  have hut : userTimeoutDeadline c2 = userTimeoutDeadline c :=
    userTimeoutDeadline_open hc (Or.inr h2) utms send answered outstanding ms probes heard since rtt
  obtain ⟨k1, k2⟩ := idleOn hon
  have e1 : keepAliveVal c2 = c.keep_alive_at := UScalar.eq_of_val_eq (by
    rw [TcpLayerTopCloseArriveSpec.keepAliveVal_val_eq_keepAliveDeadline, hka, k1])
  have e2 : userTimeoutVal c2 = c.user_timeout_at := UScalar.eq_of_val_eq (by
    rw [TcpLayerTopCloseArriveSpec.userTimeoutVal_val_eq_userTimeoutDeadline c2
      (by rw [send]; exact hiss), hut, k2])
  refine ⟨e1, e2, UScalar.eq_of_val_eq ?_⟩
  rw [hidl, e1, e2, idleMin]

/-- `arrive_fin` on an ESTABLISHED row `b` with no peer FIN and RCV.NXT below
the edge (RFC 9293 section 3.10.7.4, eighth check: CLOSE-WAIT), whose idle
fields are those of an ESTABLISHED row `c` with exact idle deadlines:
`TextKeep`, RCV.NXT still below `LIMIT`. -/
theorem arrive_fin_keep (lwB : PoolProofs.Lawful iR iM) {c b n : conn.Conn B E}
    (hc : c.incarnation.state = .Established) (hb : b.incarnation.state = .Established)
    (hfin : b.incarnation.recv.fin = false)
    (below : b.recv.next.val < b.recv.edge.val) (edge : b.recv.edge.val < seq.LIMIT.val)
    (shape : TextShape c b) (keep : TextKeep lwB c b)
    (hiss : c.send.iss.val ≤ c.send.una.val)
    (idleMin : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val)
    (idleOn : c.idle = .On → c.keep_alive_at.val = keepAliveDeadline c ∧
      c.user_timeout_at.val = userTimeoutDeadline c)
    (run : arrive.Conn.arrive_fin iR iM eR eM b = ok n) :
    TextKeep lwB b n ∧ n.recv.next.val < seq.LIMIT.val := by
  have bounded : b.incarnation.recv.next.val < seq.LIMIT.val := by
    have : b.recv.next.val < seq.LIMIT.val := Nat.lt_trans below edge
    exact this
  obtain ⟨actual, actualRun, -, firstFin⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM b bounded
  rw [run] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨next1, next1Value, _, _, _, established, _⟩ := firstFin hfin
  obtain ⟨off, on⟩ := established hb
  have nextBound : next1.val < seq.LIMIT.val := by
    have b1 : b.incarnation.recv.next.val < b.incarnation.recv.edge.val := below
    have e1 : b.incarnation.recv.edge.val < seq.LIMIT.val := edge
    omega
  have up : b.incarnation.recv.next.val ≤ next1.val := by omega
  cases idle : b.incarnation.idle
  · rw [off idle]
    exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, up, by
      show b.recv_buffer.len.val + b.incarnation.recv.next.val ≤
        b.recv_buffer.len.val + next1.val
      omega, rfl, rfl⟩, nextBound⟩
  · obtain ⟨idl, w, nshape, hidl, hw⟩ := on idle
    obtain ⟨f_owed, f_ms, f_send, f_since, f_probes, f_rtt, f_utms, f_ans, f_os, f_heard,
      f_idle, f_lka⟩ := TextShape.idle_fields shape
    have hon : c.idle = .On := f_idle.symm.trans idle
    obtain ⟨eka, eut, eidl⟩ := arm_values hidl (c := c) hc rfl f_owed f_ms f_send f_since f_probes
      f_rtt f_utms f_ans f_os f_heard f_lka hiss idleMin idleOn hon
    rw [nshape]
    exact ⟨⟨rfl, rfl, rfl, eidl.trans keep.idle.symm, Or.inl hw,
      eka.trans keep.keep_alive_at.symm, eut.trans keep.user_timeout_at.symm, rfl, up, by
      show b.recv_buffer.len.val + b.incarnation.recv.next.val ≤
        b.recv_buffer.len.val + next1.val
      omega, rfl, rfl⟩, nextBound⟩

/-- `arrive_text` on the ESTABLISHED row a `<SYN,ACK>`'s steps leave (no peer
FIN, no kept FIN, RCV.NXT within an edge below `LIMIT`, idle deadlines exact):
`TextKeep`. The urgent step keeps everything it reads; `take_text` keeps the
timers but the delayed-ACK one, recomputing the wake time when it arms that;
`arrive_fin` (`arrive_fin_keep`), the owed ACK and `hold_fin` keep the rest. -/
theorem synAck_text_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (state : c.incarnation.state = .Established) (mask : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (fresh : c.incarnation.recv.fin = false) (hnk : ¬ TcpLayerArrive.KeptFin c)
    (window : c.recv.next.val ≤ c.recv.edge.val) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fits : seg.at.val + seg.text.val ≤ bytes.length)
    (skip : ∀ pos : U64, seq.lift_seq c.recv.next seg.seq = ok pos →
      c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits)
    (hiss : c.send.iss.val ≤ c.send.una.val)
    (idleMin : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val)
    (idleOn : c.idle = .On → c.keep_alive_at.val = keepAliveDeadline c ∧
      c.user_timeout_at.val = userTimeoutDeadline c)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final) :
    TextKeep lwB c final := by
  have bounded := Nat.lt_of_le_of_lt window edge
  have bufferBound : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have used := ring.2.1
    have storage := ring.1
    have usizeBound : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with bits | bits <;> simp [Usize.numBits, bits]
    omega
  have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
  unfold arrive.Conn.arrive_text at run
  rw [state] at run
  simp only [bind_ok, uncurry_apply_pair, TcpLayerTopDataArriveText.arrive_has_spec, lift] at run
  obtain ⟨position, liftRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨textPos, posRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  have sameState : ({ c with incarnation.state := .Established } : conn.Conn B E) = c := by
    rw [← state, unchanged]
  simp only [sameState, Bool.and_true] at run
  have textAfter : c.recv.next.val - textPos.val < 2 ^ UScalarTy.Usize.numBits := by
    have offset := TcpLayerArrive.add_ok position
      (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)) textPos posRun
    have := skip position liftRun
    omega
  obtain ⟨input, urgentRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  -- The urgent pointer.
  have inputFrame : TextShape c input ∧ TextKeep lwB c input ∧
      input.incarnation.state = .Established ∧
      ColdMaskSound input ∧ input.recv.next = c.recv.next ∧ input.recv.edge = c.recv.edge ∧
      input.recv_buffer = c.recv_buffer ∧ input.early = c.early ∧
      input.incarnation.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin input := by
    split at urgentRun
    · obtain ⟨_, _, _, _, actual, _, sound, close, _⟩ :=
        TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec iR iM eR eM c seg c.recv.next
          bounded bufferBound mask
      have marker := note_urgent_early_fin iR iM eR eM _ _ _ _ urgentRun
      rw [urgentRun] at actual
      obtain rfl := TcpLayerArrive.ok_inj actual
      refine ⟨TextShape.of_eq rfl, ⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, close,
        Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, state, sound, rfl, rfl, rfl, rfl, fresh, ?_⟩
      intro kept
      exact hnk ⟨by rw [← marker]; exact kept.1, by rw [← marker]; exact kept.2⟩
    · rw [← TcpLayerArrive.ok_inj urgentRun]
      exact ⟨TextShape.refl c, TextKeep.refl lwB c, state, mask, rfl, rfl, rfl, rfl, fresh, hnk⟩
  obtain ⟨inputShape, inputKeep, inputState, inputMask, inputNext, inputEdge, inputRing,
    inputEarly, inputFin, inputKept⟩ := inputFrame
  obtain ⟨⟨body, whole⟩, textRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [uncurry_apply_pair, bind_ok, TcpLayerTopDataArriveText.arrive_has_spec] at run
  -- The text.
  have bodyFrame : TextShape input body ∧ TextKeep lwB input body ∧
      body.incarnation.state = .Established ∧
      body.incarnation.recv.fin = false ∧ body.recv.next.val ≤ c.recv.edge.val ∧
      body.recv.edge = c.recv.edge := by
    split at textRun
    · obtain ⟨wnd, _, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
      split at textRun
      · obtain ⟨⟨takenWhole, taken⟩, takeRun, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at textRun
        obtain ⟨rfl, rfl⟩ := textRun
        obtain ⟨_, _, _, _, tm, nxt', buf', _, _, _, actual, lower, upper, cap, _, used, _, _, _, _,
            _, rt, tw, per, idl, wake, _⟩ :=
          TcpLayerTopCloseArriveTextSpec.take_text_total_spec iR iM eR eM lwB lwE input seg bytes
            textPos inputMask (by rw [inputRing]; exact ring)
            (by rw [inputEarly, inputRing, inputNext, inputEdge]; exact runs)
            (by rw [inputNext, inputEdge]; exact window)
            (by rw [inputEdge]; exact edge.le) fits (by rw [inputNext]; exact textAfter) inputKept
        rw [takeRun] at actual
        obtain ⟨_, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj actual)
        refine ⟨TextShape.of_eq rfl, ⟨rt, tw, per, idl, wake, rfl, rfl, rfl, lower, ?_, cap, rfl⟩,
          inputState, inputFin, by rw [← inputEdge]; exact upper, inputEdge⟩
        show buf'.len.val + input.recv.next.val ≤ input.recv_buffer.len.val + nxt'.val
        omega
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj textRun)
        exact ⟨TextShape.refl _, TextKeep.refl lwB _, inputState, inputFin,
          by rw [inputNext]; exact window, inputEdge⟩
    · simp only [↓reduceIte] at textRun
      obtain ⟨⟨owed, ws⟩, _, textRun⟩ := TcpLayerArrive.bind_ok_inv textRun
      simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at textRun
      obtain ⟨rfl, _⟩ := textRun
      exact ⟨TextShape.of_eq rfl, ⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl,
        Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, inputState, inputFin,
        by show input.recv.next.val ≤ _; rw [inputNext]; exact window, inputEdge⟩
  obtain ⟨bodyShape, bodyKeep, bodyState, bodyFin, bodyUpper, bodyEdge⟩ := bodyFrame
  have bodyBound : body.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt bodyUpper edge
  obtain ⟨next, finRun, run⟩ := TcpLayerArrive.bind_ok_inv run
  -- The FIN.
  have nextFrame : TextKeep lwB body next ∧ next.recv.next.val < seq.LIMIT.val := by
    split at finRun
    · split at finRun
      · rename_i reached
        have below : body.recv.next.val < body.recv.edge.val := by
          have hb : body.recv.fin = false := bodyFin
          simp only [hb, Bool.false_or, decide_eq_true_eq] at reached
          exact reached
        exact arrive_fin_keep lwB state bodyState bodyFin below (by rw [bodyEdge]; exact edge)
          (inputShape.trans bodyShape) (inputKeep.trans bodyKeep) hiss idleMin idleOn finRun
      · rw [← TcpLayerArrive.ok_inj finRun]
        exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl,
          rfl⟩, bodyBound⟩
    · split at finRun
      · obtain ⟨positionFin, _, finRun⟩ := TcpLayerArrive.bind_ok_inv finRun
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM body next positionFin finRun with
          same | ⟨_, _, held, _, _⟩ | ⟨_, _, -, held, _⟩
        · rw [same]; exact ⟨TextKeep.refl lwB _, bodyBound⟩
        · rw [held]
          exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
            rfl, rfl⟩, bodyBound⟩
        · rw [held]
          exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
            rfl, rfl⟩, bodyBound⟩
      · rw [← TcpLayerArrive.ok_inj finRun]
        exact ⟨TextKeep.refl lwB _, bodyBound⟩
  obtain ⟨nextKeep, nextBound⟩ := nextFrame
  -- No LIMIT reset.
  split at run
  · rename_i reached
    have : seq.LIMIT.val ≤ next.recv.next.val := reached
    omega
  · rw [← TcpLayerArrive.ok_inj run]
    exact inputKeep.trans (bodyKeep.trans nextKeep)

#print axioms synAck_text_keep

end Walk

/-! ## Idle facts across the text stage -/

section Idle
variable {B E : Type}

/-- `IdleEligibleOrUserTimeoutActive` carries from an ESTABLISHED row to an
ESTABLISHED or CLOSE-WAIT row with the same idle fields. -/
theorem idleEligible_open {c d : conn.Conn B E}
    (hd : d.state = .Established ∨ d.state = .CloseWait)
    (idle : d.idle = c.idle) (ka : d.keep_alive_at = c.keep_alive_at)
    (ms : d.keep_alive_ms = c.keep_alive_ms) (owed : d.keep_alive_owed = c.keep_alive_owed)
    (send : d.send = c.send) (ut : d.user_timeout_at = c.user_timeout_at)
    (utms : d.user_timeout_ms = c.user_timeout_ms) (answered : d.probe_answered = c.probe_answered)
    (probes : d.probes_unanswered = c.probes_unanswered)
    (h : IdleEligibleOrUserTimeoutActive c) : IdleEligibleOrUserTimeoutActive d := by
  unfold IdleEligibleOrUserTimeoutActive at h ⊢
  rw [idle, ka, ms, owed, send, ut, utms, answered, probes]
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  have four : HasFourTuple d.state := by rcases hd with hd | hd <;> rw [hd] <;> trivial
  have open3 : d.state = .Established ∨ d.state = .CloseWait ∨ d.state = .FinWait2 := by
    rcases hd with hd | hd
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
  rcases h2 with ⟨a, b, o, _, e⟩ | ⟨a, b, _, f, g⟩
  · exact Or.inl ⟨a, b, o, open3, e⟩
  · exact Or.inr ⟨a, b, four, f, g⟩

end Idle

/-! ## The per-slot clauses of the new row -/

/-- `ProcRowOk` of the row `after` that a `<SYN,ACK>` with an acceptable ACK
and URG, text or FIN leaves on the SYN-SENT row `row` of slot `at_` (the run
of `arrive_syn_sent` on the row at the arrival's clock), for the record
`inc'` after it and the call log with the arrival and the events `rest` after
it on the same record (`hrest`). As `synAck_procRowOk`, on the row `offered`
the steps before the text leave; then across `arrive_text`
(`TcpLayerTopHandshakeSynSentEstText.SynAckAfter` and its `TextShape`,
`synAck_text_keep`). The new log's endpoint trace (`htr`, with the urgent
report `urg` if any) gives `est_fin_none`. -/
theorem synAck_text_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {urg : Option Nat} {rest : List (CallsEv Msg)}
    {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hsack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hst : row.state = .SynSent)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hhold : row.ecn.timer_hold = false)
    (hclock : row.now.val ≤ clock.val)
    -- the native run on the row at the arrival's clock
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { { row with now := clock } with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (hshift : shift = row.agreed.receive_shift)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      shift = ok (rep, after))
    (htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true)
    -- the estimator: `begin_data` (RFC 6298 section 5.7), then the ACK's sample if any
    (hdata : fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok dataRtt)
    (hobs : (rtt = none ∧ after.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config row.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config row.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before and after the arrival
    (hnp : NoProc inc.proto)
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened)
    (hrest : ∀ n ∈ names (toHostLog rest), n = slotRecordId at_ row)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m :: rest)
      (slotRecordId at_ row) after inc') :
    ProcRowOk mem laws config key s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m :: rest)
      at_ after inc' := by
  ------------------------------------------------------------------
  -- The SYN-SENT row before the arrival.
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro h; cases h), (by rw [hcs]; simp), hm⟩
  have o_rwf := (hRows.slot_wf at_ row hslot).recv_ring
  have o_swf := (hRows.slot_wf at_ row hslot).send_ring
  have o_rcap := (hRows.slot_wf at_ row hslot).recv_storage
  have o_scap := (hRows.slot_wf at_ row hslot).send_storage
  have o_ecap := (hRows.slot_wf at_ row hslot).early_rows
  have o_kcap := (hRows.slot_wf at_ row hslot).sacked_rows
  have o_sack := (hRows.slot_wf at_ row hslot).sack_board
  have o_ad := (hRows.slot_wf at_ row hslot).ack_delay_le
  have o_ch := (hRows.slot_wf at_ row hslot).challenge_le
  have o_kam := (hRows.slot_wf at_ row hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ row hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ row hslot).idle_off_iff
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_fl6, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, o_kaf, o_us, o_os, o_lh, o_tx, -, -, -, -, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨o_rfin, o_rlen, o_max1, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have hcfg := (hNB.rtt_min_floor at_ row hslot).2
  have shiftOk : shift.val ≤ 14 := by rw [hshift]; exact o_rs14
  -- RFC 9293 section 3.10.4: a CLOSE in SYN-SENT deletes the TCB, so the live
  -- SYN-SENT row has no FIN.
  have hfinR : row.send.fin = .None := by
    obtain ⟨net, hnet, -⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [hcs]; simp)
    have htr' := htr net hnet
    rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at htr'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, huser, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, hclose, -⟩ := htr'
    have hcc := TcpLayerTopHandshakeSynSentEstProcRow.closeCall_false_of_trace huser hclose hnp
      hm.not_ended
    by_contra hne
    have h1 := (hm.fin_called_iff hft).mp hne
    rw [hcc] at h1
    cases h1
  ------------------------------------------------------------------
  -- The native steps: the row `offered` before the text, the row `after` it.
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, sound, marker, lower, upper, stage, aft⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts _ _ _ _ (bufLaw laws) (runsLaw laws)
      { row with now := clock } mss ws sack seg bytes shift ack ackSet lifted good accepts noRst
      synSet room shiftOk o_rfin o_elen far o_rwf hlt hfit hrun
  have htext : arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst offered seg bytes = ok after := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [htextual] at stage
    exact stage
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts _ _ _ _ { row with now := clock }
      mss ws sack seg shift ack hst o_max1 good shiftOk o_valid o_bnd lifted hheard hagree hmasked
      hack1 rfl hacked hoffered
  obtain ⟨-, edge, -, -, o_recv, -, -, -, -, -, -, o_smss, o_ss, o_rsA, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts _ _ _ _ { row with now := clock } mss ws
      sack seg shift ack shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  -- SEG.ACK = ISS + 1 = SND.MAX: our SYN is the only octet sent and it is acknowledged.
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hack_gt : row.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have hack_le : ack.val ≤ row.send.max.val := Nat.le_of_not_lt hgood.2
  have hmaxv : row.send.max.val = ack.val := by omega
  -- The row before the text against the SYN-SENT row.
  have hO_st : offered.state = .Established := hf.state
  have hO_una : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hf.send]
  have hO_iss : offered.send.iss = row.send.iss := by
    show offered.incarnation.send.iss = _; rw [hf.send]
  have hO_max : offered.send.max = row.send.max := by
    show offered.incarnation.send.max = _; rw [hf.send]
  have hO_fin : offered.send.fin = row.send.fin := by
    show offered.incarnation.send.fin = _; rw [hf.send]
  have hO_win : offered.send.window = core.convert.num.FromU64U16.from seg.window := by
    show offered.incarnation.send.window = _; rw [hf.send]
  have hO_mwin : offered.send.max_window = core.convert.num.FromU64U16.from seg.window := by
    show offered.incarnation.send.max_window = _; rw [hf.send]
  have hO_next : offered.send.next.val = ack.val := by
    show offered.incarnation.send.next.val = _
    rw [hf.send]
    show (if row.incarnation.send.next < ack then ack else row.incarnation.send.next).val = ack.val
    split
    · rfl
    · rename_i h
      have h' : ¬ row.incarnation.send.next.val < ack.val := h
      have hn : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := o_nm
      have hm' : row.incarnation.send.max.val = ack.val := hmaxv
      omega
  have hwinv : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hO_recv : offered.recv = { row.recv with next := nxt, edge := edge, irs := irs, urgent := nxt } :=
    o_recv
  have hO_rnext : offered.recv.next = nxt := by rw [hO_recv]
  have hO_irs : offered.recv.irs = irs := by rw [hO_recv]
  have lower' : nxt.val ≤ offered.recv.edge.val := lower
  have upper' : offered.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  have hO_rbuf : offered.recv_buffer = row.recv_buffer := o_rbuf
  have hO_sbuf : offered.send_buffer = row.send_buffer := hf.send_buffer
  have hO_early : offered.early = row.early := o_early
  have hO_sacked : offered.sacked = row.sacked := hf.sacked
  have hO_settings : offered.settings = row.settings := hf.settings
  have hO_now : offered.now = clock := hf.now
  have hO_idle : offered.idle = row.idle := hf.idle
  have hO_kam : offered.keep_alive_ms = row.keep_alive_ms := by
    show offered.settings.keep_alive_ms = _; rw [hO_settings]
  have hO_owes : offered.owes = true := hf.owes
  have hum : offered.send.una.val = offered.send.max.val := by rw [hO_una, hO_max]; omega
  have hune : offered.send.una ≠ offered.send.iss := by
    intro h
    have h1 := congrArg UScalar.val h
    rw [hO_una, hO_iss] at h1
    omega
  ------------------------------------------------------------------
  -- RCV.WND: offered from the empty receive ring (`offer_window`).
  have k0 := TcpLayerTopHandshakeSynSentEstRow.heard_kept _ _ _ _ _ _ _ hheard
  obtain ⟨a0, ha0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_recv, -, -, -, -, -, -, -, a_rs,
      -, -, -, -, -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec _ _ _ _ _ mss ws seg.stamps sack shift shiftOk
  rw [hagree] at ha0
  obtain rfl := ok_inj ha0
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ hmasked
  have k3 := TcpLayerTopHandshakeSynSentEstRow.syn_acked_kept _ _ _ _ _ acked seg hacked
  have recvA := k3.recv.trans a_recv
  have hdE : acked.incarnation.recv.edge = nxt := by rw [recvA]
  have hdN : acked.incarnation.recv.next = nxt := by rw [recvA]
  have hdbuf : acked.recv_buffer = row.recv_buffer :=
    k3.recv_buffer.trans (a_rbuf.trans k0.recv_buffer)
  have rsA : acked.incarnation.agreed.receive_shift.val ≤ 14 := by
    rw [k3.agreed]
    show (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).receive_shift.val ≤ 14
    rw [TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
    exact a_rs
  obtain ⟨-, e_room, e_win⟩ := TcpLayerTopHandshakeSynSentEstProcRow.offer_window_room _ _ _ _
    (bufLaw laws)
    { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
    offered
    (by show acked.recv_buffer.len.val ≤ _; rw [hdbuf]; exact o_rwf.2.1)
    rsA
    (show acked.incarnation.recv.edge = acked.incarnation.recv.next by rw [hdE, hdN])
    hoffered
  ------------------------------------------------------------------
  -- The SACK scoreboard: empty before any processed segment.
  have hsackO : TcpLayerSackInv.SackBoardInv (runsLaw laws) offered := by
    have hcov := hsack.sack_board hft
    unfold TcpLayerSackInv.SackBoardInv
    rw [hO_sacked]
    refine ⟨o_sack.len_le, o_sack.apart, fun y hy => ?_⟩
    exfalso
    have hpos := TcpLayerTopHandshakeSynSentEstProcRow.apart_pos _ o_sack.apart y hy
    obtain ⟨b, hb, -⟩ := hcov y hy y.1 (le_refl _) hpos
    rw [TcpLayerTopHandshakeSynSentEstProcRow.sackedBlocks_nil_of_noProc hnp] at hb
    cases hb
  -- The held runs: none.
  have hrunsO : TcpLayerSackInv.RunsInv (runsLaw laws) offered.early offered.recv.next.val
      (min offered.recv.edge.val
        (offered.recv.next.val +
          (((bufLaw laws).view offered.recv_buffer.storage).length -
            offered.recv_buffer.len.val))) := by
    have h0 : offered.early.len = 0#usize := by rw [hO_early]; exact o_elen
    refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, ?_⟩
    · rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
    · intro y hy; rw [h0] at hy; simp [TcpLayerSackInv.boardOf] at hy
  ------------------------------------------------------------------
  -- The congestion state `opened` gives (RFC 5681 section 3.1).
  have hO_smss : offered.incarnation.agreed.send_mss = smss := by
    rw [hf.agreed]
    unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    exact (TcpLayerTopHandshakeSynSentEstRow.ite_ecn_fields _ _).1
  have hsmss : smss.val ≤ 65535 := by rw [← hO_smss]; omega
  obtain ⟨c0, hc0, hc0m, -, -, hc0r, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec smss
    row.incarnation.send.iss (TcpLayerTopHandshakeSynSentEstFacts.repairOf sack) hsmss
  obtain rfl := ok_inj (hf.opened.symm.trans hc0)
  have hcg2 : offered.congestion.mss = smss ∧ offered.congestion.recover = row.send.iss := by
    show offered.incarnation.congestion.mss = smss ∧
      offered.incarnation.congestion.recover = row.incarnation.send.iss
    rw [hf.congestion]
    split <;> exact ⟨hc0m, hc0r⟩
  have hcwfO : CongestionWf offered.congestion offered.cc.cubic := by
    unfold CongestionWf
    rw [hcg2.1, hcg2.2]
    exact ⟨hsmss, o_cyc, by omega⟩
  ------------------------------------------------------------------
  -- The RTO after `begin_data` and the ACK's sample (RFC 6298 sections 2 and 5.7).
  have hrto : 1000 ≤ after.rtt.rto.val ∧ after.rtt.rto.val ≤ 60000 := by
    have o_rlo' : 1000 ≤ row.incarnation.rtt.rto.val := o_rlo
    have o_rhi' : row.incarnation.rtt.rto.val ≤ 60000 := o_rhi
    obtain ⟨t', ht', heq⟩ :=
      TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec row.incarnation.rtt)
    rw [hdata] at ht'
    obtain rfl := ok_inj ht'
    have hd : 1000 ≤ dataRtt.rto.val ∧ dataRtt.rto.val ≤ 60000 := by
      have hr := congrArg RttSpec.FiniteTcp.State.rto heq
      simp only [RttSpec.FiniteTcp.beginData, RttProofs.tcp] at hr
      cases hs : row.incarnation.rtt.short_syn_timeout <;> simp [hs] at hr <;> omega
    rcases hobs with ⟨-, he⟩ | ⟨r, obs, valid, -, -, -, hrun'⟩
    · rw [he]; exact hd
    · exact TcpLayerTopHandshakeSynSentEstProcRow.observed_rto_range dataRtt after.rtt row.incarnation.rtt_config valid obs hcfg hd.1
        hd.2 hrun'
  ------------------------------------------------------------------
  -- The idle timers of the row before the text (`heard`, `arm_idle`).
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have hkaoO : offered.keep_alive_owed = conn.KeepAlive.No := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨-, -, e_kao, -⟩ := hf.idle_off hidr
      exact e_kao.trans (d_off hidr).2.2
    | On =>
      obtain ⟨-, -, e_kao, -⟩ := hf.idle_on hidr
      exact e_kao
  have hidleO : (offered.keep_alive_from.val ≤ offered.now.val ∧
        offered.last_heard.val ≤ offered.now.val) ∧
      (offered.user_timeout_at ≠ seq.FAR →
        offered.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple offered.state ∧
        (offered.send.una.val < offered.send.max.val ∨
          (offered.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ offered.probes_unanswered.val))) ∧
      (offered.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive offered ∧
        ∃ t_arm, t_arm ≤ offered.now.val ∧ t_arm < offered.timers.idle.val) ∧
      (offered.timers.idle.val = min offered.keep_alive_at.val offered.user_timeout_at.val ∧
        (offered.keep_alive_ms = seq.FAR → offered.keep_alive_owed = conn.KeepAlive.No) ∧
        (offered.idle = conn.Idle.Off →
          offered.keep_alive_at = seq.FAR ∧ offered.user_timeout_at = seq.FAR ∧
          offered.keep_alive_owed = conn.KeepAlive.No) ∧
        (offered.idle = conn.Idle.On →
          offered.keep_alive_at.val = keepAliveDeadline offered ∧
          offered.user_timeout_at.val = userTimeoutDeadline offered)) := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨e_lh, -, e_kao, e_kaf, e_ka, e_ut, e_idle⟩ := hf.idle_off hidr
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hidr
      have ka' : offered.keep_alive_at = seq.FAR := e_ka.trans f_ka
      have ut' : offered.user_timeout_at = seq.FAR := e_ut.trans f_ut
      have kao' : offered.keep_alive_owed = conn.KeepAlive.No := e_kao.trans f_kao
      have idle' : offered.timers.idle = seq.FAR := UScalar.eq_of_val_eq
        ((congrArg UScalar.val e_idle).trans (d_min.trans (by rw [f_ka, f_ut, Nat.min_self])))
      have kaf' : offered.keep_alive_from = row.keep_alive_from := e_kaf
      have lh' : offered.last_heard = row.last_heard := e_lh
      refine ⟨⟨by rw [kaf', hO_now]; omega, by rw [lh', hO_now]; omega⟩, fun h => absurd ut' h,
        fun h => absurd idle' h, ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, fun h => ?_⟩⟩
      rw [hO_idle, hidr] at h
      cases h
    | On =>
      obtain ⟨e_lh, e_pr, e_kao, e_kaf, e_idle, e_ka, e_ut⟩ := hf.idle_on hidr
      have kaf' : offered.keep_alive_from = clock := e_kaf
      have lh' : offered.last_heard = clock := e_lh
      have kao' : offered.keep_alive_owed = conn.KeepAlive.No := e_kao
      have pr' : offered.probes_unanswered = 0#u8 := e_pr
      have prv : offered.probes_unanswered.val = 0 := by rw [pr']; rfl
      have ut_exact : offered.user_timeout_at.val = userTimeoutDeadline offered :=
        e_ut (fun _ => by
          show offered.send.iss.val ≤ offered.send.una.val
          rw [hO_iss, hO_una]; omega)
      have hut_far : userTimeoutDeadline offered = seq.FAR.val := by
        unfold userTimeoutDeadline
        dsimp only
        split_ifs with h1 h2 h3 h4
        · rfl
        · rfl
        · exfalso; omega
        · exfalso; exact absurd h4.2 (by omega)
        · rfl
      have ut' : offered.user_timeout_at = seq.FAR := UScalar.eq_of_val_eq (ut_exact.trans hut_far)
      have e_idle' : offered.timers.idle.val =
          min offered.keep_alive_at.val offered.user_timeout_at.val := e_idle
      have e_ka' : offered.keep_alive_at.val = keepAliveDeadline offered := e_ka
      refine ⟨⟨by rw [kaf', hO_now], by rw [lh', hO_now]⟩, fun h => absurd ut' h, fun hne => ?_,
        ⟨e_idle', fun _ => kao', fun h => ?_, fun _ => ⟨e_ka', ut_exact⟩⟩⟩
      · have hi : offered.timers.idle.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
        have hb1 := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far offered.keep_alive_at
        have h1 : offered.timers.idle.val = min offered.keep_alive_at.val seq.FAR.val := by
          rw [e_idle', ut']
        have hka_ne : offered.keep_alive_at.val < seq.FAR.val := by omega
        have hkam : offered.keep_alive_ms ≠ seq.FAR := by
          intro hk
          have hkd : keepAliveDeadline offered = seq.FAR.val := by
            unfold keepAliveDeadline
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hk))]
          omega
        have hkd : min (offered.keep_alive_from.val + offered.keep_alive_ms.val) seq.FAR.val ≤
            keepAliveDeadline offered := by
          unfold keepAliveDeadline
          dsimp only
          split_ifs with h1
          · exfalso
            rcases h1 with h | h | h | h
            · exact hkam h
            · simp [hO_st] at h
            · exact h (UScalar.eq_of_val_eq hum.symm)
            · simp [kao'] at h
          all_goals omega
        have hkam1 : 1 ≤ offered.keep_alive_ms.val := by
          rcases o_kam with h | h
          · exact absurd (hO_kam.trans h) hkam
          · rw [hO_kam]; exact h.1
        have hkafv : offered.keep_alive_from.val = offered.now.val := by rw [kaf', hO_now]
        refine ⟨⟨hO_idle.trans hidr, Or.inl ⟨fun h => by rw [h] at hka_ne; omega, hkam, kao',
          Or.inl hO_st, UScalar.eq_of_val_eq hum.symm⟩⟩, offered.now.val, le_refl _, ?_⟩
        omega
      · rw [hO_idle, hidr] at h
        cases h
  ------------------------------------------------------------------
  -- The text stage (RFC 9293 section 3.10.7.4, sixth to eighth checks).
  have nextEq : offered.incarnation.recv.next = nxt := by rw [o_recv]
  have finEq : offered.incarnation.recv.fin = false := by rw [o_recv]; exact o_rfin
  have edgeLim : offered.incarnation.recv.edge.val < seq.LIMIT.val := by
    have : offered.incarnation.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
    rw [hlim]; omega
  have keep := synAck_text_keep (bufLaw laws) (runsLaw laws) hf.state sound
    (by rw [hO_rbuf]; exact o_rwf) hrunsO finEq
    (TcpLayerTopHandshakeSynSentEstText.not_kept_of_far (marker.trans far) edgeLim)
    (by show offered.incarnation.recv.next.val ≤ _; rw [nextEq]; exact lower) edgeLim hfit
    (TcpLayerTopHandshakeSynSentEstText.synAck_skip (by rw [nextEq, hnxtv, hirsv]))
    (by rw [hO_iss, hO_una]; omega) hidleO.2.2.2.1 hidleO.2.2.2.2.2.2 htext
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh⟩ := aft.shape
  -- What the text stage keeps (`TextShape`).
  have e_gen : after.generation = offered.generation := by subst hsh; rfl
  have e_reset : after.reset = offered.reset := by subst hsh; rfl
  have e_reports_close : after.reports.close = offered.reports.close := keep.close
  have e_sbuf : after.send_buffer = offered.send_buffer := by subst hsh; rfl
  have e_sacked : after.sacked = offered.sacked := by subst hsh; rfl
  have e_settings : after.settings = offered.settings := by subst hsh; rfl
  have e_challenge : after.challenge = offered.challenge := by subst hsh; rfl
  have e_idle : after.idle = offered.idle := by subst hsh; rfl
  have e_cfg : after.rtt_config = offered.rtt_config := by subst hsh; rfl
  have e_owes : after.owes = offered.owes := by subst hsh; rfl
  have e_ends : after.ends = offered.ends := by subst hsh; rfl
  have e_send_cold : after.send_cold = offered.send_cold := by subst hsh; rfl
  have e_agreed : after.agreed = offered.agreed := by subst hsh; rfl
  have e_ecn : after.incarnation.ecn = offered.incarnation.ecn := by subst hsh; rfl
  have e_retrans : after.retrans = offered.retrans := by subst hsh; rfl
  have e_os : after.outstanding_since = offered.outstanding_since := by subst hsh; rfl
  have e_reopen : after.reopen = offered.reopen := by subst hsh; rfl
  have e_tw : after.incarnation.tw_at_far = offered.incarnation.tw_at_far := by subst hsh; rfl
  have e_isn : after.incarnation.isn = offered.incarnation.isn := by subst hsh; rfl
  have e_kaf : after.keep_alive_from = offered.keep_alive_from := by subst hsh; rfl
  have e_lh : after.last_heard = offered.last_heard := by subst hsh; rfl
  have e_kao : after.keep_alive_owed = offered.keep_alive_owed := by subst hsh; rfl
  have e_lka : after.last_keep_alive = offered.last_keep_alive := by subst hsh; rfl
  have e_probes : after.probes_unanswered = offered.probes_unanswered := by subst hsh; rfl
  have e_pans : after.probe_answered = offered.probe_answered := by subst hsh; rfl
  have e_kam : after.keep_alive_ms = offered.keep_alive_ms := by subst hsh; rfl
  have e_utm : after.user_timeout_ms = offered.user_timeout_ms := by subst hsh; rfl
  have e_congestion : after.congestion = offered.congestion := by subst hsh; rfl
  have e_cc : after.cc = offered.cc := by subst hsh; rfl
  have e_txb : after.tx_base_sum = offered.tx_base_sum := by subst hsh; rfl
  have e_txm : after.tx_max_len = offered.tx_max_len := by subst hsh; rfl
  have e_irs : after.recv.irs = offered.recv.irs := by subst hsh; rfl
  have e_send : after.send = offered.send := aft.send
  have e_rtt : after.rtt = offered.rtt := aft.rtt
  -- The new row against the SYN-SENT row.
  have hA_st : after.state = .Established ∨ after.state = .CloseWait := by
    rcases aft.state with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hA_ne : after.state ≠ .Closed ∧ after.state ≠ .Listen ∧ after.state ≠ .SynSent ∧
      after.state ≠ .SynReceived ∧ after.state ≠ .TimeWait := by
    rcases hA_st with h | h <;> rw [h] <;>
      exact ⟨(by intro h'; cases h'), (by intro h'; cases h'), (by intro h'; cases h'),
        (by intro h'; cases h'), (by intro h'; cases h')⟩
  have hftA : HasFourTuple after.state := by rcases hA_st with h | h <;> rw [h] <;> trivial
  have hA_una : after.send.una = ack := by rw [e_send]; exact hO_una
  have hA_iss : after.send.iss = row.send.iss := by rw [e_send]; exact hO_iss
  have hA_max : after.send.max = row.send.max := by rw [e_send]; exact hO_max
  have hA_fin : after.send.fin = row.send.fin := by rw [e_send]; exact hO_fin
  have hA_next : after.send.next.val = ack.val := by rw [e_send]; exact hO_next
  have humA : after.send.una.val = after.send.max.val := by rw [e_send]; exact hum
  have huneA : after.send.una ≠ after.send.iss := by rw [e_send]; exact hune
  have hA_gen : after.generation = row.generation := e_gen.trans hf.generation
  have hA_settings : after.settings = row.settings := e_settings.trans hO_settings
  have hA_now : after.now = clock := aft.now.trans hO_now
  have hA_idle : after.idle = row.idle := e_idle.trans hO_idle
  have hA_kam : after.keep_alive_ms = row.keep_alive_ms := by
    show after.settings.keep_alive_ms = _; rw [hA_settings]
  have hA_utm : after.user_timeout_ms = row.user_timeout_ms := by
    show after.settings.user_timeout_ms = _; rw [hA_settings]
  have hA_cfg : after.rtt_config = row.rtt_config := e_cfg.trans hf.rtt_config
  have hA_owes : after.owes = true := e_owes.trans hO_owes
  have hA_sbuf : after.send_buffer = row.send_buffer := e_sbuf.trans hO_sbuf
  have hA_sacked : after.sacked = row.sacked := e_sacked.trans hO_sacked
  have hid : slotRecordId at_ after = slotRecordId at_ row := by
    unfold slotRecordId; rw [hA_gen]
  have hmatchA : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m :: rest)
      (slotRecordId at_ after) after inc' := by
    rw [hid]; exact hmatch'
  have hA_retrans : after.retrans.una_since = row.retrans.una_since ∧
      after.retrans.probe_since = seq.FAR ∧ after.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
    rw [e_retrans]
    show offered.incarnation.retrans.una_since = _ ∧ offered.incarnation.retrans.probe_since = _ ∧
      offered.incarnation.retrans.r2_syn_ms = _
    rw [hf.retrans]
    exact ⟨rfl, rfl, rfl⟩
  have hA_os : after.outstanding_since = row.outstanding_since := e_os.trans hf.outstanding_since
  have hsackA : TcpLayerSackInv.SackBoardInv (runsLaw laws) after := by
    unfold TcpLayerSackInv.SackBoardInv
    rw [e_sacked, aft.send]
    exact hsackO
  have htxA : TxChecksumAndMtuOk after := by
    have e1 : after.ends = row.ends := e_ends.trans hf.ends
    have e2 : after.tx_base_sum = row.tx_base_sum := e_txb.trans hf.tx_base_sum
    have e3 : after.tx_max_len = row.tx_max_len := e_txm.trans hf.tx_max_len
    unfold TxChecksumAndMtuOk
    rw [e1, e2, e3]
    exact o_tx
  have hcwfA : CongestionWf after.congestion after.cc.cubic := by
    rw [e_congestion, e_cc]; exact hcwfO
  -- The idle clauses carry over: the same deadlines, read the same in CLOSE-WAIT.
  have hka_dl : keepAliveDeadline after = keepAliveDeadline offered :=
    keepAliveDeadline_open hO_st hA_st e_kao e_kam e_send e_kaf e_probes e_rtt e_lka
  have hut_dl : userTimeoutDeadline after = userTimeoutDeadline offered :=
    userTimeoutDeadline_open hO_st hA_st e_utm e_send e_pans e_os e_kam e_probes e_lh e_kaf e_rtt
  obtain ⟨⟨i_kaf, i_lh⟩, i_ut, i_pos, i_min, i_owed, i_off, i_on⟩ := hidleO
  -- The receive side: RCV.NXT moved up over the text taken, the edge stays.
  have hv_edge : after.recv.edge.val = offered.recv.edge.val := by rw [aft.edge]
  have hv_next : nxt.val ≤ after.recv.next.val := by
    have := keep.next; rw [hO_rnext] at this; exact this
  have hv_window : after.recv.next.val ≤ after.recv.edge.val := aft.window
  have hv_used := keep.used
  have hv_storage := keep.storage
  have hv_len : after.recv_buffer.len.val ≤ ((bufLaw laws).view after.recv_buffer.storage).length :=
    aft.ring.2.1
  have hv_onext : offered.recv.next.val = nxt.val := by rw [hO_rnext]
  ------------------------------------------------------------------
  exact {
    gen_mono := fun g hg => by
      rw [hA_gen]
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact hRows.gen_mono at_ row g hslot hg
      · have heq : tcpNameId { row := at_, generation := g } = slotRecordId at_ row := by
          simp only [toHostLog, TcpLayerTopDataGeneralProcEvs.procEv, names, List.mem_cons] at hg
          rcases hg with hg | hg
          · exact hg
          · exact hrest _ hg
        have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
        simp only at hg'
        rw [hg']
    cold_mask_sound := aft.sound
    live_no_reset := fun _ => (show after.reset = row.reset from e_reset.trans hf.reset).trans
      (hRows.live_no_reset at_ row hslot (by rw [hst]; intro h; cases h))
    live_no_close_report := fun _ => by
      rw [e_reports_close, show offered.reports = row.reports from hf.reports]
      exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro h; cases h)
    est_fin_none := fun _ => by rw [hA_fin]; exact hfinR
    est_recv_fin := aft.est_fin
    rx_shift_eq := by rw [aft.receiveSize, hO_rbuf]; exact hRows.rx_shift_eq at_ row hslot
    retrans_limits_wf := by rw [hA_retrans.2.2]; exact hRows.retrans_limits_wf at_ row hslot
    syn_una_iss_sync := fun _ => ⟨fun h => (by
      rcases hA_st with h' | h' <;> rw [h'] at h <;> rcases h with h | h <;> cases h),
      fun h => absurd h huneA⟩
    ts_offset_sync := fun _ => by
      rw [show after.send_cold = row.send_cold from e_send_cold.trans hf.send_cold,
        show after.ends = row.ends from e_ends.trans hf.ends]
      exact hRows.ts_offset_sync at_ row hslot hft
    receive_shift_sync := fun _ => by
      have hrsA : after.agreed.receive_shift = (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws
          shift).2.1 := by
        rw [e_agreed]
        show offered.incarnation.agreed.receive_shift = _
        rw [hf.agreed, TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
      have hscA : after.agreed.scaling = (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws
          shift).2.2 := by
        rw [e_agreed]
        show offered.incarnation.agreed.scaling = _
        rw [hf.agreed]
        unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
        exact TcpLayerTopHandshakeSynSentEstProcRow.ite_ecn_scaling _ _
      rcases hA_st with h | h <;> rw [h, hscA, hrsA] <;> cases ws <;>
        first
          | rfl
          | (show shift.val = tcpShiftFor config.receive_bytes.val
             rw [hshift]; exact o_rsv)
    pre_sync_clean := by
      rcases hA_st with h | h <;> rw [h] <;>
        exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    send_max_le_buf := fun _ => by
      have ht : textStart after = max ack.val (row.send.iss.val + 1) := by
        unfold textStart; rw [hA_una, hA_iss]
      rw [ht, hA_fin, hfinR, hA_max]
      simp only
      omega
    slot_wf := by
      refine ⟨aft.ring, by rw [hA_sbuf]; exact o_swf,
        by rw [aft.receiveSize, hO_rbuf]; exact o_rcap, by rw [hA_sbuf]; exact o_scap,
        by rw [aft.earlySize, hO_early]; exact o_ecap, by rw [hA_sacked]; exact o_kcap, hsackA,
        aft.runs,
        by show after.settings.ack_delay_ms.val ≤ 200; rw [hA_settings]; exact o_ad,
        by
          rw [show after.challenge = row.challenge from e_challenge.trans hf.challenge, hA_settings]
          exact o_ch,
        by rw [hA_kam]; exact o_kam, by rw [hA_utm]; exact o_utm,
        by rw [hA_idle, hA_kam, hA_utm]; exact o_iff,
        fun h => absurd h hA_ne.1, fun h => absurd h hA_ne.2.1,
        fun _ => ?_⟩
      have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
      have hv_una : after.send.una.val = ack.val := by rw [hA_una]
      have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
      have hv_win : after.send.window.val = seg.window.val := by rw [e_send, hO_win, hwinv]
      have hv_mwin : after.send.max_window.val = seg.window.val := by
        rw [e_send, hO_mwin, hwinv]
      have hv_irs : after.recv.irs.val = irs.val := by rw [e_irs, hO_irs]
      have hv_us : after.retrans.una_since.val = row.retrans.una_since.val := by
        rw [hA_retrans.1]
      have hv_os : after.outstanding_since.val = row.outstanding_since.val := by rw [hA_os]
      have hv_now : after.now.val = clock.val := by rw [hA_now]
      have hv_kaf : after.keep_alive_from.val ≤ after.now.val := by
        rw [e_kaf, aft.now]; exact i_kaf
      have hv_lh : after.last_heard.val ≤ after.now.val := by
        rw [e_lh, aft.now]; exact i_lh
      have hv_rs : after.agreed.receive_shift = offered.incarnation.agreed.receive_shift := by
        rw [e_agreed]
      have ew : offered.recv.edge.val - offered.recv.next.val ≤
          65535 * 2 ^ offered.incarnation.agreed.receive_shift.val := e_win
      have er : offered.recv.edge.val - offered.recv.next.val ≤
          ((bufLaw laws).view offered.recv_buffer.storage).length - offered.recv_buffer.len.val :=
        e_room
      have hnextO : offered.recv.next.val ≤ after.recv.next.val := keep.next
      have hlenO : offered.recv_buffer.len.val ≤
          ((bufLaw laws).view offered.recv_buffer.storage).length := by
        rw [hO_rbuf]; exact o_rwf.2.1
      have e_winA : after.recv.edge.val - after.recv.next.val ≤
          65535 * 2 ^ after.agreed.receive_shift.val := by
        rw [hv_rs]
        omega
      have e_roomA : after.recv.edge.val - after.recv.next.val ≤
          ((bufLaw laws).view after.recv_buffer.storage).length - after.recv_buffer.len.val := by
        omega
      have hfrA : finRoom after.send.fin = finRoom row.send.fin := by rw [hA_fin]
      have hfr1 := finRoom_le_one row.send.fin
      have hceil : sendEnd after + 3 + isnRoom after ≤ seq.LIMIT.val := by
        -- Our SYN acknowledged: SND.UNA = ISS + 1, where the queue already started.
        have hse := o_fl6.2
        have hI : isnRoom after = isnRoom row := by
          unfold isnRoom
          rw [show after.incarnation.isn = row.incarnation.isn from e_isn.trans hf.isn]
        rw [hI]
        unfold sendEnd textStart at hse ⊢
        rw [hA_una, hA_iss, hA_sbuf, hA_fin, hfinR]
        rw [hfinR] at hse
        dsimp only at hse ⊢
        omega
      exact ⟨by rw [hv_iss]; exact o_cyc, by omega, by omega, by omega, by omega, ⟨by omega, hceil⟩,
        by omega, by omega, by rw [e_agreed]; exact o_ss, by rw [e_agreed]; exact o_rsA,
        by omega, by omega, hv_window, by omega, e_winA,
        by omega, by rw [hA_cfg]; exact o_valid, by rw [e_rtt]; exact hf.rtt_bounded,
        hrto.1, hrto.2, hv_kaf, by omega, by omega, hv_lh, htxA, hcwfA,
        fun at' h => (by rw [hA_fin, hfinR] at h; cases h), e_roomA,
        Or.inl hA_retrans.2.1, hmatchA, by rw [hA_gen]; exact o_gen⟩
    rto_floor := fun hne => absurd (show after.timers.retransmit = seq.FAR from
      keep.retransmit.trans hf.retransmit) hne
    persist_floor := fun hne => by
      have hp : after.timers.persist = row.timers.persist := keep.persist.trans hf.persist
      rw [hp] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact hne
      exact ⟨t, by rw [hA_now]; omega, h2⟩
    persist_at_una := fun _ => Or.inl (UScalar.eq_of_val_eq (by rw [hA_next, hA_una]))
    time_wait_exact := fun h => absurd h hA_ne.2.2.2.2
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by rw [hst]; intro h; cases h)
      exact ⟨(keep.time_wait.trans
          (show offered.timers.time_wait = row.timers.time_wait from hf.time_wait)).trans t1,
        (show after.incarnation.tw_at_far = row.incarnation.tw_at_far from
          e_tw.trans hf.tw_at_far).trans t2⟩
    user_timeout_valid := fun h => by
      rw [keep.user_timeout_at] at h
      obtain ⟨u1, -, u3⟩ := i_ut h
      refine ⟨by rw [e_utm]; exact u1, hftA, ?_⟩
      rw [e_send, e_kam, e_probes]
      exact u3
    idle_positive_and_eligible := fun h => by
      rw [keep.idle] at h ⊢
      obtain ⟨p1, t, p2, p3⟩ := i_pos h
      refine ⟨idleEligible_open hA_st e_idle keep.keep_alive_at e_kam e_kao e_send
        keep.user_timeout_at e_utm e_pans e_probes p1, t, by rw [aft.now]; exact p2, p3⟩
    idle_deadlines_exact := by
      refine ⟨by rw [keep.idle, keep.keep_alive_at, keep.user_timeout_at]; exact i_min,
        fun h => by rw [e_kao]; exact i_owed (e_kam.symm.trans h), fun h => ?_, fun h => ?_,
        KaOwedDue.of_no (e_kao.trans hkaoO)⟩
      · rw [keep.keep_alive_at, keep.user_timeout_at, e_kao]
        exact i_off (e_idle.symm.trans h)
      · rw [keep.keep_alive_at, keep.user_timeout_at, hka_dl, hut_dl]
        exact i_on (e_idle.symm.trans h)
    rtt_min_floor := by rw [hA_cfg]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := by
      rcases keep.wake with w | w
      · exact w
      · have hw : offered.timers.wake.val = min seq.FAR.val (min offered.timers.persist.val
            (min offered.timers.time_wait.val (min offered.timers.ack.val
              offered.timers.idle.val))) := hf.wake
        have hr : offered.timers.retransmit = seq.FAR := hf.retransmit
        rw [w, hr]
        have b1 := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far offered.timers.persist
        have b2 := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far offered.timers.time_wait
        have b3 := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far offered.timers.ack
        have b4 := TcpLayerTopHandshakeSynSentEstProcRow.u64_le_far offered.timers.idle
        omega
    owed_conn_replies := fun _ => Or.inl hA_owes
    active_open_syn_due := fun h => absurd h hA_ne.2.2.1
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨hA_ne.1, hA_ne.2.1, hA_ne.2.2.1, Or.inl ⟨aft.ack_owed, hA_owes⟩⟩
    unacked_rto_armed := fun t0 ht0 => by
      exfalso
      have hlt' : after.send.iss.val < after.send.max.val := by
        rw [hA_iss, hA_max]; omega
      obtain ⟨-, n_una, n_nxt, -⟩ := hmatchA.snd_sync hftA hlt'
      have heo : TcpProtoSpec.earliestOutstanding inc'.agreed inc'.proto = none := by
        show (if (sndState inc'.agreed inc'.proto).iss.isSome &&
            (sndState inc'.agreed inc'.proto).una != (sndState inc'.agreed inc'.proto).nxt
          then some (sndState inc'.agreed inc'.proto).una else none) = none
        rw [n_una, n_nxt, humA]
        simp
      rw [heo] at ht0
      cases ht0
    unacked_retransmit_armed := fun hlt => absurd hlt (by omega)
    zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl (Or.inl hA_owes), fun _ => Or.inl (Or.inl hA_owes)⟩
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => Or.inl hA_owes
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun h => absurd hmatchA.no_pending_obl h
    from_tw_clear := by
      rw [show after.reopen = row.reopen from e_reopen.trans hf.reopen]
      cases h : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact h).1
        rw [hst] at h1
        cases h1
    ecn_hold_clock := fun _ _ h _ => by
      have h' : after.incarnation.ecn.timer_hold = true := h
      rw [e_ecn, hf.ecn] at h'
      rw [hhold] at h'
      cases h'
    fresh_isn := by rcases hA_st with h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }

#print axioms synAck_text_procRowOk

/-! ## The two named inputs -/

/-- `SynAckTextProcRowOk`: the record without an urgent report, the reactions
after the arrival. -/
theorem synAckTextProcRowOk : TcpLayerTopHandshakeSynSentEstTextArrive.SynAckTextProcRowOk := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l at_ row after init inc clock a' x m rtt cg mss
    ws sack seg bytes shift ack rep dataRtt hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet
    lifted good accepts noRst synSet room hshift hlt hfit hrun htextual hdata hobs hnp htr hmatch'
  exact synAck_text_procRowOk hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet lifted good
    accepts noRst synSet room hshift hlt hfit hrun htextual hdata hobs hnp htr
    (fun n hn => by
      rw [TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls] at hn
      exact TcpLayerTopHandshakeSynSentEstProcRow.names_map_conn _ _ _ _ hn)
    hmatch'

#print axioms synAckTextProcRowOk

/-- `SynAckUrgProcRowOk`: the record with the urgent report `urg` the run
queued, the reactions then the report after the arrival. -/
theorem synAckUrgProcRowOk : TcpLayerTopHandshakeSynSentEstTextUrg.SynAckUrgProcRowOk := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l at_ row after init inc clock a' x m rtt cg mss
    ws sack seg bytes shift ack rep dataRtt urg hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet
    lifted good accepts noRst synSet room hshift hlt hfit hrun htextual _hrepNone _hrepSome hdata
    hobs hnp htr hmatch'
  exact synAck_text_procRowOk hR hRows hNB hslot hcs hm hsack hst far hhold hclock ackSet lifted good
    accepts noRst synSet room hshift hlt hfit hrun htextual hdata hobs hnp htr
    (fun n hn => by
      rw [TcpLayerTopHandshakeSynSentEstTextUrg.toHostLog_synAckUrgRest] at hn
      exact TcpLayerTopHandshakeSynSentEstProcRow.names_map_conn _ _ _ _ hn)
    hmatch'

#print axioms synAckUrgProcRowOk

/-- `SynAckTextArriveOk` from the shared SYN-SENT facts and reactions: every
leaf of the `<SYN,ACK>` with URG, text or FIN
(`TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves`), with
the window of our SYN (`synWindowOk`) and the two `ProcRowOk` inputs above. -/
theorem synAckTextTakenOk (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk) :
    TcpLayerTopHandshakeSynSentEstTextCompose.SynAckTextTakenOk :=
  TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves facts react
    TcpLayerTopHandshakeSynSentEstTextArrive.synWindowOk synAckTextProcRowOk synAckUrgProcRowOk

/-- `SynAckTextArriveOk`: the plain arrival of `synAckTextTakenOk`. -/
theorem synAckTextArriveOk (facts : TcpLayerTopHandshakeSynSentEstArrive.SynSentFactsOk)
    (react : TcpLayerTopHandshakeSynSentEstArrive.SynAckReactOk) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of_taken
    (synAckTextTakenOk facts react)

#print axioms synAckTextTakenOk
#print axioms synAckTextArriveOk

end TcpLayerTopHandshakeSynSentEstTextProcRow
