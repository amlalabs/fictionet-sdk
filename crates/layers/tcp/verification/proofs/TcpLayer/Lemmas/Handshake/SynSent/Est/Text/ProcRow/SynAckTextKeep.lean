import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Take.Text
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveText

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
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
-/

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
    y.retrans = c.retrans ∧ y.last_heard = c.last_heard ∧
    y.idle = c.idle ∧ y.last_keep_alive = c.last_keep_alive ∧
    y.incarnation.idle_timeout_from = c.incarnation.idle_timeout_from := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TextShape.keep_alive_intvl_ms {c y : conn.Conn B E} (h : TextShape c y) :
    y.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- The keep-alive deadline reads the same on an ESTABLISHED row and on an
ESTABLISHED or CLOSE-WAIT row with the same fields (`alive.rs`: both states
are eligible). -/
theorem keepAliveDeadline_open {c d : conn.Conn B E}
    (hc : c.state = .Established) (hd : d.state = .Established ∨ d.state = .CloseWait)
    (owed : d.keep_alive_owed = c.keep_alive_owed) (ms : d.keep_alive_ms = c.keep_alive_ms)
    (send : d.send = c.send) (since : d.keep_alive_from = c.keep_alive_from)
    (probes : d.probes_unanswered = c.probes_unanswered) (rtt : d.rtt = c.rtt)
    (lka : d.last_keep_alive = c.last_keep_alive)
    (held : d.send_buffer.len = c.send_buffer.len)
    (heard : d.last_heard = c.last_heard := by rfl)
    (intvl : d.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms := by rfl) :
    keepAliveDeadline d = keepAliveDeadline c := by
  rcases hd with hd | hd <;>
    simp only [keepAliveDeadline, hc, hd, owed, ms, send, since, probes, rtt, lka, heard, intvl,
      TcpEffect.probing_frame send held]

/-- Whether a segment waits for delivery reads the same likewise. -/
theorem undelivered_open {c d : conn.Conn B E} (send : d.send = c.send) (retrans : d.retrans = c.retrans) :
    TcpEffect.undelivered d = TcpEffect.undelivered c := by
  simp only [TcpEffect.undelivered, send, retrans]

/-- The user-timeout deadline reads the same likewise (`alive.rs`: neither
state is inactive). -/
theorem userTimeoutDeadline_open {c d : conn.Conn B E}
    (hc : c.state = .Established) (hd : d.state = .Established ∨ d.state = .CloseWait)
    (utms : d.user_timeout_ms = c.user_timeout_ms) (send : d.send = c.send)
    (answered : d.probe_answered = c.probe_answered)
    (retrans : d.retrans = c.retrans)
    (ms : d.keep_alive_ms = c.keep_alive_ms)
    (probes : d.probes_unanswered = c.probes_unanswered)
    (clock : d.incarnation.idle_timeout_from = c.incarnation.idle_timeout_from)
    (since : d.keep_alive_from = c.keep_alive_from) (rtt : d.rtt = c.rtt)
    (held : d.send_buffer.len = c.send_buffer.len) :
    userTimeoutDeadline d = userTimeoutDeadline c := by
  have hho_c : TcpEffect.halfOpenPassive c = false := by
    simp [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived, show c.incarnation.state = .Established from hc]
  rcases hd with hd | hd <;> (
    have hho_d : TcpEffect.halfOpenPassive d = false := by
      simp [TcpEffect.halfOpenPassive, TcpEffect.inSynReceived, show d.incarnation.state = _ from hd]
    simp only [userTimeoutDeadline, hc, hd, hho_c, hho_d, Bool.false_eq_true, ↓reduceIte,
      undelivered_open send retrans, TcpEffect.undeliveredSince_congr send retrans, utms, send,
      TcpEffect.resendAnswered_frame answered send, retrans, ms, probes, clock, since, rtt,
      TcpEffect.probing_frame send held])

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
    (retrans : c2.retrans = c.retrans)
    (heard : c2.last_heard = c.last_heard)
    (clock : c2.incarnation.idle_timeout_from = c.incarnation.idle_timeout_from)
    (lka : c2.last_keep_alive = c.last_keep_alive)
    (held : c2.send_buffer.len = c.send_buffer.len)
    (hiss : c.send.iss.val ≤ c.send.una.val)
    (idleMin : c.timers.idle.val = min c.keep_alive_at.val c.user_timeout_at.val)
    (idleOn : c.idle = .On → c.keep_alive_at.val = keepAliveDeadline c ∧
      c.user_timeout_at.val = userTimeoutDeadline c)
    (hon : c.idle = .On)
    (intvl : c2.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms := by rfl) :
    keepAliveVal c2 = c.keep_alive_at ∧ userTimeoutVal c2 = c.user_timeout_at ∧
      idl = c.timers.idle := by
  have hka : keepAliveDeadline c2 = keepAliveDeadline c :=
    keepAliveDeadline_open hc (Or.inr h2) owed ms send since probes rtt lka held heard intvl
  have hut : userTimeoutDeadline c2 = userTimeoutDeadline c :=
    userTimeoutDeadline_open hc (Or.inr h2) utms send answered retrans ms probes clock since rtt held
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
      f_idle, f_lka, f_clock⟩ := TextShape.idle_fields shape
    have hon : c.idle = .On := f_idle.symm.trans idle
    obtain ⟨eka, eut, eidl⟩ := arm_values hidl (c := c) hc rfl f_owed f_ms f_send f_since f_probes
      f_rtt f_utms f_ans f_os f_heard f_clock f_lka
      (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := shape; rfl) hiss idleMin idleOn hon
      (by change b.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms
          exact TextShape.keep_alive_intvl_ms shape)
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
  cases (TcpEffect.arrive_text_effect iR iM eR eM c seg bytes final).mp run with
  | @run position textPos syn whole input body next _ liftRun _ posRun urgent textStep finStep limitRun =>
    have htakes : TcpEffect.takesText c.incarnation.state = true := by
      simp [TcpEffect.takesText, state]
    have textAfter : c.recv.next.val - textPos.val < 2 ^ UScalarTy.Usize.numBits := by
      have offset := TcpLayerArrive.add_ok position (core.convert.num.FromU64Bool.from syn) textPos posRun
      have := skip position liftRun
      have hbool : (core.convert.num.FromU64Bool.from syn).val ≤ 1 := by cases syn <;> decide
      omega
    -- The urgent pointer.
    have inputFrame : TextShape c input ∧ TextKeep lwB c input ∧
        input.incarnation.state = .Established ∧
        ColdMaskSound input ∧ input.recv.next = c.recv.next ∧ input.recv.edge = c.recv.edge ∧
        input.recv_buffer = c.recv_buffer ∧ input.early = c.early ∧
        input.incarnation.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin input := by
      cases urgent with
      | noted _ _ _ urgentRun =>
        obtain ⟨_, _, _, _, actual, _, sound, close, _⟩ :=
          TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec iR iM eR eM c seg c.recv.next
            bounded bufferBound mask
        have marker := note_urgent_early_fin iR iM eR eM _ _ _ _ urgentRun
        rw [urgentRun] at actual
        obtain rfl := TcpLayerArrive.ok_inj actual
        refine ⟨TextShape.of_eq rfl, ⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, close,
          Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, state, sound, rfl, rfl, rfl, rfl, fresh, ?_⟩
        intro kept
        exact hnk ⟨by rw [← marker]; exact kept.1, by rw [← marker]; exact kept.2⟩
      | kept _ _ =>
        exact ⟨TextShape.refl c, TextKeep.refl lwB c, state, mask, rfl, rfl, rfl, rfl, fresh, hnk⟩
    obtain ⟨inputShape, inputKeep, inputState, inputMask, inputNext, inputEdge, inputRing,
      inputEarly, inputFin, inputKept⟩ := inputFrame
    -- The text.
    have bodyFrame : TextShape input body ∧ TextKeep lwB input body ∧
        body.incarnation.state = .Established ∧
        body.incarnation.recv.fin = false ∧ body.recv.next.val ≤ c.recv.edge.val ∧
        body.recv.edge = c.recv.edge := by
      cases textStep with
      | taken _ _ _ _ takeRun =>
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
      | shut _ _ _ _ =>
        exact ⟨TextShape.refl _, TextKeep.refl lwB _, inputState, inputFin,
          by rw [inputNext]; exact window, inputEdge⟩
      | atNext _ _ _ =>
        exact ⟨TextShape.refl _, TextKeep.refl lwB _, inputState, inputFin,
          by rw [inputNext]; exact window, inputEdge⟩
      | away _ _ _ _ =>
        exact ⟨TextShape.of_eq rfl, ⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl,
          Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩, inputState, inputFin,
          by show input.recv.next.val ≤ _; rw [inputNext]; exact window, inputEdge⟩
      | ignored notTakes => rw [htakes] at notTakes; cases notTakes
    obtain ⟨bodyShape, bodyKeep, bodyState, bodyFin, bodyUpper, bodyEdge⟩ := bodyFrame
    have bodyBound : body.recv.next.val < seq.LIMIT.val := Nat.lt_of_le_of_lt bodyUpper edge
    -- The FIN.
    have nextFrame : TextKeep lwB body next ∧ next.recv.next.val < seq.LIMIT.val := by
      cases finStep with
      | arrived _ _ pending finRun =>
        have below : body.recv.next.val < body.recv.edge.val := by
          rcases pending with hfin | hlt
          · rw [bodyFin] at hfin; cases hfin
          · exact hlt
        exact arrive_fin_keep lwB state bodyState bodyFin below (by rw [bodyEdge]; exact edge)
          (inputShape.trans bodyShape) (inputKeep.trans bodyKeep) hiss idleMin idleOn finRun
      | acked _ _ _ _ =>
        exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _, rfl,
          rfl⟩, bodyBound⟩
      | held _ _ _ _ finRun =>
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM body next _ finRun with
          same | ⟨_, _, held, _, _⟩ | ⟨_, _, -, held, _⟩
        · rw [same]; exact ⟨TextKeep.refl lwB _, bodyBound⟩
        · rw [held]
          exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
            rfl, rfl⟩, bodyBound⟩
        · rw [held]
          exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _,
            rfl, rfl⟩, bodyBound⟩
      | kept _ _ => exact ⟨TextKeep.refl lwB _, bodyBound⟩
    obtain ⟨nextKeep, nextBound⟩ := nextFrame
    -- No LIMIT reset.
    cases limitRun with
    | reset past _ =>
      have : seq.LIMIT.val ≤ next.recv.next.val := past
      omega
    | below _ => exact inputKeep.trans (bodyKeep.trans nextKeep)

#print axioms synAck_text_keep

end Walk

section Idle
variable {B E : Type}

/-! ## Idle facts across the text stage -/

/-- `IdleEligibleOrUserTimeoutActive` carries from an ESTABLISHED row to an
ESTABLISHED or CLOSE-WAIT row with the same idle fields. -/
theorem idleEligible_open {c d : conn.Conn B E}
    (hd : d.state = .Established ∨ d.state = .CloseWait)
    (idle : d.idle = c.idle) (ka : d.keep_alive_at = c.keep_alive_at)
    (ms : d.keep_alive_ms = c.keep_alive_ms) (owed : d.keep_alive_owed = c.keep_alive_owed)
    (send : d.send = c.send) (retrans : d.retrans = c.retrans) (ut : d.user_timeout_at = c.user_timeout_at)
    (utms : d.user_timeout_ms = c.user_timeout_ms) (answered : d.probe_answered = c.probe_answered)
    (probes : d.probes_unanswered = c.probes_unanswered)
    (h : IdleEligibleOrUserTimeoutActive c) : IdleEligibleOrUserTimeoutActive d := by
  unfold IdleEligibleOrUserTimeoutActive at h ⊢
  rw [undelivered_open send retrans, idle, ka, ms, owed, send, ut, utms,
    TcpEffect.resendAnswered_frame answered send, probes]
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
end TcpLayerTopHandshakeSynSentEstTextProcRow
