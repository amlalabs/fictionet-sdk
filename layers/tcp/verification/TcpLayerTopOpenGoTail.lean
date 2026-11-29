import TcpLayerTopHandshakeSynRecvGoTail
import TcpLayerTopCloseArriveClosingGoStep

/-! # The receive tail of a processed open row (`TcpLayerTopOpenGoTail`)

An open row `c` (ESTABLISHED, FIN-WAIT-1/2, CLOSE-WAIT, CLOSING, LAST-ACK) whose
ACK stage (`arrive_ack_with`) answered `Go` with `c2`; the rest of
`arrive_open_general_with` (RFC 9293 section 3.10.7.4, sixth to eighth checks)
leaves `c'`. What the row records of `c'` read from that tail:

* `goVerdict_of`: a segment past the ACK check is acceptable or let through by
  the zero-window allowance (first check), from the classifier's verdict and
  `ActionOk` (`zeroWindow_of_actionOk`).
* `ack_go_facts`: `c2` has a sound cold mask and the old row's receive side; it
  keeps the state, or leaves FIN-WAIT-1 for FIN-WAIT-2 or CLOSING for TIME-WAIT
  (fifth check).
* `close_tail_facts`: on CLOSE-WAIT, CLOSING and LAST-ACK rows (the peer's FIN
  taken) the tail keeps the state and what the recovery record reads
  (`close_tail_any`).
* `OpenTailOut`, `openTailOut_of_noKept`, `open_tail_facts`: on ESTABLISHED and
  FIN-WAIT-1/2 rows, the pre-text steps, the text stage as `TailFrame` with the
  states `OpenTailState` allows and the retransmission timer kept or off in
  TIME-WAIT, and the final ACK owed / `owes`; from it, the recovery record
  across the tail (`rowRecovery_of_open_tail`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGo (tailOwes)
open TcpLayerTopRowRecovery (RowRecovery TailKeep)
open TcpLayerTopCloseArriveFinTake (TailFrame OpenTailState)
open TcpLayerTopHandshakeSynRecvGoTail (GoVerdict)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopOpenGoTail

/-- **The receive tail of an ESTABLISHED / FIN-WAIT-1 / FIN-WAIT-2 row past the
ACK check**: the pre-text steps (`heard`, the Timestamps step, the ECN echo)
from `c2` to `c5`, the text stage `c5` to `c6` changing only `TailFrame`'s
fields into one of `OpenTailState`'s states with the retransmission timer kept
or off in TIME-WAIT, keeping the state and `recv.fin` or taking the peer's FIN
(`recv.fin`, the ACK owed, the state left: `arrive_fin`), an ACK owed before
the text stage still owed after it, and the final row `c'`
(`owes`, and for a segment the zero-window allowance let through, the ACK
owed). -/
def OpenTailOut {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c2 c' : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (ce : Bool) (s : Segment) :
    Prop :=
  ∃ (c3 c4 c5 c6 : conn.Conn B E),
    alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
    (rxInWin c s = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
    ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
    (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn :=
          { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
    ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
    arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
    TailFrame c5 c6 ∧ OpenTailState c5 c6 ∧
    (c6.timers.retransmit = c5.timers.retransmit ∨
      (c6.state = .TimeWait ∧ c6.timers.retransmit = seq.FAR)) ∧
    ((c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∨
      (c6.recv.fin = true ∧ c6.ack_owed = true ∧ c6.state ≠ c5.state)) ∧
    (c5.ack_owed = true → c6.ack_owed = true) ∧
    ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
     (rxInWin c s = false ∧ c' = { c6 with incarnation.ack_owed := true, owes := true }))

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **A segment past the ACK check passes the first check** (RFC 9293 section
3.10.7.4, first check): the classifier's verdict is neither a PAWS rejection nor
a missing TSopt, so the receive test accepted it, or it is outside the window
and its processing (`ActionOk` for `.process`) is the zero-window allowance for
"valid ACKs, URGs, and RSTs" (`zeroWindow_of_actionOk`). -/
theorem goVerdict_of (rb : Usize) (key : Std.Array U8 32#usize)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) {bts : Bytes} {arv : Arrival}
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf rb key) a p (openRx c c.now.val bts arv .process ceHon q samp)) :
    GoVerdict c arv.segment := by
  cases hv : rxVerd c arv.segment with
  | accept => exact Or.inl hv
  | outsideWindow =>
    exact Or.inr ⟨hv, TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk rb key
      (Or.inl env.phase) env.time_wait c.now.val bts arv false [] none (hact false [] none)
      hv hrst hsyn hack⟩
  | rejectSendAck => exact absurd hv hverd.1
  | dropMissingTs => exact absurd hv hverd.2

#print axioms goVerdict_of

/-- **The row the ACK check leaves** (RFC 9293 section 3.10.7.4, fifth check):
when `arrive_ack_with` answers `Go` on an open row, the ACK was in range
(an out-of-range ACK answers `Drop`), so `arrive_ack_with_sync_total_spec`
gives a sound cold mask, the old receive side, the agreement, `last_send`,
the path MSS, ISS and SND.MAX, and the state kept, or
FIN-WAIT-1 left for FIN-WAIT-2 / CLOSING for TIME-WAIT on the ACK of our FIN
(LAST-ACK on that ACK answers `Drop`). -/
theorem ack_go_facts (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ColdMaskSound c2 ∧ c2.recv = c.recv ∧ c2.recv_cold = c.recv_cold ∧
      c2.agreed = c.agreed ∧ c2.last_send = c.last_send ∧
      c2.send_cold.path_mss = c.send_cold.path_mss ∧ c2.send.iss = c.send.iss ∧
      c2.send.max = c.send.max ∧
      (c2.state = c.state ∨ (c.state = .FinWait1 ∧ c2.state = .FinWait2) ∨
        (c.state = .Closing ∧ c2.state = .TimeWait)) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout hoor).1 (by intro h; cases h)
  obtain ⟨hcms, -, -, -, -, -, -, -, -, hiss, -, hmax, -, -, hrecv, -, -, hagreed, -, -, -, -, -,
    -, hlast, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrcold, -, -, -, -, -, -, -, -, hpath, -,
    -, -, -, -, -, -, transition⟩ := hin hrange
  refine ⟨hcms, hrecv, hrcold, hagreed, hlast, hpath, hiss, hmax, ?_⟩
  try dsimp only at transition
  cases fin : (match c.send.fin with
    | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
    | _ => false)
  · exact Or.inl (transition.1 fin).2.1
  · obtain ⟨wait, closing, last, other⟩ := transition.2 fin
    by_cases s1 : c.state = .FinWait1
    · exact Or.inr (Or.inl ⟨s1, (wait s1).2.1⟩)
    by_cases s2 : c.state = .Closing
    · exact Or.inr (Or.inr ⟨s2, (closing s2).2.1⟩)
    by_cases s3 : c.state = .LastAck
    · exact absurd (last s3).1 (by intro h; cases h)
    · exact Or.inl (other s1 s2 s3).2.1

#print axioms ack_go_facts

/-- **The receive tail of a row that took the peer's FIN** (CLOSE-WAIT, CLOSING,
LAST-ACK; RFC 9293 section 3.10.7.4, seventh check: "Ignore the segment text"):
`close_tail_any` gives the final row as the ACK stage's but for the timers,
keep-alive, Timestamps, ECN-echo and ACK-owed fields, in the ACK stage's state;
so the tail keeps what the recovery record reads, the SACK scoreboard and the
state, and the retransmission timer is kept or off in TIME-WAIT. -/
theorem close_tail_facts (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c')) :
    TailKeep c2 c' ∧ c'.sacked = c2.sacked ∧ HasFourTuple c2.state ∧
      (∀ inc : TcpProtoSpec.HostForm.Inc Msg, RowRecovery c2 inc → RowRecovery c' inc) ∧
      HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait) := by
  obtain ⟨-, h2st, hst', -, -, -, -, -, -, -, -, -, -, -, -, htm, -, hshape, -, hecn, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have keep : TailKeep c2 c' :=
    ⟨by rw [hshape], by rw [hshape], by rw [hshape], by rw [hshape], by rw [hshape],
      by rw [hshape], by rw [hshape], by rw [hshape], by rw [hecn]⟩
  have timer : c'.timers.retransmit = c2.timers.retransmit ∨
      (c'.state = .TimeWait ∧ c'.timers.retransmit = seq.FAR) := by
    rcases htm with ⟨e, -⟩ | ⟨tw, far, -⟩
    · exact Or.inl e
    · exact Or.inr ⟨hst'.trans tw, far⟩
  have four2 : HasFourTuple c2.state := by
    rcases h2st with e | e | e | e <;> rw [e] <;> trivial
  have st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived := by
    rw [hst']
    rcases h2st with e | e | e | e <;> rw [e] <;> exact And.intro (by trivial) (And.intro (fun h => by cases h) (fun h => by cases h))
  refine ⟨keep, by rw [hshape], four2, fun inc h => h.of_tail_state four2 hst' keep timer, st'.1,
    st'.2.1, st'.2.2, fun ntw => ⟨?_, fun h2 => ntw (hst'.trans h2)⟩⟩
  rcases timer with e | ⟨tw, -⟩
  · exact e
  · exact absurd tw ntw

#print axioms close_tail_facts

/-- **`arrive_fin` on a row that has not taken the peer's FIN** (ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2; RFC 9293 section 3.10.7.4, eighth check): it takes the
FIN (`recv.fin`), owes its ACK, and leaves the state for CLOSE-WAIT, CLOSING or
TIME-WAIT (`arrive_fin_spec`). -/
theorem arrive_fin_fresh {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.recv.fin = true ∧ c6.ack_owed = true ∧ c6.state ≠ x.state := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  have hc : c6 = c' := TcpLayerArrive.ok_inj run'
  rw [hc]
  obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hfresh
  rcases hst with hE | hW | h2
  · rw [hE]
    cases idle : x.idle
    · rw [(est hE).1 idle]
      exact ⟨rfl, rfl, by show conn.State.CloseWait ≠ conn.State.Established; intro h; cases h⟩
    · obtain ⟨_, _, e, -⟩ := (est hE).2 idle
      rw [e]
      exact ⟨rfl, rfl, by show conn.State.CloseWait ≠ conn.State.Established; intro h; cases h⟩
  · rw [hW]
    have closing : ∀ (h : x.send.fin = .None ∨ x.send.fin = .Queued),
        c'.recv.fin = true ∧ c'.ack_owed = true ∧ c'.state ≠ .FinWait1 := by
      intro h
      cases idle : x.idle
      · rw [((wait1 hW).1 h).1 idle]
        exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
      · obtain ⟨_, _, e, -⟩ := ((wait1 hW).1 h).2 idle
        rw [e]
        exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
    cases hf : x.send.fin with
    | None => exact closing (Or.inl hf)
    | Queued => exact closing (Or.inr hf)
    | Sent at' =>
      by_cases hu : x.send.una.val > at'.val
      · obtain ⟨tm, e, -⟩ := ((wait1 hW).2 at' hf).1 hu
        rw [e]
        exact ⟨rfl, rfl, by show conn.State.TimeWait ≠ conn.State.FinWait1; intro h; cases h⟩
      · cases idle : x.idle
        · rw [(((wait1 hW).2 at' hf).2 hu).1 idle]
          exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
        · obtain ⟨_, _, e, -⟩ := (((wait1 hW).2 at' hf).2 hu).2 idle
          rw [e]
          exact ⟨rfl, rfl, by show conn.State.Closing ≠ conn.State.FinWait1; intro h; cases h⟩
  · obtain ⟨tm, e, -⟩ := wait2 h2
    rw [h2, e]
    exact ⟨rfl, rfl, by show conn.State.TimeWait ≠ conn.State.FinWait2; intro h; cases h⟩

#print axioms arrive_fin_fresh

/-- **`OpenTailOut` for a row without a held FIN** (`open_tail_frame`): the text
stage's retransmission timer from `arrive_text_open_total_timer_spec` (kept, or
off in TIME-WAIT; the text stage does not close the row, `OpenTailState`). -/
theorem openTailOut_of_noKept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) :
    OpenTailOut iR iM eR eM c c2 c' sg bytes ce s := by
  obtain ⟨hcms2, h2recv, -⟩ := ack_go_facts lwB lwE env hgo
  obtain ⟨-, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -, afin, -,
    aown, a15⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame lwB lwE env.next_lo env.next_lim env.wnd_le
      hwf hruns hroom hle hedge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun h2st
      h2recv (fun _ => hcms2)
  have hst5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [a6]; exact h2st
  obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM) (eR := eR)
      (eM := eM) (c2 := c2) (isAcc := rxInWin c s) (by rw [h2recv]; exact env.next_lim)
      a1 a2 a3 a4 a5
  have hcms5 : ColdMaskSound c5 := h5sound hcms2
  have keptIff : TcpLayerArrive.KeptFin c5 ↔ TcpLayerArrive.KeptFin c := by
    change (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val) ↔
      (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    rw [a7, a10]
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hskip : ∀ pos : U64, seq.lift_seq c5.recv.next sg.seq = ok pos →
      c5.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by
    intro pos liftRun
    have hb : c5.recv.next.val < 2 ^ 62 := by rw [a7]; exact hB2
    obtain ⟨actual, liftedRun, value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c5.recv.next sg.seq hb)
    rw [liftRun] at liftedRun
    obtain rfl := TcpLayerArrive.ok_inj liftedRun
    have size : 2147483648 < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> decide
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at value
    split at value <;> omega
  obtain ⟨c6x, textRun, -, -, -, -, -, -, -, -, -, -, -, -, timer⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_open_total_timer_spec iR iM eR eM lwB lwE
      c5 sg bytes hst5 (by rw [a7]; exact hrfin) hcms5 (by rw [a8]; exact hwf)
      (by rw [a9, a7, a8]; exact hruns) (by rw [a7]; exact hle)
      (by rw [a7]; exact env.next_lim) (by rw [a7]; exact hedge) hbytes hskip
      (fun h => hnoKept (keptIff.mp h)) (by have := hseg.text_le; omega)
  rw [TcpLayerArrive.ok_inj (textRun.symm.trans a11)] at timer
  have timer6 : c6.timers.retransmit = c5.timers.retransmit ∨
      (c6.state = .TimeWait ∧ c6.timers.retransmit = seq.FAR) := by
    rcases timer with e | e | ⟨cl, -⟩
    · exact Or.inl e
    · exact Or.inr e
    · exfalso
      rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state a13 with e | e | e | e
      · rw [cl] at e
        rcases hst5 with h | h | h <;> rw [h] at e <;> cases e
      all_goals (rw [cl] at e; cases e)
  -- The peer's FIN: kept out (no FIN, or the FIN held or at the edge) or taken by `arrive_fin`
  -- (`arrive_text_fin_board`).
  have textFin : (c6.state = c5.state ∧ c6.recv.fin = c5.recv.fin) ∨
      (c6.recv.fin = true ∧ c6.ack_owed = true ∧ c6.state ≠ c5.state) := by
    cases hf : s.header.flags.fin
    · exact Or.inl (afin hf)
    · have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
      have hmin : min c.recv.edge.val
          (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
          c.recv.edge.val := by omega
      have hruns' := hruns
      rw [hmin] at hruns'
      obtain ⟨c0, c6', -, hpost0, -, h6run, hcase⟩ :=
        TcpLayerTopCloseArriveFinTake.arrive_text_fin_board iR iM eR eM lwB lwE c5 sg bytes
          hst5 (by rw [a7]; exact hrfin) (by rw [← hfl]; exact hf)
          (by rw [← hfl]; exact hsyn) hcms5 (by rw [a8]; exact hwf) (by rw [a9, a7]; exact hruns')
          (by rw [a7, a8]; exact hroom) (by rw [a7]; exact hle) (by rw [a7]; exact hedge)
          (by rw [a9, a7]; exact hnot) hbytes (by have := hseg.text_le; omega)
          (fun h => hnoKept (keptIff.mp h))
      obtain rfl := TcpLayerArrive.ok_inj (h6run.symm.trans a11)
      dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hpost0
      have s0 : c0.state = c5.state := by rw [hpost0.1]
      have f0 : c0.recv.fin = c5.recv.fin := by rw [hpost0.1]
      rcases hcase with ⟨x, runx, -, xlt, -, xfin, xst, -⟩ | ⟨-, -, e⟩ | ⟨-, -, held⟩
      · obtain ⟨r6, o6, s6⟩ := arrive_fin_fresh (by rw [xst]; exact hst5) xfin
          (Nat.lt_trans xlt (by rw [a7]; exact hedge)) runx
        exact Or.inr ⟨r6, o6, by rw [← xst]; exact s6⟩
      · rw [e]; exact Or.inl ⟨s0, f0⟩
      · obtain ⟨ao, -, hh⟩ := held
        rcases hh with ⟨e, -⟩ | ⟨-, -, idx, run, -, -, -, -, ⟨-, fin, tbl, n, -, -, -, e⟩ | ⟨-, mask, -, e⟩⟩ <;>
          rw [e] <;> exact Or.inl ⟨s0, f0⟩
  exact ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, a11, a12, a13, timer6, textFin, aown, a15⟩

#print axioms openTailOut_of_noKept

/-- **The recovery record across the receive tail of an ESTABLISHED /
FIN-WAIT-1 / FIN-WAIT-2 row** (`OpenTailOut`): the pre-text steps keep what
the record reads and the state (`pre_text_keep`) and the SACK scoreboard
(`pre_text_shape_any`); the text stage keeps them (`tailKeep_of_tailFrame`,
`TailFrame`) and moves the state only as `OpenTailState` allows
(`rowRecovery_of_open_tail`); the final row differs only in the ACK owed and
`owes`. -/
theorem open_tail_facts (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (out : OpenTailOut iR iM eR eM c c2 c' sg bytes ce s) :
    TailKeep c2 c' ∧ c'.sacked = c2.sacked ∧ HasFourTuple c2.state ∧
      (∀ inc : TcpProtoSpec.HostForm.Inc Msg, RowRecovery c2 inc → RowRecovery c' inc) ∧
      HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait) := by
  obtain ⟨-, h2recv, -⟩ := ack_go_facts lwB lwE env hgo
  obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, a12, a13, timer6, -, -, a15⟩ := out
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
  have g : TcpLayerTopCloseArriveClosingGoStep.GoKeep c2 c5 :=
    TcpLayerTopCloseArriveClosingGoStep.pre_text_keep iR iM eR eM hlim2 a1 a2 a3 a4 a5
  have shape := (TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
    (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5).1
  have k6 : TailKeep c5 c6 := TcpLayerTopHandshakeSynRecvGoTail.tailKeep_of_tailFrame a12
  have last : TailKeep c6 c' ∧ c'.sacked = c6.sacked ∧ c'.state = c6.state ∧
      c'.timers.retransmit = c6.timers.retransmit := by
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have sack6 : c6.sacked = c5.sacked := by
    have f := a12
    unfold TailFrame at f
    rw [f]
  have sack5 : c5.sacked = c2.sacked := by rw [shape]
  have four2 : HasFourTuple c2.state := by
    rcases h2st with e | e | e <;> rw [e] <;> trivial
  have st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived := by
    rw [last.2.2.1]
    rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state a13 with e | e | e | e <;> rw [e]
    · rw [g.state]
      rcases h2st with e2 | e2 | e2 <;> rw [e2] <;> exact And.intro (by trivial) (And.intro (fun h => by cases h) (fun h => by cases h))
    all_goals exact And.intro (by trivial) (And.intro (fun h => by cases h) (fun h => by cases h))
  refine ⟨g.keep.trans (k6.trans last.1), last.2.1.trans (sack6.trans sack5), four2, ?_, st'.1,
    st'.2.1, st'.2.2, fun ntw => ⟨?_, fun h2 => by rcases h2st with e | e | e <;> rw [e] at h2 <;> cases h2⟩⟩
  rotate_left
  · have t5 : c5.timers.retransmit = c2.timers.retransmit := by
      rcases g.timer with e | ⟨tw, -⟩
      · exact e
      · rw [g.state] at tw
        rcases h2st with e | e | e <;> rw [e] at tw <;> cases tw
    rw [last.2.2.2, ← t5]
    rcases timer6 with e | ⟨tw, -⟩
    · exact e
    · exact absurd (last.2.2.1.trans tw) ntw
  intro inc h2
  have four5 : HasFourTuple c5.state := by rw [g.state]; exact four2
  have r5 : RowRecovery c5 inc := h2.of_tail_state four2 g.state g.keep g.timer
  have r6 : RowRecovery c6 inc :=
    TcpLayerTopHandshakeSynRecvGoTail.rowRecovery_of_open_tail lwB lwE env hgo g.state
      g.keep.send r5 four5 a13 k6 timer6
  have four6 : HasFourTuple c6.state := by
    rcases TcpLayerTopHandshakeSynRecvGoTail.openTail_new_state a13 with e | e | e | e <;> rw [e]
    · exact four5
    all_goals trivial
  exact r6.of_tail_state four6 last.2.2.1 last.1 (Or.inl last.2.2.2)

#print axioms open_tail_facts

end Tail

end TcpLayerTopOpenGoTail
