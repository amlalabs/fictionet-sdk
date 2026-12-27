import TcpLayer.Lemmas.OpenGo.Tail

/-! # The flight table of a processed open row (`TcpLayerTopOpenGoRetryFlight`)

An open row `c` whose ACK stage (`arrive_ack_with`) answered `Go` with `c2`,
and the rest of `arrive_open_general_with` left `c'`:

* `ack_go_flight`: the ACK stage writes the table only through
  `Flight::acknowledge` on an ACK that advances SND.UNA (`AckStageFlightPost`;
  `after_ack` on a row it leaves open keeps the table, `AckInRange.flight_stage`).
* `go_tail_flight`: the receive tail (`heard`, the Timestamps and ECN steps,
  `arrive_text`, the owed ACK) keeps the table (`close_tail_any` on a row that
  took the peer's FIN; `pre_text_shape_any`, `TailFrame` and the final row on
  an open one). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopCloseArriveTextSpec (TailFrame)
open TcpLayerTopHandshakeSynRecvGoTail (GoVerdict)
open TcpLayerTopOpenGoTail (OpenTailOut ack_go_facts)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRetryFlight

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The table after the ACK stage** (RFC 9293 section 3.10.7.4, fifth check):
an ACK that advances SND.UNA to `ack` runs `Flight::acknowledge` on the old
table, any other keeps it; SND.UNA is `ack` or the old one. -/
theorem ack_go_flight (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ ack : U64, c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      (c.send.una.val < ack.val → ∃ pending : Bool,
        flight.Flight.acknowledge eR eM c.flight ack = ok (pending, c2.flight)) ∧
      (¬ c.send.una.val < ack.val → c2.flight = c.flight) := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have inside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have facts := hin inside
  have notClosed : c2.state ≠ .Closed := by
    obtain ⟨-, -, -, -, -, -, -, -, st⟩ := ack_go_facts lwB lwE env hgo
    rcases st with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]
      rcases env.state with s | s | s | s | s | s <;> rw [s] <;> intro h <;> cases h
    · rw [e]; intro h; cases h
    · rw [e]; intro h; cases h
  obtain ⟨beforeFin, post, same⟩ := facts.flight_stage
  obtain ⟨acknowledged, stage, tracked⟩ := post.acknowledgement
  have kept : c2.flight = acknowledged.flight := (same notClosed).2.trans tracked
  have changes := stage.changes
  refine ⟨ack, facts.una_after, fun adv => ?_, fun nadv => ?_⟩
  · simp only [adv, ↓reduceIte] at changes
    obtain ⟨pending, run, -⟩ := changes
    exact ⟨pending, by rw [kept]; exact run⟩
  · simp only [nadv, ↓reduceIte] at changes
    exact kept.trans changes.1

#print axioms ack_go_flight

/-- **The receive tail keeps the table** (RFC 9293 section 3.10.7.4, sixth to
eighth checks): on a row that took the peer's FIN the final row is the ACK
stage's but for the timers, keep-alive, Timestamps, ECN-echo and ACK-owed
fields (`close_tail_any`); on an open row the pre-text steps
(`pre_text_shape_any`), the text stage (`TailFrame`) and the owed ACK do not
write it. -/
theorem go_tail_flight (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hverd : GoVerdict c s)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
    (tail : ((c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) ∧ c.recv.fin = true) ∨
      ((c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧
        c.recv.fin = false ∧ OpenTailOut iR iM eR eM c c2 c' sg bytes ce s)) :
    c'.flight = c2.flight := by
  rcases tail with ⟨hst, hrfin⟩ | ⟨-, -, out⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
        hack hverd hgo hrun
    rw [hshape]
  · obtain ⟨-, h2recv, -⟩ := ack_go_facts lwB lwE env hgo
    obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact env.next_lim
    have shape := (TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (iR := iR) (iM := iM)
      (eR := eR) (eM := eM) (c2 := c2) (isAcc := rxInWin c s) hlim2 a1 a2 a3 a4 a5).1
    have frame := step.frame
    unfold TailFrame at frame
    have flight6 : c6.flight = c2.flight := by rw [frame, shape]
    rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> exact flight6

#print axioms go_tail_flight

end TcpLayerTopOpenGoRetryFlight
