import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply

/-! # The reply of an open row to a processed arrival

`go_reply` on an open row (`OpenEnv`), with what the ACK check keeps: the time
of the last paced reply afterwards (`go_reply_stamp`), and, for a segment
outside the window, the row left (`go_answered_outside`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerGoReply

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

namespace TcpLayerGoReplyOpen

/-- What the ACK check answering `Go` keeps for the reply. -/
structure AckKept (c c2 : conn.Conn B E) : Prop where
  recv : c2.recv = c.recv
  recv_cold : c2.incarnation.recv_cold = c.incarnation.recv_cold
  clock : c2.now = c.now
  bare : BareKept c c2
  synced : TcpLayerTopCloseArrivePeerFinGoRow.Synced c2.state = true

theorem go_ack_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    AckKept c c2 := by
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
  have facts := hin (TcpEffect.AckInside.of_out hout (by intro h; cases h))
  obtain ⟨keptCase, ackedCase⟩ := facts.fin_transition
  have both : c2.ack_owed = c.ack_owed ∧ TcpLayerTopCloseArrivePeerFinGoRow.Synced c2.state = true := by
    have syncedOpen : TcpLayerTopCloseArrivePeerFinGoRow.Synced c.state = true := by
      rcases env.state with h | h | h | h | h | h <;> rw [h] <;> rfl
    rcases Bool.eq_false_or_eq_true (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) with acked | notAcked
    · obtain ⟨wait1, closing, lastAck, other⟩ := ackedCase acked
      by_cases h1 : c.state = .FinWait1
      · obtain ⟨-, state, -, owed, -⟩ := wait1 h1
        exact ⟨owed, by rw [state]; rfl⟩
      by_cases h2 : c.state = .Closing
      · obtain ⟨-, state, -, owed, -⟩ := closing h2
        exact ⟨owed, by rw [state]; rfl⟩
      by_cases h3 : c.state = .LastAck
      · obtain ⟨drop, -⟩ := lastAck h3
        cases drop
      · obtain ⟨-, state, owed, -⟩ := other h1 h2 h3
        exact ⟨owed, by rw [state]; exact syncedOpen⟩
    · obtain ⟨-, state, owed, -⟩ := keptCase notAcked
      exact ⟨owed, by rw [state]; exact syncedOpen⟩
  have recv : c2.incarnation.recv = c.incarnation.recv := facts.recv_kept
  exact ⟨facts.recv_kept, facts.recv_cold_kept, facts.clock_kept,
    ⟨both.1, by rw [recv], facts.receive_storage.1, facts.agreed_kept⟩, both.2⟩

/-- `go_reply` on an open row: the time of the last paced reply, the ACK owed
outside the window unless the reply is paced, and the ACK owed and the receive
side as before when it is. -/
theorem go_reply_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {s : Segment} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce ce' : Bool}
    {reply : arrive.Reply} (seg : SegRel sg s) (verdict : AcceptOrZeroWindow c s ce')
    (noRst : s.header.flags.rst = false) (noSyn : s.header.flags.syn = false)
    (ack : s.header.flags.ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (live : c'.state ≠ .Closed) (notListen : c'.state ≠ .Listen) :
    c'.incarnation.recv_cold.invalid_ack_at = goReplyStamp c s ∧
      (rxInWin c s = false → goReplyPaced c s = false →
        c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
      (goReplyPaced c s = true → BareKept c c') := by
  have kept := go_ack_kept lwB lwE env go
  obtain ⟨passed, accepts⟩ := TcpLayerTopDataGeneralGo.go_checks_any lwB lwE env seg noSyn verdict
  obtain ⟨stamp, raised, withheld⟩ := go_reply iR iM eR eM run (by rw [← seg.flags]; exact noRst)
    (TcpLayerTopDataGeneralOpenBranch.passed_of_no_syn passed (by rw [← seg.flags]; exact noSyn))
    (fun _ => by rw [← seg.flags]; exact noSyn) (by rw [← seg.flags]; exact ack) go seg accepts
    (by rw [kept.recv_cold]) kept.clock (by rw [kept.recv]; exact env.next_lim) kept.synced live
    notListen
  exact ⟨stamp, raised, fun paced => kept.bare.trans (withheld paced)⟩

/-- The row a processed arrival outside the window leaves, from the shape
`aogw_go_tail_shape` gives it. -/
theorem go_answered_outside (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c6 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    {sg : arrive.Seg} {s : Segment} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce ce' : Bool}
    {reply : arrive.Reply} {at_ : U64} (seg : SegRel sg s) (verdict : AcceptOrZeroWindow c s ce')
    (noRst : s.header.flags.rst = false) (noSyn : s.header.flags.syn = false)
    (ack : s.header.flags.ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (live : c6.state ≠ .Closed) (notListen : c6.state ≠ .Listen)
    (outside : rxInWin c s = false)
    (row : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := at_
      owes := c'.owes })
    (kept : c6.incarnation.ack_owed = true → c'.incarnation.ack_owed = true ∧ c'.owes = true)
    (finOwes : c6.send.fin ≠ .None → c'.owes = true)
    (unsentOwes : (c6.owes = true ∨
      c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true) :
    AnsweredOutside c s c6 c' := by
  have state : c'.state = c6.state := by rw [row]
  obtain ⟨stamp, raised, withheld⟩ := go_reply_open lwB lwE env seg verdict noRst noSyn ack go run
    (by rw [state]; exact live) (by rw [state]; exact notListen)
  have stampRead : c'.incarnation.recv_cold.invalid_ack_at = at_ := by rw [row]
  obtain rfl := stampRead.symm.trans stamp
  obtain ⟨passed, -⟩ := TcpLayerTopDataGeneralGo.go_checks_any lwB lwE env seg noSyn verdict
  obtain ⟨-, _, _, tail⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_go_run iR iM eR eM c sg bytes sack
    sack_len ce reply c' c2 run (by rw [← seg.flags]; exact noRst) passed
    (by rw [← seg.flags]; exact noSyn) (by rw [← seg.flags]; exact ack) go
  refine ⟨row, fun h => (kept h).1, fun h => (raised outside h).1, withheld, fun owed => ?_,
    fun h => unsentOwes (Or.inl h), finOwes,
    fun h => unsentOwes (Or.inr h)⟩
  match tail with
  | .run (owes := owes) .. =>
    exact TcpLayerTopDataGeneralGo.go_owes_owed owes
      (by rw [show c'.incarnation.state = c6.state from state]; exact live) owed

end TcpLayerGoReplyOpen
