import TcpLayer.Lemmas.Row.Edge.AckRow
import TcpLayer.Lemmas.Row.Edge.PeerWindow
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.Proc.Pos

/-! # `edge_sync` after an ACK that `arrive_ack_with` answered `Go`

For every state that has a connection and is not TIME-WAIT or SYN-RECEIVED (`OpenEnv`), and for
every such ACK: the one of our SYN, a newer segment, an older one, and one below SND.UNA. -/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralRxBridge
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerEdge

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `value` is `wire` lifted to a cycle at or past the first. -/
theorem ofNat_lifted {base wire : Nat} (cycle : 4294967296 ≤ base) (bound : wire < 4294967296) :
    UInt32.ofNat (lifted base wire) = UInt32.ofNat wire := by
  apply UInt32.toNat.inj
  have h : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', h, TcpLayerTopDataProcPos.lifted_mod_eq _ _ cycle bound,
    Nat.mod_eq_of_lt bound]

theorem offeredWindow_le {shift : U8} {sg : arrive.Seg} (scale : shift.val ≤ 14) :
    TcpEffect.offeredWindow shift sg ≤ 1073725440 := by
  have small : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have power : 2 ^ shift.val ≤ 16384 := Nat.pow_le_pow_right (by decide : 0 < 2) scale
  unfold TcpEffect.offeredWindow
  split
  · omega
  · exact (Nat.mul_le_mul (by omega : sg.window.val ≤ 65535) power).trans (by decide)

theorem go_edge_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {s : Segment} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc)
    (synSent : c.send.iss.val < c.send.max.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (segment : SegRel sg s) (ackFlag : s.header.flags.ack = true)
    (arrived : x.seg = s) (processed : x.d.action = .process)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (sent : c'.send = c2.send) (reaction : ∀ e ∈ es, ReactEntry e) :
    Fld.edge_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)) := by
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have first : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have cycle : 4294967296 ≤ c.send.una.val := by have := env.iss_lo; have := env.iss_le_una; omega
  have top := env.max_lim
  have ahead := env.una_le_max
  have under : c.send.una.val < 2 ^ 62 := by rw [limit] at top; omega
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have notWait : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro same <;> cases same
  obtain ⟨ack, step, after, stepRun, lift, out, inside, -, -, -, -, window, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; omega) env.iss_le_una ahead (le_of_lt top) (by omega) env.next_lim
      env.send_shift env.cong env.rtt_valid env.rtt_bounded
      (by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)
  rw [run] at stepRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj stepRun)
  have ackBound : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have value : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', lift', value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack under)
    rw [lift] at lift'
    obtain rfl := TcpLayerArrive.ok_inj lift'
    exact value
  have inRange : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out out (by intro h; cases h)
  have facts := inside inRange
  obtain ⟨above, below, -, -⟩ := window inRange
  obtain ⟨pos, place, posValue⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by have := env.next_lim; omega))
  have seqBound : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  refine edge_sync_ack hm four notWait reaction synSent env.peer_syn env.iss_le_una cycle ahead
    (by omega) env.flight_le env.max_window_le processed (by rw [arrived]; exact ackFlag)
    (by rw [arrived]; exact segment.ack) ackBound value inRange.window_range.1 inRange.window_range.2
    (by rw [arrived, shift]; exact TcpLayerTopCloseArriveClosingGoMatch.peerWindow_offered segment _)
    (offeredWindow_le env.send_shift)
    (by rw [arrived, segment.seq, posValue]; exact ofNat_lifted env.next_lo seqBound)
    (by rw [sent]; exact facts.iss_kept)
    (by rw [sent, facts.una_after]; split <;> rfl)
    (fun up => ?_) (fun down => by rw [sent]; exact below down)
  obtain ⟨pos', place', took, left⟩ := above up
  rw [place] at place'
  obtain rfl := TcpLayerArrive.ok_inj place'
  rw [sent]
  exact ⟨took, left⟩

end TcpLayerEdge
