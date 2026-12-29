import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.PureAck.Statement
import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Lemmas.Handshake.Specs.AsksToOpen
import CoreProofs.Lemmas.RowsAgree

/-! # Parts of the pure-ACK arrival theorem

The arrival is `take_with_mtu`; the table after reads the new row at its place and the
others as before; one connection per segment is kept; the octets to send lose those
acknowledged; and the row after keeps the quiet clauses. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_datagrams
open TcpLayerTopInv TcpLayerPureAck TcpLayerTopDataRing
open TcpLayerFindFor (Answers)
open TcpLayerTopHandshakeSpecs (MatchesPeerConn matches_peer_spec)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-! ## The arrival is `take_with_mtu` -/

theorem traffic_not_ce {t : U8} (noCe : t.val % 4 ≠ 3) : ¬ (t &&& 3#u8 = 3#u8) := by
  intro e
  apply noCe
  have v := congrArg UScalar.val e
  simp only [UScalar.val_and] at v
  have : t.val &&& 3 = t.val % 4 := Nat.and_two_pow_sub_one_eq_mod t.val 2
  simp_all

/-- An acknowledgment in a unicast datagram to one address, not marked CE, reaches `take_with_mtu`. -/
theorem arrive_of_take {h : Tcp M Bf Rn Rw Ow} {now : U64} {protocol : U8}
    {d : Datagram (Slice U8)} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    (ends : d.endpoints = match net with
      | .V4 source destination => .V4 source destination
      | .V6 source destination => .V6 source destination)
    (delivery : d.delivery = .Unicast) (single : destination_group d.endpoints = ok false)
    (noCe : d.traffic_class.val % 4 ≠ 3) (octets : DatagramSharedASliceU8.datagram d = ok bytes)
    {segment : TcpProtoSpec.Segment}
    (decoded : TcpProtoSpec.decode (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = .ok segment)
    (ack : segment.header.flags.ack = true) :
    ∃ syns, ∀ r h', (Tcp.take_with_mtu mem h net bytes syns false now h.device_mtu = ok (r, h') →
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
        h now (.Upward (.Transport protocol d)) = ok (.Done, h')) := by
  obtain ⟨syns, sourced⟩ : ∃ syns, source_syns d.source_class = ok syns := by
    cases d.source_class <;> simp [source_syns]
  refine ⟨syns, fun r h' take => ?_⟩
  have network : transport_network d.endpoints = ok net := by
    rw [ends]; cases net <;> rfl
  have ce : decide (d.traffic_class &&& 3#u8 = 3#u8) = false := by
    simp only [decide_eq_false_iff_not]; exact traffic_not_ce noCe
  obtain ⟨-, -, -, -, -, _, -, rfl⟩ := (TcpProtoSpec.Wire.decode_ok_iff ..).mp decoded
  refine (TcpLayerTopHandshakeSpecs.arrive_of_ack octets ack).trans ?_
  rw [TcpEffect.Tcp.arrive_ready_transport_eq, delivery]
  simp only [single, network, sourced, octets, lift, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [ce, take]
  simp only [bind_ok]
  rfl

/-! ## The table after -/

/-- A row written back through `row_mut` reads back at its place; the count and the other
rows read as before. -/
theorem rows_after (laws : TcpStorageLaws mem) {t rows : Rw} {i : Usize} {b a : conn.Conn Bf Rn}
    {put : Option (conn.Conn Bf Rn) → Rw} (borrow : (rowOps).row_mut t i = ok (some b, put))
    (same : Machines.Storage.RowsAgree rowOps rows (put (some a))) :
    (rowOps).count rows = (rowOps).count t ∧ (rowOps).row rows i = ok (some a) ∧
      ∀ j, j ≠ i → (rowOps).row rows j = (rowOps).row t j := by
  obtain ⟨count, read⟩ := laws.rows.2.1 t i b put borrow a
  refine ⟨same.count.trans count, ?_, fun j ne => ?_⟩
  · rw [same.row i, read i]; simp
  · rw [same.row j, read j]; simp [ne]

/-- A row read at its place is borrowed there. -/
theorem borrow_of_row (laws : TcpStorageLaws mem) {t : Rw} {i : Usize} {b : conn.Conn Bf Rn}
    (row : (rowOps).row t i = ok (some b)) :
    ∃ put, (rowOps).row_mut t i = ok (some b, put) := by
  obtain ⟨o, put, read, borrow⟩ := laws.rows.1 t i
  rw [row] at read
  have e := Library.ok_inj read
  subst e
  exact ⟨put, borrow⟩

/-- One connection per segment is kept when the row at `i` keeps its ends and, if it now
holds a four-tuple, held one before. -/
theorem one_after {t rows : Rw} {i : Usize} {b a : conn.Conn Bf Rn}
    (before : (rowOps).row t i = ok (some b)) (after : (rowOps).row rows i = ok (some a))
    (others : ∀ j, j ≠ i → (rowOps).row rows j = (rowOps).row t j)
    (ends : a.ends = b.ends) (live : HasFourTuple a.state → HasFourTuple b.state)
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (one : TcpLayerFlow.OneConnection mem t net sp dp) :
    TcpLayerFlow.OneConnection mem rows net sp dp := by
  have back : ∀ j, Answers mem rows net sp dp j .Connection → Answers mem t net sp dp j .Connection := by
    intro j answer
    rcases answer with ⟨_, no⟩ | ⟨r, read, m⟩
    · cases no
    · by_cases ji : j = i
      · subst ji
        rw [after] at read
        have e := Option.some.inj (Library.ok_inj read)
        subst e
        obtain ⟨ma, ma_eq, ma_conn, -⟩ := matches_peer_spec a net sp dp
        rw [m] at ma_eq
        have e := Library.ok_inj ma_eq
        subst e
        obtain ⟨four, rest⟩ := ma_conn.1 rfl
        obtain ⟨mb, mb_eq, mb_conn, -⟩ := matches_peer_spec b net sp dp
        have : mb = .Connection := mb_conn.2 ⟨live four, by rw [← ends]; exact rest⟩
        exact Or.inr ⟨b, before, this ▸ mb_eq⟩
      · exact Or.inr ⟨r, (others j ji) ▸ read, m⟩
  intro x y ax ay
  exact one x y (back x ax) (back y ay)

/-! ## The octets to send -/

/-- Dropping `k` octets from the front of a ring: the start moves `k` on (or to zero when all
go), the length falls by `k`, the storage stays. -/
theorem ringBytes_drop {B : Type} {bR : core.convert.AsRef B (Slice U8)}
    {bM : core.convert.AsMut B (Slice U8)} (lw : PoolProofs.Lawful bR bM) {r r' : ring.Ring B}
    {k : Nat} (storage : r'.storage = r.storage) (len : r'.len.val = r.len.val - k)
    (start : r'.start.val = if r.len.val ≤ k then 0
      else (r.start.val + k) % (lw.view r.storage).length) :
    ringBytes lw r' = (ringBytes lw r).drop k := by
  unfold ringBytes
  rw [storage, ringSlice_drop, len]
  by_cases all : r.len.val ≤ k
  · have : r.len.val - k = 0 := by omega
    rw [this, ringSlice_zero, ringSlice_zero]
  · rw [start]
    simp only [all, ↓reduceIte]
    exact ringSlice_mod _ _ _

/-! ## The row after stays quiet -/

/-- The quiet clauses of the row after a pure ACK, from those of the row before, when the row
neither closes, nor enters TIME-WAIT, nor becomes an orphan in FIN-WAIT-2. The RTO is given. -/
theorem quiet_after (laws : TcpStorageLaws mem) {b a : conn.Conn Bf Rn} {ack clock : U64}
    {window : U16} (taken : PureAckTaken laws b ack window clock a)
    (plain : Plain b) (stamps : b.agreed.stamps = .Off) (early : b.early.len = 0#usize)
    (idle : b.idle = .Off) (keepAlive : b.last_keep_alive = seq.FAR)
    (wake : clock.val < b.timers.wake.val)
    (first : b.timers.wake.val = min b.timers.retransmit.val (min b.timers.ack.val
      (min b.timers.time_wait.val (min b.timers.persist.val b.timers.idle.val))))
    (mask : b.state = .SynReceived ∨ b.send.una = b.send.iss ∨
      b.cold_mask.val &&& conn.COLD_TX.val = 0)
    (open_ : a.state ≠ .Closed) (notTw : a.state ≠ .TimeWait) (sending : 0 < a.send.window.val)
    (rto : 0 < (TcpEffect.rtoMs a).val)
    (noOrphanWait : ¬ (a.state = .FinWait2 ∧ b.orphaned = true)) :
    WellFormedRow laws a ∧ Plain a ∧ a.agreed.stamps = .Off ∧ a.early.len = 0#usize ∧
      a.idle = .Off ∧ a.last_keep_alive = seq.FAR ∧ clock.val < a.timers.wake.val ∧
      a.timers.wake.val = min a.timers.retransmit.val (min a.timers.ack.val
        (min a.timers.time_wait.val (min a.timers.persist.val a.timers.idle.val))) ∧
      a.tw_at_far = false ∧
      (a.state = .SynReceived ∨ a.send.una = a.send.iss ∨ a.cold_mask.val &&& conn.COLD_TX.val = 0) := by
  obtain ⟨plainA, txA, -⟩ := taken.plain plain sending mask
  obtain ⟨twKept, notFar⟩ := taken.waits open_ notTw noOrphanWait
  obtain ⟨persistKept, ackKept, idleKept⟩ := taken.timers open_ notTw
  obtain ⟨retransmit, wakeA⟩ := taken.retransmit open_ notTw plain.ecn.2.2.1
  have below : clock.val < U64.max := by
    have := b.timers.wake.hBounds; have := wake; scalar_tac
  have nowA : clock.val ≤ a.now.val := by
    rw [taken.now]; unfold rowTime; split <;> scalar_tac
  have retransmitLater : clock.val < a.timers.retransmit.val := by
    rw [retransmit]
    split
    · rw [seq.FAR_val]; have : U64.max = 18446744073709551615 := by scalar_tac
      omega
    · rw [Library.u64_saturating_add_val]; omega
  refine ⟨taken.wellFormed open_, plainA, ?_, ?_, ?_, ?_, ?_, wakeA, notFar, Or.inr (Or.inr txA)⟩
  · rw [taken.connection.1]; exact stamps
  · rw [taken.receiver.2.2]; exact early
  · rw [taken.settings.2.2.1]; exact idle
  · rw [taken.settings.2.2.2]; exact keepAlive
  · rw [wakeA, twKept, ackKept, idleKept]
    rw [first] at wake
    simp only [Nat.lt_min] at wake ⊢
    have persistLater : clock.val < a.timers.persist.val := persistKept.later wake.2.2.2.1 nowA (by
      have rtoValue := TcpEffect.rtoMs_val a
      change 1 ≤ a.incarnation.rtt.rto.val
      omega)
    omega

end TcpLayerTopJoin
