import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.PureAck.Readback
import TcpLayer.Lemmas.PureAck.RtoRange
import TcpLayer.Lemmas.PureAck.Reachable
import TcpLayer.Top.Join.CloseReportPull
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Top.Join.PureAckArrivesParts

/-! # An ACK that arrives at TCP: what the connection is after it

For SYN-RECEIVED, FIN-WAIT-1, CLOSE-WAIT, CLOSING and LAST-ACK. ESTABLISHED has a fast path
of its own and FIN-WAIT-2 takes the general path: this theorem says nothing of those two, which
need their own statement. `QuietRow`, `QuietHost` and `Elsewhere` are TCP's: they are given
before the ACK and given back after it, and only TCP opens them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_interface_datagrams
open TcpLayerTopInv TcpLayerPureAck
open fictionet_interface_streams.tcp (TcpReport)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The octets TCP still holds to send, in order. -/
noncomputable def toSend (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : List U8 :=
  TcpLayerTopDataRing.ringBytes (bufLaw laws) row.send_buffer

/-- The octets TCP holds for the user to read, in order. -/
noncomputable def toRead (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) : List U8 :=
  TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer

/-- TCP's clock after a call at `now`: the later of its clock and `now`. -/
def clockAfter (h : Tcp M Bf Rn Rw Ow) (now : U64) : U64 := TcpLayerStepClock.effNow h now

/-- The connection's time for a segment taken when TCP's clock reads `clock`. -/
def connTime (row : conn.Conn Bf Rn) (clock : U64) : U64 := rowTime row clock

/-- When TCP next retransmits on this connection; none while the retransmission timer is off
(RFC 6298 5.1, 5.2). -/
def retransmitAt (row : conn.Conn Bf Rn) : Option U64 :=
  if row.timers.retransmit = seq.FAR then none else some row.timers.retransmit

/-- When TIME-WAIT ends, for a connection in TIME-WAIT. -/
def timeWaitEnds (row : conn.Conn Bf Rn) : Option U64 :=
  match row.state with
  | .TimeWait => some row.timers.time_wait
  | _ => none

/-- The close report TCP holds for the user, if any. -/
def closeToTell (row : conn.Conn Bf Rn) : Option TcpReport :=
  if row.reports.pending then closeReport row.reports.close else none

/-- The same connection: its four-tuple, and the handle the user holds still names it. -/
def SameConnection (b a : conn.Conn Bf Rn) : Prop := a.ends = b.ends ∧ a.generation = b.generation

/-- The connection's record is well formed, uses none of TCP's optional features, and has no
timer due at `clock`. Only TCP opens this. -/
structure QuietRow (laws : TcpStorageLaws mem) (row : conn.Conn Bf Rn) (clock : U64) : Prop where
  sound : WellFormedRow laws row
  plain : Plain row
  stamps : row.agreed.stamps = .Off
  early : row.early.len = 0#usize
  idle : row.idle = .Off
  keepAlive : row.last_keep_alive = seq.FAR
  timers : clock.val < row.timers.wake.val
  first : row.timers.wake.val = min row.timers.retransmit.val (min row.timers.ack.val
    (min row.timers.time_wait.val (min row.timers.persist.val row.timers.idle.val)))
  notFar : row.tw_at_far = false
  rto : 0 < (TcpEffect.rtoMs row).val
  mask : row.state = .SynReceived ∨ row.send.una = row.send.iss ∨ row.cold_mask.val &&& conn.COLD_TX.val = 0
  tx : TxChecksumAndMtuOk row

/-- No two connections of the host have the same ends, no SYN cookie is out, and TCP has noted
every report it holds for the user. Only TCP opens this. -/
structure QuietHost (h : Tcp M Bf Rn Rw Ow) : Prop where
  counted : ∃ n, (rowOps).count h.rows = ok n
  one : ∀ net sp dp, TcpLayerFlow.OneConnection mem h.rows net sp dp
  noCookie : h.cookie_sent_at = none
  noted : h.reports_owed = false → ∀ j r, (rowOps).row h.rows j = ok (some r) → r.reports.pending = false
  /-- No connection's time is past TCP's clock. -/
  clock : ∀ j r, (rowOps).row h.rows j = ok (some r) → r.now.val ≤ h.clock.val

/-- TCP holds connection `row` at place `i` of `h`. -/
def Holds (h : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) : Prop :=
  (rowOps).row h.rows i = ok (some row)

/-- `h'` holds every connection `h` holds, except at place `i`. Only TCP opens this. -/
def Elsewhere (h h' : Tcp M Bf Rn Rw Ow) (i : Usize) : Prop :=
  (rowOps).count h'.rows = (rowOps).count h.rows ∧
    ∀ j, j ≠ i → (rowOps).row h'.rows j = (rowOps).row h.rows j

/-- TCP's clock after a call is not before its clock. -/
theorem clock_le_after (h : Tcp M Bf Rn Rw Ow) (now : U64) : h.clock.val ≤ (clockAfter h now).val := by
  unfold clockAfter TcpLayerStepClock.effNow; split <;> scalar_tac

/-- A row whose time is at most `clock` steps to `clock`. -/
theorem rowTime_le {b : conn.Conn Bf Rn} {clock : U64} (le : b.now.val ≤ clock.val) :
    (rowTime b clock).val ≤ clock.val := by
  unfold rowTime; split <;> scalar_tac

/-- After a call that writes back the row at `i` at the row's time for the call's clock and
keeps every other row, no row's time is past TCP's clock. -/
theorem clock_after {h h' : Tcp M Bf Rn Rw Ow} {i : Usize} {b a : conn.Conn Bf Rn} {now : U64}
    (host : QuietHost (mem := mem) h) (row : Holds (mem := mem) h i b) (readA : Holds (mem := mem) h' i a)
    (others : ∀ j, j ≠ i → (rowOps).row h'.rows j = (rowOps).row h.rows j)
    (clock : h'.clock = clockAfter h now) (aNow : a.now = rowTime b (clockAfter h now)) :
    ∀ j r, (rowOps).row h'.rows j = ok (some r) → r.now.val ≤ h'.clock.val := by
  intro j r read
  have up := clock_le_after h now
  rw [clock]
  by_cases ji : j = i
  · subst ji
    rw [readA] at read
    have e := Option.some.inj (Library.ok_inj read)
    subst e
    rw [aNow]
    exact rowTime_le (Nat.le_trans (host.clock j b row) up)
  · rw [others j ji] at read
    exact Nat.le_trans (host.clock j r read) up

/-- IP hands TCP the segment `bytes`, sent to one address of this host, not marked CE. -/
structure Carries (d : Datagram (Slice U8)) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) : Prop where
  ends : d.endpoints = match net with
    | .V4 source destination => .V4 source destination
    | .V6 source destination => .V6 source destination
  delivery : d.delivery = .Unicast
  single : destination_group d.endpoints = ok false
  noCe : d.traffic_class.val % 4 ≠ 3
  octets : DatagramSharedASliceU8.datagram d = ok bytes

/-- The connection after the ACK, in the words of RFC 9293, 6298 and 5681. -/
structure AfterPureAck (laws : TcpStorageLaws mem) (b : conn.Conn Bf Rn) (ack : U64) (window : U16)
    (clock : U64) (a : conn.Conn Bf Rn) : Prop where
  state : a.state = stateAfter b ack
  una : a.send.una = ack
  next : a.send.next = if b.send.next < ack then ack else b.send.next
  sent : a.send.max = b.send.max ∧ a.send.iss = b.send.iss
  fin : a.state ≠ .Closed → a.send.fin = b.send.fin
  windowNew : Newer b ack → a.send.window.val = window.val * 2 ^ b.agreed.send_shift.val ∧
    a.send.wl1 = b.recv.next ∧ a.send.wl2 = ack
  windowOld : ¬ Newer b ack → a.send.window.val = b.send.window.val - (ack.val - b.send.una.val) ∧
    a.send.wl1 = b.send.wl1 ∧ a.send.wl2 = b.send.wl2
  toSend : toSend laws a = (toSend laws b).drop (textAcked b ack)
  toRead : toRead laws a = toRead laws b
  receiver : a.recv = b.recv
  agreed : a.agreed = b.agreed
  same : SameConnection b a
  told : (a.state = .Closed → closeToTell a = some .ClosedNormally ∧
      { a.reports with close := .None, pending := false } = { b.reports with close := .None, pending := false }) ∧
    (a.state ≠ .Closed → a.reports = b.reports)
  timeWait : a.state = .TimeWait → ∃ t, timeWaitEnds a = some t ∧
    t.val = min ((connTime b clock).val + 2 * TcpProtoSpec.mslMs) seq.FAR.val
  resends : a.state ≠ .Closed → a.state ≠ .TimeWait → ack = b.send.max → retransmitAt a = none
  cwnd : 0 < a.send.window.val → b.congestion.cwnd.val ≤ a.congestion.cwnd.val
  rto : b.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
    1000 ≤ b.rtt.rto.val ∧ b.rtt.rto.val ≤ 60000 → 1000 ≤ a.rtt.rto.val ∧ a.rtt.rto.val ≤ 60000
  quiet : a.state ≠ .Closed → a.state ≠ .TimeWait → 0 < a.send.window.val →
    ¬ (a.state = .FinWait2 ∧ b.orphaned = true) → QuietRow laws a clock

theorem tcp_pure_ack_arrives (laws : TcpStorageLaws mem) {h : Tcp M Bf Rn Rw Ow} {i : Usize}
    {b : conn.Conn Bf Rn} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {d : Datagram (Slice U8)} {bytes : Slice U8} {window : U16} {ack now : U64} {protocol : U8}
    (host : QuietHost (mem := mem) h) (row : Holds (mem := mem) h i b)
    (quiet : QuietRow laws b (clockAfter h now))
    (state : b.state = .SynReceived ∨ b.state = .FinWait1 ∨ b.state = .CloseWait ∨
      b.state = .Closing ∨ b.state = .LastAck)
    (sending : 0 < b.send.window.val)
    (carried : Carries d net bytes) (size : bytes.length = 20)
    (segment : PureAck b net sp dp bytes window ack) :
    ∃ h' a,
      (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple mem).arrive
        h now (.Upward (.Transport protocol d)) = ok (.Done, h') ∧
      QuietHost (mem := mem) h' ∧ h'.clock = clockAfter h now ∧
      Holds (mem := mem) h' i a ∧ Elsewhere (mem := mem) h h' i ∧
      AfterPureAck laws b ack window (clockAfter h now) a := by
  have clockB := quiet.timers
  have ready : ReadyForAck b (TcpLayerStepClock.effNow h now) :=
    ⟨state, quiet.stamps, quiet.early, quiet.idle, quiet.keepAlive, sending, quiet.timers, quiet.notFar⟩
  obtain ⟨put, borrow⟩ := borrow_of_row laws row
  obtain ⟨_, _, _, _, decodes, -, -, flagged, -⟩ := segment.segment
  obtain ⟨syns, arrive⟩ := arrive_of_take (mem := mem) (h := h) (now := now) (protocol := protocol)
    carried.ends carried.delivery carried.single carried.octets
    decodes (by rw [flagged]) host.noCookie
  obtain ⟨_, _, _, seqWire, _, _, _, _, _, _, _, _, at_, _⟩ := segment.segment
  obtain ⟨a, steps, taken⟩ := row_steps laws quiet.sound ready at_ segment.opened segment.new
  obtain ⟨rows, flows, run, same⟩ := host_takes_steps laws (mtu := h.device_mtu) (syns := syns)
    borrow host.counted (host.one net) segment ready
    (decide_eq_false carried.noCe) size at_ steps
  obtain ⟨count, readA, others⟩ := rows_after laws borrow same
  have four : HasFourTuple b.state := by
    rcases state with s | s | s | s | s <;> rw [s] <;> trivial
  have hold := quiet.plain.ecn.2.2.1
  have rtoA := rto_positive_after laws quiet.sound ready steps quiet.rto
  refine ⟨_, a, arrive _ _ run, ?_, rfl, readA, ⟨count, others⟩, ?_⟩
  · refine ⟨?_, fun net' sp' dp' => one_after row readA others taken.connection.2.1 (fun _ => four)
      (host.one net' sp' dp'), host.noCookie, ?_, clock_after host row readA others rfl taken.now⟩
    · rw [count]; exact host.counted
    · intro owed j r read
      simp only [Bool.or_eq_false_iff] at owed
      by_cases ji : j = i
      · subst ji
        rw [readA] at read
        have e := Option.some.inj (Library.ok_inj read)
        subst e
        exact owed.2
      · rw [others j ji] at read
        exact host.noted owed.1 j r read
  · refine {
      state := taken.state, una := taken.una, next := taken.next, sent := ⟨taken.max, taken.iss⟩,
      fin := taken.fin.2, windowNew := taken.windowNew, windowOld := taken.windowOld,
      toSend := ringBytes_drop _ quiet.sound.sendRing.stored taken.textStorage taken.textLen taken.textStart,
      toRead := by unfold toRead; rw [taken.receiver.2.1]
      receiver := taken.receiver.1, agreed := taken.connection.1,
      same := ⟨taken.connection.2.1, taken.owner.1⟩,
      told := ⟨fun closed => ?_, taken.reports.2⟩,
      timeWait := fun tw => ⟨a.timers.time_wait, by unfold timeWaitEnds; rw [tw], ?_⟩,
      resends := fun open_ notTw all => ?_,
      cwnd := fun window' => (taken.plain quiet.plain window' quiet.mask).2.2.1,
      rto := fun default range => rto_range_after laws quiet.sound ready steps default range,
      quiet := fun open_ notTw window' noOrphan => ?_ }
    · refine ⟨?_, by rw [taken.reports.1 closed]⟩
      unfold closeToTell
      rw [taken.reports.1 closed]
      rfl
    · rw [(taken.timeWait tw).1, taken.now]; rfl
    · unfold retransmitAt
      rw [(taken.retransmit open_ notTw hold).1]
      simp [all]
    · obtain ⟨sound, plain, stamps, early, idle, keepAlive, timers, first, notFar, mask⟩ :=
        quiet_after laws taken quiet.plain quiet.stamps quiet.early quiet.idle quiet.keepAlive
          quiet.timers quiet.first quiet.mask open_ notTw window' rtoA noOrphan
      obtain ⟨_, ends, sum, len⟩ := taken.connection
      exact ⟨sound, plain, stamps, early, idle, keepAlive, timers, first, notFar, rtoA, mask,
        by simpa only [TxChecksumAndMtuOk, ends, sum, len] using quiet.tx⟩

#print axioms tcp_pure_ack_arrives

/-- The well-formed clause of `QuietRow` holds for every live row of every reachable host that is not let go, on any lawful storage: heap and fixed memory alike. -/
example := @TcpLayerPureAck.wellFormed_of_reachable

/-- The send checksum and segment-length clause of `QuietRow` holds for every live row of
every reachable host, on any lawful storage: heap and fixed memory alike. -/
example := @TcpLayerPureAck.tx_of_reachable

end TcpLayerTopJoin
