import Library
import FictionetLayerTcp
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.EchoesUnsent

/-! # `Tcp::row_would_owe_reset`, the one place proofs read it

`row_would_owe_reset` answers whether the row at `at_` would answer the
segment with a reset (RFC 9293 §3.10.7), so that `take` can refuse the segment
while the reset ring is full. No row, or a segment with RST, owes none. A
`CLOSED` row owes one; a `LISTEN` row owes one for an ACK; a `SYN-SENT` row for
an ACK outside `(ISS, SND.MAX]` (`synSentUnacceptable`); a `SYN-RECEIVED` row
for an ACK inside `[SND.UNA - MAX.SND.WND, SND.UNA]` (`synReceivedAcceptable`,
the ACK it answers with a reset after the `SYN,ACK` was given up); a
synchronized row owes none.

`row_would_owe_reset_effect` states a run as `Run`, one constructor per
outcome. A proof builds a run with `(row_would_owe_reset_effect mem …).mpr (.listen slot noRst
state readAck)` and reads one with `cases (row_would_owe_reset_effect mem …).mp
h`. `reset_eq`, `listen_eq`, `synchronized_eq`, `noRst_of_owes`, `eq_of_row` and
`eq_of_incarnation` are the
outcomes proofs use most, stated once here.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerRowWouldOweReset

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A `SYN-SENT` row owes a reset for an ACK at or below its ISS, beyond
`SND.MAX`, or echoing an unsent timestamp (RFC 9293 §3.10.7.3, RFC 7323 §4.1). -/
def synSentUnacceptable (row : conn.Conn Bf Rn) (ack : U64)
    (stamps : Option (U32 × U32)) : Bool :=
  ((ack <= row.incarnation.send.iss) || (ack > row.incarnation.send.max)) ||
    TcpEffect.echoesUnsent row stamps

/-- A `SYN-RECEIVED` row owes a reset for an ACK from `low` (`SND.UNA` less
the largest window it sent) up to `SND.UNA`. -/
def synReceivedAcceptable (row : conn.Conn Bf Rn) (ack low : U64) : Bool :=
  (low <= ack) && (ack <= row.incarnation.send.una)

/-- What a run of `row_would_owe_reset` for the row at `at_` and the segment
`sg` answered. -/
inductive Run (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (sg : arrive.Seg) : Bool → Prop
  /-- No row at `at_`. -/
  | vacant (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok none) :
      Run s at_ sg false
  /-- The segment has RST. -/
  | reset {row : conn.Conn Bf Rn}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (rst : arrive.has sg.flags arrive.RST = ok true) :
      Run s at_ sg false
  /-- A `CLOSED` row. -/
  | closed {row : conn.Conn Bf Rn}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (state : row.incarnation.state = .Closed) :
      Run s at_ sg true
  /-- A `LISTEN` row: a reset for an ACK. -/
  | listen {row : conn.Conn Bf Rn} {ack : Bool}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (state : row.incarnation.state = .Listen)
      (readAck : arrive.has sg.flags arrive.ACK = ok ack) :
      Run s at_ sg ack
  /-- A `SYN-SENT` row and a segment without ACK. -/
  | synSentNoAck {row : conn.Conn Bf Rn}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (state : row.incarnation.state = .SynSent)
      (noAck : arrive.has sg.flags arrive.ACK = ok false) :
      Run s at_ sg false
  /-- A `SYN-SENT` row and an ACK, read against `SND.UNA` and timestamp echo. -/
  | synSent {row : conn.Conn Bf Rn} {ack : U64}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (state : row.incarnation.state = .SynSent)
      (hasAck : arrive.has sg.flags arrive.ACK = ok true)
      (lifted : seq.lift_seq row.incarnation.send.una sg.ack = ok ack) :
      Run s at_ sg (synSentUnacceptable row ack sg.stamps)
  /-- A `SYN-RECEIVED` row and a segment without ACK. -/
  | synReceivedNoAck {row : conn.Conn Bf Rn}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (state : row.incarnation.state = .SynReceived)
      (noAck : arrive.has sg.flags arrive.ACK = ok false) :
      Run s at_ sg false
  /-- A `SYN-RECEIVED` row and an ACK, read against `SND.UNA` and the largest
  window sent. -/
  | synReceived {row : conn.Conn Bf Rn} {ack low : U64}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (state : row.incarnation.state = .SynReceived)
      (hasAck : arrive.has sg.flags arrive.ACK = ok true)
      (lifted : seq.lift_seq row.incarnation.send.una sg.ack = ok ack)
      (lower : seq.sub0 row.incarnation.send.una row.incarnation.send.max_window = ok low) :
      Run s at_ sg (synReceivedAcceptable row ack low)
  /-- A synchronized row (`ESTABLISHED` to `TIME-WAIT`). -/
  | synchronized {row : conn.Conn Bf Rn}
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (noRst : arrive.has sg.flags arrive.RST = ok false)
      (notClosed : row.incarnation.state ≠ .Closed) (notListen : row.incarnation.state ≠ .Listen)
      (notSynSent : row.incarnation.state ≠ .SynSent)
      (notSynReceived : row.incarnation.state ≠ .SynReceived) :
      Run s at_ sg false

/-- A `Run` is a run of `row_would_owe_reset`. -/
theorem of_run {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg} {owes : Bool}
    (run : Run mem s at_ sg owes) : Tcp.row_would_owe_reset mem s at_ sg = ok owes := by
  unfold Tcp.row_would_owe_reset
  cases run with
  | vacant slot => rw [slot, bind_ok]
  | reset slot rst => rw [slot, bind_ok]; simp only [rst, bind_ok, ↓reduceIte]
  | closed slot noRst state =>
    rw [slot, bind_ok]; simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, state]
  | listen slot noRst state readAck =>
    rw [slot, bind_ok]; simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, state, readAck]
  | synSentNoAck slot noRst state noAck =>
    rw [slot, bind_ok]
    simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, state, noAck]
  | @synSent row ack slot noRst state hasAck lifted =>
    rw [slot, bind_ok]
    simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, state, hasAck, lifted,
      synSentUnacceptable]
    by_cases h1 : ack <= row.incarnation.send.iss
    · simp [h1]
    · by_cases h2 : ack > row.incarnation.send.max
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        exact TcpEffect.echoes_unsent_eq _ _ _ _ row sg.stamps
  | synReceivedNoAck slot noRst state noAck =>
    rw [slot, bind_ok]
    simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, state, noAck]
  | synReceived slot noRst state hasAck lifted lower =>
    rw [slot, bind_ok]
    simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, state, hasAck, lifted, lower,
      synReceivedAcceptable]
  | @synchronized row slot noRst notClosed notListen notSynSent notSynReceived =>
    rw [slot, bind_ok]
    simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte]
    cases state : row.incarnation.state
    case Closed => exact absurd state notClosed
    case Listen => exact absurd state notListen
    case SynSent => exact absurd state notSynSent
    case SynReceived => exact absurd state notSynReceived
    all_goals rfl

/-- A run of `row_would_owe_reset` is a `Run`. -/
theorem to_run {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg} {owes : Bool}
    (h : Tcp.row_would_owe_reset mem s at_ sg = ok owes) : Run mem s at_ sg owes := by
  unfold Tcp.row_would_owe_reset at h
  obtain ⟨o, slot, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => obtain rfl := Result.ok_injective h; exact .vacant slot
  | some row =>
    obtain ⟨rst, readRst, h⟩ := Library.bind_ok_inv h
    cases rst with
    | true =>
      simp only [↓reduceIte] at h
      obtain rfl := Result.ok_injective h
      exact .reset slot readRst
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases state : row.incarnation.state <;> simp only [state] at h
      case Closed => obtain rfl := Result.ok_injective h; exact .closed slot readRst state
      case Listen => exact .listen slot readRst state h
      case SynSent =>
        obtain ⟨ack, readAck, h⟩ := Library.bind_ok_inv h
        cases ack with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := Result.ok_injective h
          exact .synSentNoAck slot readRst state readAck
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨lifted, liftRun, h⟩ := Library.bind_ok_inv h
          have heq : owes = synSentUnacceptable row lifted sg.stamps := by
            unfold synSentUnacceptable
            by_cases h1 : lifted <= row.incarnation.send.iss
            · simp only [h1, ↓reduceIte] at h
              rw [← Result.ok_injective h]
              simp [h1]
            · by_cases h2 : lifted > row.incarnation.send.max
              · simp only [h1, h2, ↓reduceIte] at h
                rw [← Result.ok_injective h]
                simp [h1, h2]
              · simp only [h1, h2, ↓reduceIte] at h
                rw [TcpEffect.echoes_unsent_eq] at h
                rw [← Result.ok_injective h]
                simp [h1, h2]
          rw [heq]
          exact .synSent slot readRst state readAck liftRun
      case SynReceived =>
        obtain ⟨ack, readAck, h⟩ := Library.bind_ok_inv h
        cases ack with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain rfl := Result.ok_injective h
          exact .synReceivedNoAck slot readRst state readAck
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨lifted, liftRun, h⟩ := Library.bind_ok_inv h
          obtain ⟨low, lowRun, h⟩ := Library.bind_ok_inv h
          obtain rfl := Result.ok_injective h
          exact .synReceived slot readRst state readAck liftRun lowRun
      all_goals
        obtain rfl := Result.ok_injective h
        exact .synchronized slot readRst (by simp [state]) (by simp [state]) (by simp [state])
          (by simp [state])

/-- `row_would_owe_reset`, stated once: a run answers `owes` exactly when `Run` says so. -/
theorem row_would_owe_reset_effect (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (sg : arrive.Seg)
    (owes : Bool) :
    Tcp.row_would_owe_reset mem s at_ sg = ok owes ↔ Run mem s at_ sg owes :=
  ⟨to_run mem, of_run mem⟩

/-- A segment with RST owes no reset. -/
theorem reset_eq {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg} {row : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (rst : (sg.flags &&& arrive.RST) ≠ 0#u8) :
    Tcp.row_would_owe_reset mem s at_ sg = ok false :=
  of_run mem (.reset slot (by rw [TcpLayerHas.has_eq]; simp [rst]))

/-- A `LISTEN` row and a segment without RST: a reset exactly for an ACK. -/
theorem listen_eq {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg} {row : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (state : row.incarnation.state = .Listen) (noRst : (sg.flags &&& arrive.RST) = 0#u8) :
    Tcp.row_would_owe_reset mem s at_ sg = ok ((sg.flags &&& arrive.ACK) != 0#u8) :=
  of_run mem (.listen slot (by rw [TcpLayerHas.has_eq]; simp [noRst]) state (TcpLayerHas.has_eq _ _))

private theorem noRst_of_run {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg} {owes : Bool}
    (run : Run mem s at_ sg owes) (owing : owes = true) :
    ((sg.flags &&& arrive.RST) != 0#u8) = false := by
  have noRst : arrive.has sg.flags arrive.RST = ok false → ((sg.flags &&& arrive.RST) != 0#u8) = false :=
    fun e => Result.ok_injective ((TcpLayerHas.has_eq _ _).symm.trans e)
  cases run with
  | closed _ noRstRun _ => exact noRst noRstRun
  | listen _ noRstRun _ _ => exact noRst noRstRun
  | synSent _ noRstRun _ _ _ => exact noRst noRstRun
  | synReceived _ noRstRun _ _ _ _ => exact noRst noRstRun
  | _ => exact absurd owing Bool.false_ne_true

/-- A synchronized row owes no reset, whatever the segment. -/
theorem synchronized_eq {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg} {row : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (notClosed : row.incarnation.state ≠ .Closed) (notListen : row.incarnation.state ≠ .Listen)
    (notSynSent : row.incarnation.state ≠ .SynSent)
    (notSynReceived : row.incarnation.state ≠ .SynReceived) :
    Tcp.row_would_owe_reset mem s at_ sg = ok false := by
  cases rst : ((sg.flags &&& arrive.RST) != 0#u8)
  · exact of_run mem (.synchronized slot (by rw [TcpLayerHas.has_eq, rst]) notClosed notListen
      notSynSent notSynReceived)
  · exact of_run mem (.reset slot (by rw [TcpLayerHas.has_eq, rst]))

/-- A row that owes a reset was sent a segment without RST. -/
theorem noRst_of_owes {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sg : arrive.Seg}
    (h : Tcp.row_would_owe_reset mem s at_ sg = ok true) :
    ((sg.flags &&& arrive.RST) != 0#u8) = false :=
  noRst_of_run mem (to_run mem h) rfl

private theorem synReceived_eq {a b : Tcp M Bf Rn Rw Ow} {at_ : Usize} (sg : arrive.Seg)
    {rowA rowB : conn.Conn Bf Rn}
    (slotA : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows at_ = ok (some rowA))
    (slotB : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows at_ = ok (some rowB))
    (noRst : arrive.has sg.flags arrive.RST = ok false)
    (stA : rowA.incarnation.state = .SynReceived)
    (stB : rowB.incarnation.state = .SynReceived)
    (sendEq : rowA.incarnation.send = rowB.incarnation.send) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  unfold Tcp.row_would_owe_reset
  rw [slotA, slotB, bind_ok, bind_ok]
  simp only [noRst, bind_ok, Bool.false_eq_true, ↓reduceIte, stA, stB, sendEq]

/-- Outside `SYN-SENT`, `row_would_owe_reset` reads the row only through its
incarnation: two hosts whose rows at `at_` agree on it answer the same,
failures included. -/
theorem eq_of_incarnation {a b : Tcp M Bf Rn Rw Ow} {at_ : Usize} (sg : arrive.Seg)
    {rowA rowB : conn.Conn Bf Rn}
    (slotA : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows at_ = ok (some rowA))
    (slotB : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows at_ = ok (some rowB))
    (notSynSent : rowA.incarnation.state ≠ .SynSent)
    (same : rowA.incarnation = rowB.incarnation) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  by_cases hrst : (sg.flags &&& arrive.RST) = 0#u8
  · have noRst : arrive.has sg.flags arrive.RST = ok false := by
      rw [TcpLayerHas.has_eq]; simp [hrst]
    have hstEq : rowB.incarnation.state = rowA.incarnation.state := (congrArg (·.state) same).symm
    cases hstA : rowA.incarnation.state
    · rw [of_run mem (.closed slotA noRst hstA),
        of_run mem (.closed slotB noRst (hstEq.trans hstA))]
    · rw [listen_eq mem slotA hstA hrst, listen_eq mem slotB (hstEq.trans hstA) hrst]
    · exact absurd hstA notSynSent
    · exact synReceived_eq mem sg slotA slotB noRst hstA (hstEq.trans hstA)
        (congrArg (·.send) same)
    all_goals
      have hstB : rowB.incarnation.state = _ := hstEq.trans hstA
      rw [synchronized_eq mem slotA (by simp [hstA]) (by simp [hstA]) (by simp [hstA]) (by simp [hstA]),
        synchronized_eq mem slotB (by simp [hstB]) (by simp [hstB]) (by simp [hstB]) (by simp [hstB])]
  · rw [reset_eq mem slotA hrst, reset_eq mem slotB hrst]

/-- Two hosts whose row reads at `at_` answer the same answer the same, failures included. -/
theorem eq_of_row {a b : Tcp M Bf Rn Rw Ow} {at_ : Usize} (sg : arrive.Seg)
    (same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row a.rows at_ =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row b.rows at_) :
    Tcp.row_would_owe_reset mem a at_ sg = Tcp.row_would_owe_reset mem b at_ sg := by
  unfold Tcp.row_would_owe_reset
  rw [same]

end TcpLayerRowWouldOweReset
