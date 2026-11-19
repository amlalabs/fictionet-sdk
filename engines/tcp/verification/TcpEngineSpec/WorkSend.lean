import TcpEngineSpec.WorkBlocks
import TcpEngineSpec.WorkSize

/-!
# Work of the send side and the timers (check 5)

Each function here pairs a spec function with its work: `fooW args` is
`(foo args, fooWork args)`, so `fooW_result` is `rfl` and the count is
read off the definition of `foo`, line by line, as below.

Unit model, for all `Work*` files of the TCP engine:
* walking a list costs its length plus one (each `length`, `take`,
  `drop`, `filter`, `map`, `any`, `find?`, `++` of its first argument,
  `isEmpty` costs one);
* sorting and duplicate removal cost their counted mirrors
  (`WorkSort.mergeSortW`, `WorkSort.eraseDupsW`) on the same list;
* `reportBlocks` and `payloadLimit` cost `reportBlocksWork` and
  `payloadLimitWork` (`WorkBlocks`);
* a record update, an arithmetic operation, a comparison and a call of a
  supplied service (`ipOptionOctets`, the ISS source) cost one.

A function that branches is charged every walk of every branch, on the
same arguments, so its work does not depend on which branch runs. The
constant added to each is an over-count of its record updates and scalar
operations.
-/

namespace TcpSpec.Work

set_option autoImplicit false

/-- The text of the head entry of the retransmission queue. -/
def headData (t : Tcb) : Nat := (t.outstanding.head?.map (fun s => s.data.length)).getD 0

/-- `sendFin`: the `finReady` test (the queue length for `sentCapacity`),
    the append to the queue, the segment. -/
def sendFinWork (t : Tcb) : Nat := 2 * (t.outstanding.length + 1) + 6

/-- The test `mayDispatch t count`: `payloadLimit` five times, the unsent
    length four times, the queue length once. -/
def mayWork (t : Tcb) : Nat :=
  5 * payloadLimitWork t + 4 * (t.unsent.length + 1) + (t.outstanding.length + 1) + 12

/-- `dispatch`: the test, then `take`, `drop` and length of the unsent text,
    the append to the queue, and `sendFin` on a queue one entry longer;
    or `sendFin` on `t`. -/
def dispatchWork (t : Tcb) : Nat :=
  mayWork t + 3 * (t.unsent.length + 1) + (t.outstanding.length + 1) +
    (2 * (t.outstanding.length + 2) + 6) + sendFinWork t + 10

/-- `retransmitHead`: `payloadLimit` twice; the head entry's length, `take`,
    text length, the part's length and the tail's `drop` walk its text; the
    queue length for `sentCapacity`; the segment. -/
def retransmitHeadWork (t : Tcb) : Nat :=
  2 * payloadLimitWork t + 5 * (headData t + 1) + (t.outstanding.length + 1) + 14

/-- `zeroWindowProbe`: the emptiness test, `payloadLimit`, `take`, `drop`
    and length of the unsent text, the append to the queue. -/
def zeroWindowProbeWork (t : Tcb) : Nat :=
  payloadLimitWork t + 3 * (t.unsent.length + 1) + (t.outstanding.length + 1) + 10

/-- `sendKeepAlive`: scalar fields and a segment of at most one octet. -/
def sendKeepAliveWork : Nat := 8

/-- `poll`: the deadline tests and `failureReady` (the head entry), then
    every branch: the retransmission (on the TCB with its timers and
    scoreboard reset, whose walked fields are `t`'s, so its count is
    `retransmitHeadWork t`) and the head mark; the zero-window probe; the
    override dispatch (its count, the unsent length and `payloadLimit`, then
    `dispatch` on the TCB with a new congestion window, whose walked fields
    are `t`'s); the keep-alive. -/
def pollWork (t : Tcb) : Nat :=
  retransmitHeadWork t + zeroWindowProbeWork t + (t.unsent.length + 1) + payloadLimitWork t +
    dispatchWork t + sendKeepAliveWork + 40

def sendFinW (t : Tcb) : (Tcb × List Effect) × Nat := (sendFin t, sendFinWork t)
def dispatchW (t : Tcb) (c : Choice) (count : Nat) : (Tcb × List Effect) × Nat :=
  (dispatch t c count, dispatchWork t)
def retransmitHeadW (t : Tcb) : (Tcb × List Effect) × Nat :=
  (retransmitHead t, retransmitHeadWork t)
def zeroWindowProbeW (t : Tcb) : (Tcb × List Effect) × Nat :=
  (zeroWindowProbe t, zeroWindowProbeWork t)
def pollW (t : Tcb) (c : Choice) : (Tcb × List Effect) × Nat := (poll t c, pollWork t)

theorem sendFinW_result (t : Tcb) : (sendFinW t).1 = sendFin t := rfl
theorem dispatchW_result (t : Tcb) (c : Choice) (count : Nat) :
    (dispatchW t c count).1 = dispatch t c count := rfl
theorem retransmitHeadW_result (t : Tcb) : (retransmitHeadW t).1 = retransmitHead t := rfl
theorem zeroWindowProbeW_result (t : Tcb) : (zeroWindowProbeW t).1 = zeroWindowProbe t := rfl
theorem pollW_result (t : Tcb) (c : Choice) : (pollW t c).1 = poll t c := rfl

/-! ## Bounds in the size of the TCB -/

/-- The square every per-call bound is stated in. -/
def sq (B : Nat) : Nat := (B + 2) * (B + 2)

theorem lin_sq {x B : Nat} (h : x ≤ B) : x + 2 ≤ sq B := by
  unfold sq
  have := Nat.le_mul_self (B + 2)
  omega

theorem size_parts (t : Tcb) :
    t.held.length + t.sackHistory.length ≤ size t ∧ t.unsent.length ≤ size t ∧
      t.outstanding.length ≤ size t ∧ headData t ≤ size t ∧ t.tsHistory.length ≤ size t ∧
      t.peerSacks.length ≤ size t ∧ t.ready.length ≤ size t := by
  have oc := outCells_eq t.outstanding
  have hd : headData t ≤ SendReach.dataCells t.outstanding := by
    unfold headData
    cases e : t.outstanding with
    | nil => simp
    | cons s rest => simp [SendReach.dataCells]
  unfold size
  omega

theorem payload_sq {B : Nat} (t : Tcb) (h : size t ≤ B) : payloadLimitWork t ≤ 22 * sq B := by
  have p := payloadLimitWork_le t
  have parts := (size_parts t).1
  have : (t.held.length + t.sackHistory.length + 2) * (t.held.length + t.sackHistory.length + 2) ≤
      sq B := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem sendFinWork_le {B : Nat} (t : Tcb) (h : size t ≤ B) : sendFinWork t ≤ 6 * sq B := by
  have := (size_parts t).2.2.1
  have := lin_sq (B := B) (le_refl B)
  unfold sendFinWork
  omega

theorem mayWork_le {B : Nat} (t : Tcb) (h : size t ≤ B) : mayWork t ≤ 125 * sq B := by
  have p := payload_sq t h
  have := (size_parts t).2.1
  have := (size_parts t).2.2.1
  have := lin_sq (B := B) (le_refl B)
  unfold mayWork
  omega

theorem dispatchWork_le {B : Nat} (t : Tcb) (h : size t ≤ B) : dispatchWork t ≤ 150 * sq B := by
  have m := mayWork_le t h
  have f := sendFinWork_le t h
  have := (size_parts t).2.1
  have := (size_parts t).2.2.1
  have := lin_sq (B := B) (le_refl B)
  unfold dispatchWork
  omega

theorem retransmitHeadWork_le {B : Nat} (t : Tcb) (h : size t ≤ B) :
    retransmitHeadWork t ≤ 60 * sq B := by
  have p := payload_sq t h
  have := (size_parts t).2.2.1
  have := (size_parts t).2.2.2.1
  have := lin_sq (B := B) (le_refl B)
  unfold retransmitHeadWork
  omega

theorem zeroWindowProbeWork_le {B : Nat} (t : Tcb) (h : size t ≤ B) :
    zeroWindowProbeWork t ≤ 30 * sq B := by
  have p := payload_sq t h
  have := (size_parts t).2.1
  have := (size_parts t).2.2.1
  have := lin_sq (B := B) (le_refl B)
  unfold zeroWindowProbeWork
  omega

theorem pollWork_le {B : Nat} (t : Tcb) (h : size t ≤ B) : pollWork t ≤ 290 * sq B := by
  have r := retransmitHeadWork_le t h
  have z := zeroWindowProbeWork_le t h
  have d := dispatchWork_le t h
  have p := payload_sq t h
  have := (size_parts t).2.1
  have := lin_sq (B := B) (le_refl B)
  unfold pollWork sendKeepAliveWork
  omega

end TcpSpec.Work
