import StackProofs.Acceptance.OnePair
import StackProofs.Acceptance.OnePairRun.Dials
import StackProofs.Acceptance.OnePairRun.Listens

/-! # Two logs that `OnePair` is about

`dials` and `listens` are the logs of the two ends of one connection in a run of two hosts of this stack (`OnePairRun/Segments.lean`):
"a" goes one way and is lost, is sent again after a second and read, and "b" comes back. Each log meets every rule of RFC 9293
(`dials_ok`, `listens_ok`). Together they are what the statement asks of two connections (`joined`), and each end read what the other
wrote (`streams`). So what is given can be so, with octets both ways, one segment lost and one sent again (`lost_and_again`).

The segments, their times and the calls are those of the run. What stands between them (a sample of the round trip, the congestion
window, the timer) the hosts don't show; it is written here as the rules ask, and so is the function that gives the initial sequence
numbers (`config`). -/

open Machines.Streams (Side)
open TcpProtoSpec TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

def logs : Side → List (Entry Unit)
  | .a => dials
  | .b => listens

/-- How many entries each log has before the call `i`. The calls: `b` listens; `a` dials, writes "a" and sends its SYN; `b` answers; `a`
sends "a", which is lost, and sends it again; `b` takes it, reads it, writes "b" and sends it; `a` takes it, reads it and acknowledges it;
`b` takes the ACK. -/
def cut : Side → Nat → Nat
  | .a, i => [0, 0, 2, 3, 4, 4, 8, 11, 11, 11, 11, 11, 12, 13].getD i 14
  | .b, i => [0, 1, 1, 1, 1, 3, 3, 3, 6, 7, 8, 9, 9, 9, 9].getD i 11

def logOf (e : Side) (i : Nat) : List (Entry Unit) := (logs e).take (cut e i)

/-- The entry at the place `q` is this segment, sent. -/
def SentAt (e : Side) (q : Nat) (seg : Segment) : Prop :=
  match (logs e)[q]? with
  | some (.sent y _) => y.seg = seg
  | _ => False

instance (e : Side) (q : Nat) (seg : Segment) : Decidable (SentAt e q seg) := by
  unfold SentAt; split <;> infer_instance

/-- What is asked of the entry at the place `p`, which the call `i` put there. -/
def CameAt (e : Side) (i p : Nat) : Prop :=
  match (logs e)[p]? with
  | some (.received x _) => ∃ j < i, (∃ q < 14, (cut e.other j ≤ q ∧ q < cut e.other (j + 1)) ∧ SentAt e.other q x.seg) ∧
      (sentNew agreed (logOf .a (i + 1)) ≤ sentNew agreed (logOf .a j) + 2 ^ 30 ∧
        sentNew agreed (logOf .b (i + 1)) ≤ sentNew agreed (logOf .b j) + 2 ^ 30)
  | _ => True

instance (e : Side) (i p : Nat) : Decidable (CameAt e i p) := by
  unfold CameAt; split <;> infer_instance

theorem came_at : ∀ i < 15, ∀ p < 14, (cut .a i ≤ p ∧ p < cut .a (i + 1) → CameAt .a i p) ∧
    (cut .b i ≤ p ∧ p < cut .b (i + 1) → CameAt .b i p) := by decide +kernel

theorem cut_le : ∀ e i, cut e i ≤ (logs e).length := by
  intro e i
  by_cases early : i < 15
  · revert i; cases e <;> decide
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
    cases e <;> simp [cut, List.getD, logs, dials, listens]

theorem place_of_adds {e : Side} {i : Nat} {before : List (Entry Unit)} {x : Entry Unit} (adds : Adds (logOf e) i before x) :
    (cut e i ≤ before.length ∧ before.length < cut e (i + 1)) ∧ (logs e)[before.length]? = some x := by
  obtain ⟨old, after, new⟩ := adds
  have long := congrArg List.length new
  have here := congrArg (·[before.length]?) new
  simp only [logOf, List.length_take, Nat.min_eq_left (cut_le _ _), List.length_append, List.length_cons] at old long
  have inside : before.length < cut e (i + 1) := by omega
  simp only [logOf, List.getElem?_take, inside, ↓reduceIte, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero] at here
  exact ⟨⟨old, inside⟩, here⟩

theorem adds_of_place {e : Side} {j q : Nat} {x : Entry Unit} (place : cut e j ≤ q ∧ q < cut e (j + 1))
    (here : (logs e)[q]? = some x) : Adds (logOf e) j ((logs e).take q) x := by
  obtain ⟨short, is⟩ := List.getElem?_eq_some_iff.mp here
  refine ⟨by simp [logOf]; omega, ((logs e).drop (q + 1)).take (cut e (j + 1) - (q + 1)), ?_⟩
  have split : logs e = (logs e).take q ++ x :: (logs e).drop (q + 1) := by
    rw [← is, List.cons_getElem_drop_succ, List.take_append_drop]
  have front : ((logs e).take q).length = q := List.length_take_of_le short.le
  conv_lhs => rw [logOf, split, List.take_append, front, show cut e (j + 1) - q = (cut e (j + 1) - (q + 1)) + 1 by omega,
    List.take_succ_cons, List.take_of_length_le (by omega)]

/-- **What the statement asks of two connections is so of these.** -/
theorem joined : Joined 15 (fun _ => agreed) logOf := by
  intro e i early before x more adds _
  obtain ⟨place, here⟩ := place_of_adds adds
  have came : CameAt e i before.length := by
    have := came_at i early before.length (by have := cut_le e (i + 1); cases e <;> simp [logs, dials, listens] at this <;> omega)
    cases e
    · exact this.1 place
    · exact this.2 place
  unfold CameAt at came
  rw [here] at came
  obtain ⟨j, before_, ⟨q, _, at_, sent⟩, one, two⟩ := came
  unfold SentAt at sent
  split at sent
  · rename_i y more_ is
    exact ⟨j, before_, ⟨_, y, more_, adds_of_place at_ is, sent⟩, fun d => by cases d <;> assumption⟩
  · exact sent.elim

/-- **What each program read is what the other wrote.** -/
theorem streams : sendStream dials = [97] ∧ receivedStream listens = [97] ∧ sendStream listens = [98] ∧ receivedStream dials = [98] := by
  decide +kernel

/-- "a" was sent twice, as the same segment, and came once. -/
theorem lost_and_again : (txs (proj dials)).map (·.seg.data) = [[], [97], [97], []] ∧
    (rxs (proj listens)).map (·.seg.data) = [[], [97], []] := by decide +kernel

end StackAccept.OnePair

#print axioms StackAccept.OnePair.joined
#print axioms StackAccept.OnePair.dials_ok
#print axioms StackAccept.OnePair.listens_ok
