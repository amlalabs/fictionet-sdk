import FictionetLayerTcp
import TcpLayer.Effect.Tcp.FindForLoop
import CoreProofs.Lemmas.Loop.For
import Library
import StorageLaws
import TcpLayer.Effect.Tcp.BoundToPeer
import TcpLayer.Effect.Tcp.MatchesPeer
import TcpLayer.Effect.Tcp.MatchesPeerEarly

/-! # `Tcp::find_for`, the one place proofs read it

`find_for` walks the host's rows in order. It answers the first row whose
`matches_peer` says `Connection`; failing that, the first row that says
`Listener` and is bound to the segment's address; failing that, the first that
says `Listener` and is bound to none; failing that, none. An empty slot answers
`No`. The listener-only walk of a TIME-WAIT hand-off passes connections by.

`find_for_effect` and `find_for_listener_effect` state this as `Picks` over
what each slot answers (`Answers`) and which rows are bound to no address
(`Unbound`). No other proof opens `Tcp.find_for_with_loop` for what the walk
picks. A change to how the Rust body is written changes this file; a change to
which row it picks changes `Picks` and the proofs that read it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.find_for_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16)
  (destination_port : Std.U16) :
    fictionet_layer_tcp.Tcp.find_for memoryMemoryInst self network source_port destination_port =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      Tcp.find_for_with_loop false memoryMemoryInst self.rows network source_port
        destination_port count count count 0#usize
      ) : Result (Option Std.Usize)) := rfl

end TcpEffect

namespace TcpLayerFindFor

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `matches_peer` always answers. -/
theorem matches_peer_ok {B E : Type} (row : conn.Conn B E)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ m, matches_peer row net sp dp = ok m := by
  obtain ⟨b, hb⟩ : ∃ b, bound_to_peer row.bound net = ok b := by
    simp only [TcpEffect.bound_to_peer_eq]
    cases row.bound <;> cases net <;> exact ⟨_, rfl⟩
  simp only [TcpEffect.matches_peer_eq, TcpEffect.matches_peer_early_eq]
  cases row.incarnation.state <;> simp [hb] <;> (repeat' split) <;> simp

/-- Slot `j` of the table `t` answers `m` for a segment from `net` with
ports `sp`/`dp`: empty and `No`, or a row whose `matches_peer` is `m`. -/
def Answers (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (j : Usize) (m : Match) : Prop :=
  (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok none ∧ m = .No) ∨
  ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∧
    matches_peer r net sp dp = ok m

variable {mem}

theorem answers_unique {t : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {j : Usize} {m1 m2 : Match}
    (h1 : Answers mem t net sp dp j m1) (h2 : Answers mem t net sp dp j m2) : m1 = m2 := by
  rcases h1 with ⟨r1, rfl⟩ | ⟨r1, hr1, hm1⟩ <;> rcases h2 with ⟨r2, rfl⟩ | ⟨r2, hr2, hm2⟩
  · rfl
  · rw [r1] at hr2; cases Result.ok_injective hr2
  · rw [r2] at hr1; cases Result.ok_injective hr1
  · rw [hr1] at hr2
    obtain rfl := Option.some.inj (Result.ok_injective hr2)
    rw [hm1] at hm2
    exact Result.ok_injective hm2

/-- A slot holding a row answers what `matches_peer` answers for that row. -/
theorem answers_row {t : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {j : Usize} {m : Match} {r : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r))
    (h : Answers mem t net sp dp j m) : matches_peer r net sp dp = ok m := by
  rcases h with ⟨empty, -⟩ | ⟨r', slot', matched⟩
  · rw [slot] at empty; cases Result.ok_injective empty
  · rw [slot] at slot'
    obtain rfl := Option.some.inj (Result.ok_injective slot')
    exact matched

/-- The row in slot `j` is bound to no address: a listener there takes segments to every one. -/
def Unbound (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw) (j : Usize) : Prop :=
  ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∧ r.bound = .Any

/-- Listener `i` comes before listener `j`: one bound to the segment's address before one bound to
none (`W`), and of two alike the lower. -/
def Before (W : Usize → Prop) (i j : Usize) : Prop :=
  (¬ W i ∧ W j) ∨ ((W i ↔ W j) ∧ i.val < j.val)

/-- What the walk over `count` slots picks, given what each slot answers
(`A j m`) and which are bound to no address (`W j`): the first `Connection`;
else, with no `Connection` anywhere, the `Listener` that comes before every
other; else none, every slot answering `No`. -/
inductive Picks (A : Usize → Match → Prop) (W : Usize → Prop) (count : Usize) : Option Usize → Prop
  | connection {i : Usize} (lt : i.val < count.val) (answers : A i .Connection)
      (before : ∀ j : Usize, j.val < i.val → A j .Listener ∨ A j .No) :
      Picks A W count (some i)
  | listener {i : Usize} (lt : i.val < count.val) (answers : A i .Listener)
      (others : ∀ j : Usize, j.val < count.val → A j .Listener ∨ A j .No)
      (first : ∀ j : Usize, j.val < count.val → A j .Listener → j ≠ i → Before W i j) :
      Picks A W count (some i)
  | none (all : ∀ j : Usize, j.val < count.val → A j .No) : Picks A W count none

/-- What a slot answers to a walk that looks for listeners only: a connection is nothing to it. -/
def ListenerOnly (A : Usize → Match → Prop) (j : Usize) : Match → Prop
  | .Connection => False
  | .Listener => A j .Listener
  | .No => A j .No ∨ A j .Connection

/-- What the slots answer to a walk of either mode. -/
def Heard (listeners : Bool) (A : Usize → Match → Prop) : Usize → Match → Prop :=
  if listeners then ListenerOnly A else A

private theorem heard_unique (listeners : Bool) {t : Rw} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} (j : Usize) (m1 m2 : Match) (h1 : Heard listeners (Answers mem t net sp dp) j m1)
    (h2 : Heard listeners (Answers mem t net sp dp) j m2) : m1 = m2 := by
  cases listeners with
  | false => exact answers_unique h1 h2
  | true =>
    have apart : ∀ m, m ≠ .Listener → Answers mem t net sp dp j .Listener →
        Answers mem t net sp dp j m → False := fun m ne a b => ne (answers_unique b a)
    cases m1 <;> cases m2 <;>
      simp only [Heard, ListenerOnly, ↓reduceIte, reduceCtorEq] at h1 h2 ⊢
    · exact h2.elim (apart _ nofun h1) (apart _ nofun h1)
    · exact h1.elim (apart _ nofun h2) (apart _ nofun h2)

/-- The slots pick one answer. -/
private theorem Picks.unique {A : Usize → Match → Prop} {W : Usize → Prop} {count : Usize}
    (one : ∀ j m1 m2, A j m1 → A j m2 → m1 = m2) {r1 r2 : Option Usize}
    (p1 : Picks A W count r1) (p2 : Picks A W count r2) : r1 = r2 := by
  have passed : ∀ {j : Usize}, A j .Connection → A j .Listener ∨ A j .No → False := by
    intro j here other
    rcases other with a | a <;> cases one j _ _ here a
  cases p1 with
  | @connection i lt here before =>
    cases p2 with
    | @connection k lt' here' before' =>
      rcases Nat.lt_trichotomy i.val k.val with h | h | h
      · exact (passed here (before' i h)).elim
      · rw [UScalar.eq_of_val_eq h]
      · exact (passed here' (before k h)).elim
    | listener _ _ others _ => exact (passed here (others i lt)).elim
    | none all => exact (passed here (.inr (all i lt))).elim
  | @listener i lt here others first =>
    cases p2 with
    | connection lt' here' _ => exact (passed here' (others _ lt')).elim
    | @listener k lt' here' _ first' =>
      by_cases same : k = i
      · rw [same]
      · have a := first k lt' here' same
        have b := first' i lt here (Ne.symm same)
        unfold Before at a b
        exfalso
        rcases a with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases b with ⟨z, w⟩ | ⟨z, w⟩
        · exact x w
        · exact x (z.mp y)
        · exact z (x.mp w)
        · omega
    | none all => cases one _ _ _ here (all i lt)
  | none all =>
    cases p2 with
    | connection lt' here' _ => cases one _ _ _ here' (all _ lt')
    | listener lt' here' _ _ => cases one _ _ _ here' (all _ lt')
    | none _ => rfl

/-- `x` is the first slot below `at_` with `P`, or `count` when there is none. -/
private def Lowest (P : Usize → Prop) (count at_ x : Usize) : Prop :=
  (x = count ∧ ∀ j : Usize, j.val < at_.val → ¬ P j) ∨
    (x.val < at_.val ∧ P x ∧ ∀ j : Usize, j.val < x.val → ¬ P j)

private theorem below_next {P : Usize → Prop} {at_ next : Usize}
    (pre : ∀ j : Usize, j.val < at_.val → P j) (here : P at_) (succ : next.val = at_.val + 1) :
    ∀ j : Usize, j.val < next.val → P j := by
  intro j hj
  by_cases lt : j.val < at_.val
  · exact pre j lt
  · obtain rfl : j = at_ := UScalar.eq_of_val_eq (by omega)
    exact here

private theorem Lowest.pass {P : Usize → Prop} {count at_ next x : Usize} (low : Lowest P count at_ x)
    (here : ¬ P at_) (succ : next.val = at_.val + 1) : Lowest P count next x := by
  rcases low with ⟨same, no⟩ | ⟨lt, holds, no⟩
  · exact .inl ⟨same, below_next no here succ⟩
  · exact .inr ⟨by omega, holds, no⟩

private theorem Lowest.see {P : Usize → Prop} {count at_ next x : Usize} (low : Lowest P count at_ x)
    (here : P at_) (below : at_.val < count.val) (succ : next.val = at_.val + 1) :
    Lowest P count next (TcpEffect.firstSeen count x at_) := by
  unfold TcpEffect.firstSeen
  rcases low with ⟨same, no⟩ | ⟨lt, holds, no⟩
  · rw [ite_eq_left same]; exact .inr ⟨by omega, here, no⟩
  · rw [ite_eq_right (fun same => by rw [same] at lt; omega)]; exact .inr ⟨by omega, holds, no⟩

/-- The search before slot `at_`: every slot passed answered `Listener` or `No`, and `bound` and
`unbound` are the first listeners of their kind. -/
private structure Scan (A : Usize → Match → Prop) (W : Usize → Prop)
    (count at_ bound unbound : Usize) : Prop where
  passed : ∀ j : Usize, j.val < at_.val → A j .Listener ∨ A j .No
  bound : Lowest (fun j => A j .Listener ∧ ¬ W j) count at_ bound
  unbound : Lowest (fun j => A j .Listener ∧ W j) count at_ unbound

/-- At the last slot the listeners kept are what the slots pick. -/
private theorem Scan.picks {A : Usize → Match → Prop} {W : Usize → Prop}
    {count at_ bound unbound : Usize} (scan : Scan A W count at_ bound unbound)
    (done : at_.val = count.val) :
    Picks A W count
      (if bound < count then some bound else if unbound < count then some unbound else none) := by
  obtain ⟨passed, low, lowAny⟩ := scan
  rw [done] at passed
  rcases low with ⟨rfl, noBound⟩ | ⟨lt, ⟨here, isBound⟩, least⟩
  · rw [ite_eq_right (show ¬ bound < bound from fun h => Nat.lt_irrefl _ h)]
    rw [done] at noBound
    have wild : ∀ j : Usize, j.val < bound.val → A j .Listener → W j :=
      fun j below answer => Classical.byContradiction fun no => noBound j below ⟨answer, no⟩
    rcases lowAny with ⟨rfl, noAny⟩ | ⟨lt, ⟨here, isAny⟩, least⟩
    · rw [ite_eq_right (show ¬ unbound < unbound from fun h => Nat.lt_irrefl _ h)]
      rw [done] at noAny
      exact .none fun j below => (passed j below).resolve_left
        fun answer => noAny j below ⟨answer, wild j below answer⟩
    · have ltCount : unbound.val < bound.val := by omega
      rw [ite_eq_left (show unbound < bound from ltCount)]
      refine .listener ltCount here passed fun j below answer other => .inr ⟨?_, ?_⟩
      · exact iff_of_true isAny (wild j below answer)
      · by_contra notLess
        exact least j (Nat.lt_of_le_of_ne (by omega) fun e => other (UScalar.eq_of_val_eq e))
          ⟨answer, wild j below answer⟩
  · have ltCount : bound.val < count.val := by omega
    rw [ite_eq_left (show bound < count from ltCount)]
    refine .listener ltCount here passed fun j below answer other => ?_
    by_cases any : W j
    · exact .inl ⟨isBound, any⟩
    · refine .inr ⟨iff_of_false isBound any, ?_⟩
      by_contra notLess
      exact least j (Nat.lt_of_le_of_ne (by omega) fun e => other (UScalar.eq_of_val_eq e))
        ⟨answer, any⟩

/-- One round over a slot that answers: a connection ends the walk, anything else leads to the
next slot with the listeners seen so far. -/
private theorem scan_round (listeners : Bool) (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count at_ next bound unbound : Usize} {m : Match} (below : at_.val < count.val)
    (advance : at_ + 1#usize = ok next) (succ : next.val = at_.val + 1)
    (scan : Scan (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count at_ bound unbound)
    (here : Answers mem t net sp dp at_ m) :
    (Heard listeners (Answers mem t net sp dp) at_ .Connection ∧
      Tcp.find_for_with_loop listeners mem t net sp dp count bound unbound at_ = ok (some at_)) ∨
    ∃ bound' unbound',
      Scan (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count next bound' unbound' ∧
      Tcp.find_for_with_loop listeners mem t net sp dp count bound unbound at_ =
        Tcp.find_for_with_loop listeners mem t net sp dp count bound' unbound' next := by
  have one := heard_unique (mem := mem) listeners (t := t) (net := net) (sp := sp) (dp := dp)
  obtain ⟨passed, low, lowAny⟩ := scan
  -- A slot that answers `No` changes neither listener.
  have pass : Heard listeners (Answers mem t net sp dp) at_ .No →
      Scan (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count next bound unbound := by
    intro no
    have not : ¬ Heard listeners (Answers mem t net sp dp) at_ .Listener := fun yes => by cases one _ _ _ no yes
    exact ⟨below_next passed (.inr no) succ, low.pass (fun h => not h.1) succ,
      lowAny.pass (fun h => not h.1) succ⟩
  have round := TcpEffect.Tcp.find_for_loop_round mem listeners t net sp dp (bound := bound) (unbound := unbound)
    below advance
  have no : Answers mem t net sp dp at_ .No → Heard listeners (Answers mem t net sp dp) at_ .No := by
    intro h; cases listeners <;> simp only [Heard, ListenerOnly, Bool.false_eq_true, ↓reduceIte, h, true_or]
  rcases here with ⟨empty, rfl⟩ | ⟨row, read, matched⟩
  · refine .inr ⟨bound, unbound, pass (no (.inl ⟨empty, rfl⟩)), ?_⟩
    rw [round, empty, bind_ok]
  · have here : Answers mem t net sp dp at_ m := .inr ⟨row, read, matched⟩
    rw [read, bind_ok] at round
    simp only [matched, bind_ok] at round
    cases m with
    | No => exact .inr ⟨bound, unbound, pass (no here), round⟩
    | Connection =>
      cases listeners with
      | false => exact .inl ⟨here, round⟩
      | true => exact .inr ⟨bound, unbound, pass (.inr here), round⟩
    | Listener =>
      have listens : Heard listeners (Answers mem t net sp dp) at_ .Listener := by cases listeners <;> exact here
      have rowBound : Unbound mem t at_ ↔ row.bound = .Any := by
        refine ⟨fun ⟨r, read', any⟩ => ?_, fun any => ⟨row, read, any⟩⟩
        rw [read] at read'
        obtain rfl := Option.some.inj (Result.ok_injective read')
        exact any
      have passed' := below_next passed (.inl listens) succ
      right
      cases anyRow : row.bound with
      | Any =>
        have wild := rowBound.mpr anyRow
        rw [anyRow] at round
        exact ⟨_, _, ⟨passed', low.pass (fun h => h.2 wild) succ, lowAny.see ⟨listens, wild⟩ below succ⟩, round⟩
      | V4 _ | V6 _ =>
        have fixed : ¬ Unbound mem t at_ := fun h => by rw [rowBound.mp h] at anyRow; cases anyRow
        rw [anyRow] at round
        exact ⟨_, _, ⟨passed', low.see ⟨listens, fixed⟩ below succ, lowAny.pass (fun h => fixed h.2) succ⟩, round⟩

/-- A slot the walk has not passed yet answers, whenever the slots pick something. -/
private theorem picks_answers {listeners : Bool} {t : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {W : Usize → Prop} {count at_ : Usize} {res : Option Usize}
    (p : Picks (Heard listeners (Answers mem t net sp dp)) W count res) (below : at_.val < count.val)
    (passed : ∀ j : Usize, j.val < at_.val → Heard listeners (Answers mem t net sp dp) j .Listener ∨
      Heard listeners (Answers mem t net sp dp) j .No) :
    ∃ m, Answers mem t net sp dp at_ m := by
  have raw : ∀ {j m}, Heard listeners (Answers mem t net sp dp) j m → ∃ m', Answers mem t net sp dp j m' := by
    intro j m h
    cases listeners with
    | false => exact ⟨m, h⟩
    | true =>
      cases m with
      | Connection => exact h.elim
      | Listener => exact ⟨_, h⟩
      | No => exact h.elim (fun a => ⟨_, a⟩) (fun a => ⟨_, a⟩)
  cases p with
  | @connection i lt here before =>
    rcases Nat.lt_trichotomy at_.val i.val with h | h | h
    · exact (before at_ h).elim raw raw
    · rw [UScalar.eq_of_val_eq h]; exact raw here
    · rcases passed i h with a | a <;>
        cases heard_unique listeners _ _ _ here a
  | listener _ _ others _ => exact (others at_ below).elim raw raw
  | none all => exact raw (all at_ below)

/-- The walk from `at_` answers `res` exactly when the slots pick `res`. -/
private theorem scan_iff (listeners : Bool) (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (count : Usize) (res : Option Usize) :
    ∀ (fuel : Nat) (at_ bound unbound : Usize), count.val - at_.val ≤ fuel → at_.val ≤ count.val →
      Scan (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count at_ bound unbound →
      (Tcp.find_for_with_loop listeners mem t net sp dp count bound unbound at_ = ok res ↔
        Picks (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count res) := by
  have one := heard_unique (mem := mem) listeners (t := t) (net := net) (sp := sp) (dp := dp)
  intro fuel
  induction fuel with
  | zero => intro at_ bound unbound fuelLeft inside scan; exact done one (by omega) scan
  | succ fuel ih =>
    intro at_ bound unbound fuelLeft inside scan
    by_cases below : at_.val < count.val
    · obtain ⟨next, advance, succ⟩ := Loop.loopIndex_next at_ count below
      have step : (∃ m, Answers mem t net sp dp at_ m) →
          (Tcp.find_for_with_loop listeners mem t net sp dp count bound unbound at_ = ok res ↔
            Picks (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count res) := by
        rintro ⟨m, here⟩
        rcases scan_round listeners t net sp dp below advance succ scan here with
          ⟨connected, stops⟩ | ⟨bound', unbound', scan', goesOn⟩
        · have picked := Picks.connection (W := Unbound mem t) below connected scan.passed
          rw [stops]
          exact ⟨fun h => by cases Result.ok_injective h; exact picked,
            fun p => congrArg ok (picked.unique one p)⟩
        · rw [goesOn]
          exact ih next bound' unbound' (by omega) (by omega) scan'
      constructor
      · intro run
        refine (step ?_).mp run
        rw [TcpEffect.Tcp.find_for_loop_round mem listeners t net sp dp below advance] at run
        obtain ⟨found, read, run⟩ := Library.bind_ok_inv run
        cases found with
        | none => exact ⟨_, .inl ⟨read, rfl⟩⟩
        | some row =>
          obtain ⟨kind, matched, _⟩ := Library.bind_ok_inv run
          exact ⟨kind, .inr ⟨row, read, matched⟩⟩
      · intro p
        exact (step (picks_answers p below scan.passed)).mpr p
    · exact done one (by omega) scan
where
  done {at_ bound unbound : Usize}
      (one : ∀ j m1 m2, Heard listeners (Answers mem t net sp dp) j m1 → Heard listeners (Answers mem t net sp dp) j m2 → m1 = m2)
      (last : at_.val = count.val)
      (scan : Scan (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count at_ bound unbound) :
      Tcp.find_for_with_loop listeners mem t net sp dp count bound unbound at_ = ok res ↔
        Picks (Heard listeners (Answers mem t net sp dp)) (Unbound mem t) count res := by
    have picked := scan.picks last
    rw [TcpEffect.Tcp.find_for_loop_end mem listeners t net sp dp (fun h => by
      have : at_.val < count.val := h; omega)]
    exact ⟨fun h => by cases Result.ok_injective h; exact picked,
      fun p => congrArg ok (picked.unique one p)⟩

private theorem scan_start (A : Usize → Match → Prop) (W : Usize → Prop) (count : Usize) :
    Scan A W count 0#usize count count :=
  ⟨fun j h => by simp at h, .inl ⟨rfl, fun j h => by simp at h⟩, .inl ⟨rfl, fun j h => by simp at h⟩⟩

private theorem find_for_with_effect (listeners : Bool) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (res : Option Usize) :
    Tcp.find_for_with listeners mem s net sp dp = ok res ↔
      ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
        Picks (Heard listeners (Answers mem s.rows net sp dp)) (Unbound mem s.rows) count res := by
  have start := fun (count : Usize) =>
    scan_iff (mem := mem) listeners s.rows net sp dp count res count.val 0#usize count count (by simp) (by simp)
      (scan_start _ _ count)
  unfold Tcp.find_for_with
  constructor
  · intro run
    obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
    exact ⟨count, counted, (start count).mp run⟩
  · rintro ⟨count, counted, p⟩
    rw [counted, bind_ok]
    exact (start count).mpr p

/-- `find_for` answers `res` exactly when, over the host's row count, the
slots pick `res`. -/
theorem find_for_effect (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (res : Option Usize) :
    Tcp.find_for mem s net sp dp = ok res ↔
      ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
        Picks (Answers mem s.rows net sp dp) (Unbound mem s.rows) count res :=
  find_for_with_effect false s net sp dp res

/-- The listener-only walk answers `res` exactly when the slots pick `res` with
every connection passed by. -/
theorem find_for_listener_effect (host : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (res : Option Usize) :
    Tcp.find_for_with true mem host net sp dp = ok res ↔
      ∃ count, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count ∧
        Picks (ListenerOnly (Answers mem host.rows net sp dp)) (Unbound mem host.rows) count res :=
  find_for_with_effect true host net sp dp res

/-! ## Congruence: hosts whose rows read alike pick alike -/

/-- Tables whose rows all read the same answer alike. -/
theorem answers_of_rows {t1 t2 : Rw} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hrow : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j)
    (j : Usize) (m : Match) (h : Answers mem t1 net sp dp j m) : Answers mem t2 net sp dp j m := by
  unfold Answers; rw [hrow]; exact h

/-- Hosts with the same row table answer the same. -/
theorem find_for_of_rows {s s' : Tcp M Bf Rn Rw Ow} (sameRows : s'.rows = s.rows)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for mem s' net sp dp = Tcp.find_for mem s net sp dp := by
  simp only [TcpEffect.Tcp.find_for_eq]
  rw [sameRows]

/-- What `find_for` answered on `s` it answers on a host with the same row table. -/
theorem find_for_same {s s' : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {r : Result (Option Usize)} (find : Tcp.find_for mem s net sp dp = r)
    (sameRows : s'.rows = s.rows) : Tcp.find_for mem s' net sp dp = r :=
  (find_for_of_rows sameRows net sp dp).trans find

/-- Hosts with the same row table answer the same, for the listener-only scan too. -/
theorem find_for_with_of_rows {s s' : Tcp M Bf Rn Rw Ow} (sameRows : s'.rows = s.rows)
    (first : Bool) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for_with first mem s' net sp dp = Tcp.find_for_with first mem s net sp dp := by
  unfold Tcp.find_for_with
  rw [sameRows]

/-- Where the row count fails, two hosts whose counts agree fail alike. -/
theorem find_for_with_of_count_fails {s s' : Tcp M Bf Rn Rw Ow}
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (fails : ∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ≠ ok n)
    (first : Bool) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    Tcp.find_for_with first mem s' net sp dp = Tcp.find_for_with first mem s net sp dp := by
  unfold Tcp.find_for_with
  rw [sameCount]
  cases counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows with
  | ret n => exact absurd counted (fails n)
  | vis e k =>
    simp only [bind_vis]
    cases e
    congr 1
    funext x
    cases x
  | div => simp

/-- Tables whose rows all read the same have the same rows bound to no address. -/
theorem unbound_of_rows {t1 t2 : Rw}
    (hrow : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t2 j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t1 j) :
    Unbound mem t2 = Unbound mem t1 := by
  funext j; unfold Unbound; rw [hrow]

/-- Two tables with the same count whose rows all read the same give the same
walk, in either mode. -/
theorem find_for_with_congr_rows (listeners : Bool) {s1 s2 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hrow : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    {res : Option Usize} (h : Tcp.find_for_with listeners mem s1 net sp dp = ok res) :
    Tcp.find_for_with listeners mem s2 net sp dp = ok res := by
  have same : Answers mem s2.rows net sp dp = Answers mem s1.rows net sp dp := by
    funext j m; unfold Answers; rw [hrow]
  obtain ⟨count, counted, p⟩ := (find_for_with_effect listeners s1 net sp dp res).mp h
  refine (find_for_with_effect listeners s2 net sp dp res).mpr ⟨count, hcount.trans counted, ?_⟩
  rw [same, unbound_of_rows hrow]
  exact p

/-- Two tables with the same count whose rows all read the same give the same
`find_for`. -/
theorem find_for_congr_rows {s1 s2 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (hcount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (hrow : ∀ j : Usize, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    {res : Option Usize} (h : Tcp.find_for mem s1 net sp dp = ok res) :
    Tcp.find_for mem s2 net sp dp = ok res :=
  find_for_with_congr_rows false hcount hrow h

/-- When every slot below the row count answers, the walk answers, in either mode. -/
private theorem find_for_with_ok (listeners : Bool)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (every : ∀ j : Usize, j.val < count.val → ∃ m, Answers mem s.rows net sp dp j m) :
    ∃ res, Tcp.find_for_with listeners mem s net sp dp = ok res := by
  have walk : ∀ (fuel : Nat) (at_ bound unbound : Usize), count.val - at_.val ≤ fuel →
      Scan (Heard listeners (Answers mem s.rows net sp dp)) (Unbound mem s.rows) count at_ bound unbound →
      ∃ res, Tcp.find_for_with_loop listeners mem s.rows net sp dp count bound unbound at_ = ok res := by
    intro fuel
    induction fuel with
    | zero =>
      intro at_ bound unbound fuelLeft _
      exact ⟨_, TcpEffect.Tcp.find_for_loop_end mem listeners s.rows net sp dp (fun h => by
        have : at_.val < count.val := h; omega)⟩
    | succ fuel ih =>
      intro at_ bound unbound fuelLeft scan
      by_cases below : at_.val < count.val
      · obtain ⟨next, advance, succ⟩ := Loop.loopIndex_next at_ count below
        obtain ⟨m, here⟩ := every at_ below
        rcases scan_round listeners s.rows net sp dp below advance succ scan here with
          ⟨_, stops⟩ | ⟨bound', unbound', scan', goesOn⟩
        · exact ⟨_, stops⟩
        · rw [goesOn]; exact ih next bound' unbound' (by omega) scan'
      · exact ⟨_, TcpEffect.Tcp.find_for_loop_end mem listeners s.rows net sp dp below⟩
  unfold Tcp.find_for_with
  rw [hc, bind_ok]
  exact walk count.val 0#usize count count (by simp) (scan_start _ _ count)

/-- When every slot below the row count answers, `find_for` answers. -/
theorem find_for_ok_of_answers
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (every : ∀ j : Usize, j.val < count.val → ∃ m, Answers mem s.rows net sp dp j m) :
    ∃ res, Tcp.find_for mem s net sp dp = ok res :=
  find_for_with_ok false s net sp dp hc every

private theorem row_answer_exists
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rows : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (i : Usize) :
    ∃ kind, Answers mem rows net sp dp i kind := by
  obtain ⟨row, _, read, _⟩ := laws.1 rows i
  cases row with
  | none => exact ⟨.No, .inl ⟨read, rfl⟩⟩
  | some row =>
    obtain ⟨kind, matched⟩ := matches_peer_ok row net sp dp
    exact ⟨kind, .inr ⟨row, read, matched⟩⟩

/-- Listener-only lookup answers using the same lawful row reads as full lookup. -/
theorem find_for_listener_ok
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (host : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows = ok count) :
    ∃ result, Tcp.find_for_with true mem host net sp dp = ok result :=
  find_for_with_ok true host net sp dp counted
    (fun i _ => row_answer_exists (mem := mem) laws host.rows net sp dp i)

/-- Over lawful rows `find_for` always answers. -/
theorem find_for_ok
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    {count : Usize}
    (hc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ res, Tcp.find_for mem s net sp dp = ok res := by
  exact find_for_ok_of_answers s net sp dp hc (fun i _ => row_answer_exists (mem := mem) hRows s.rows net sp dp i)

end TcpLayerFindFor
