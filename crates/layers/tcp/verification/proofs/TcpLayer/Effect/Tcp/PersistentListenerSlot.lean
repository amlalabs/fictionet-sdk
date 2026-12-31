import FictionetLayerTcp.Groups.bound_to_peer
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerTcp.Groups.Tcp_persistent_listener_slot_loop

/-! # `Tcp::persistent_listener_slot`, the one place proofs read it

`persistent_listener_slot` answers, for a segment arriving on `network`, a row
that still holds `destination_port` from its passive OPEN (`SlotHit`): its
`listener_port` is that port, it is not released (`orphaned`) and not CLOSED,
and its bound local address covers the segment's destination
(`bound_to_peer`). A row in TIME-WAIT holds its port. Of several it answers the
first that is bound to the address (`SlotBound`), else the first that is bound
to none (`SlotUnbound`). With no such row it answers `none`.

The search is `persistent_listener_slot_loop` from row 0. Until a row bound to
none is seen it goes on over the rows that do not hold the port (`SlotSkip`);
after that, over all that are not bound to the address (`SlotPassed`). Both
walks are read through `Loop.loopSearch_iff`. `persistent_listener_slot_effect`
states a run as `PersistentListenerSlotRun`. It is the only proof that unfolds
`Tcp.persistent_listener_slot` or its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

section

/-! The rows are read as a function from a place to its row. -/

variable (rowAt : Usize → Result (Option (conn.Conn Bf Rn)))
  (network : fictionet_proto_tcp.segment.Network) (port : U16)

/-- A row that does not hold the port: no row, a row without a passive port, a
row holding another port, a released row, a CLOSED row, or a row whose bound
address does not cover the destination. -/
inductive SlotSkip (i : Usize) : Prop
  | empty (read : rowAt i = ok none)
  | noPort {row : conn.Conn Bf Rn} (read : rowAt i = ok (some row))
      (listener : row.listener_port = none)
  | otherPort {row : conn.Conn Bf Rn} {held : U16} (read : rowAt i = ok (some row))
      (listener : row.listener_port = some held) (other : held ≠ port)
  | released {row : conn.Conn Bf Rn} (read : rowAt i = ok (some row))
      (listener : row.listener_port = some port) (orphaned : row.orphaned = true)
  | closed {row : conn.Conn Bf Rn} (read : rowAt i = ok (some row))
      (listener : row.listener_port = some port) (kept : row.orphaned = false)
      (state : row.incarnation.state = .Closed)
  | unbound {row : conn.Conn Bf Rn} (read : rowAt i = ok (some row))
      (listener : row.listener_port = some port) (kept : row.orphaned = false)
      (state : row.incarnation.state ≠ .Closed)
      (bound : bound_to_peer row.bound network = ok false)

/-- Row `i` is `row` and holds the port: it is kept, is not CLOSED and covers the destination. -/
structure SlotHit (i : Usize) (row : conn.Conn Bf Rn) : Prop where
  read : rowAt i = ok (some row)
  listener : row.listener_port = some port
  kept : row.orphaned = false
  state : row.incarnation.state ≠ .Closed
  bound : bound_to_peer row.bound network = ok true

/-- Row `i` holds the port at the segment's address, and is the answer. -/
inductive SlotBound (i : Usize) : Option Usize → Prop
  | holds {row : conn.Conn Bf Rn} (hit : SlotHit rowAt network port i row) (address : row.bound ≠ .Any) :
      SlotBound i (some i)

/-- Row `i` holds the port and is bound to no address. -/
def SlotUnbound (i : Usize) : Prop :=
  ∃ row : conn.Conn Bf Rn, SlotHit rowAt network port i row ∧ row.bound = .Any

/-- A row that is not the answer once one bound to none was seen. -/
def SlotPassed (i : Usize) : Prop :=
  SlotSkip rowAt network port i ∨ SlotUnbound rowAt network port i

/-- The first row that holds the port, and what the search answers from there: this row when it is
bound to the address, or when it is bound to none and no later row is bound to the address. -/
inductive SlotFirst (n i : Usize) (out : Option Usize) : Prop
  | bound (found : SlotBound rowAt network port i out)
  | unbound {next : Usize} (hit : SlotUnbound rowAt network port i) (inc : i + 1#usize = ok next)
      (rest : Loop.LoopFirst n (SlotPassed rowAt network port) (SlotBound rowAt network port)
        (some i) next out)

end

/-- A run of `Tcp::persistent_listener_slot`: the row count it read, and the
search over the rows below it from row 0. -/
inductive PersistentListenerSlotRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (port : U16) : Option Usize → Prop
  | scan {n : Usize} {out : Option Usize}
      (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
      (search : Loop.LoopFirst n
        (SlotSkip (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port)
        (SlotFirst (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port n)
        none 0#usize out) :
      PersistentListenerSlotRun mem s network port out

variable (mem : memory.Memory M Bf Rn Rw Ow) (rows : Rw)
  (network : fictionet_proto_tcp.segment.Network) (port : U16)

local notation "rowOf" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows

/-- One iteration of the loop. -/
private theorem loop_round {n seen i next : Usize} {out : Option Usize} (below : i < n)
    (inc : i + 1#usize = ok next) :
    Tcp.persistent_listener_slot_loop mem rows network port n seen i = ok out ↔
      (SlotSkip rowOf network port i ∧
        Tcp.persistent_listener_slot_loop mem rows network port n seen next = ok out) ∨
      SlotBound rowOf network port i out ∨
      (SlotUnbound rowOf network port i ∧
        Tcp.persistent_listener_slot_loop mem rows network port n (if seen = n then i else seen) next =
          ok out) := by
  rw [Tcp.persistent_listener_slot_loop.eq_def]
  simp only [below, ↓reduceIte]
  constructor
  · intro run
    obtain ⟨o, read, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => exact .inl ⟨.empty read, by simpa only [inc, bind_ok] using run⟩
    | some row =>
      simp only at run
      cases listener : row.listener_port with
      | none => exact .inl ⟨.noPort read listener, by simpa only [listener, inc, bind_ok] using run⟩
      | some held =>
        simp only [listener] at run
        by_cases same : held = port
        · subst same
          simp only [↓reduceIte] at run
          cases kept : row.orphaned with
          | true =>
            exact .inl ⟨.released read listener kept, by simpa only [kept, ↓reduceIte, inc, bind_ok] using run⟩
          | false =>
            simp only [kept, Bool.false_eq_true, ↓reduceIte] at run
            by_cases state : row.incarnation.state = .Closed
            · exact .inl ⟨.closed read listener kept state,
                by simpa only [state, bind_ok, ↓reduceIte, inc] using run⟩
            · split at run
              next closed => exact absurd closed state
              all_goals
                simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
                obtain ⟨b, bound, run⟩ := Library.bind_ok_inv run
                cases b with
                | false => exact .inl ⟨.unbound read listener kept state bound, by simpa [inc] using run⟩
                | true =>
                  have hit : SlotHit rowOf network held i row := ⟨read, listener, kept, state, bound⟩
                  cases address : row.bound with
                  | Any =>
                    refine .inr (.inr ⟨⟨row, hit, address⟩, ?_⟩)
                    simp only [address, ↓reduceIte, bind_ok] at run
                    split at run <;> simp_all
                  | _ =>
                    simp only [address, ↓reduceIte, bind_ok, Bool.false_eq_true] at run
                    cases Library.ok_inj run
                    exact .inr (.inl (.holds hit (by rw [address]; nofun)))
        · exact .inl ⟨.otherPort read listener same, by simpa only [same, ↓reduceIte, inc, bind_ok] using run⟩
  · rintro (⟨skip, rest⟩ | found | ⟨⟨row, hit, address⟩, rest⟩)
    · cases skip with
      | empty read => simpa only [read, bind_ok, inc] using rest
      | noPort read listener => simpa only [read, bind_ok, listener, inc] using rest
      | otherPort read listener other => simpa only [read, bind_ok, listener, other, ↓reduceIte, inc] using rest
      | released read listener kept => simpa only [read, bind_ok, listener, ↓reduceIte, kept, inc] using rest
      | closed read listener kept state =>
        simpa only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true, state, inc] using rest
      | unbound read listener kept state bound =>
        simp only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true]
        split
        next st => exact absurd st state
        all_goals simpa only [bind_ok, Bool.false_eq_true, ↓reduceIte, bound, inc] using rest
    · obtain ⟨⟨read, listener, kept, state, bound⟩, address⟩ := found
      simp only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true]
      split
      next st => exact absurd st state
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bound]
        split
        next any => exact absurd any address
        all_goals simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨read, listener, kept, state, bound⟩ := hit
      rw [address] at bound
      simp only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true]
      split
      next st => exact absurd st state
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bound, address, inc]
        split at rest <;> simp [*]

/-- The walk after row `first`, bound to none, was seen. -/
private theorem loop_seen_iff {n first : Usize} (seen : first < n) (start : Usize) (out : Option Usize) :
    Tcp.persistent_listener_slot_loop mem rows network port n first start = ok out ↔
      Loop.LoopFirst n (SlotPassed rowOf network port) (SlotBound rowOf network port)
        (some first) start out := by
  have apart : first ≠ n := fun same => by subst same; exact absurd seen (lt_irrefl _)
  refine Loop.loopSearch_iff (Tcp.persistent_listener_slot_loop mem rows network port n first) n
    (SlotPassed rowOf network port) (SlotBound rowOf network port) (some first) ?_ ?_ start out
  · intro i result past
    rw [Tcp.persistent_listener_slot_loop.eq_def]
    simp only [show ¬ i < n from past, seen, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro i next result below inc
    rw [loop_round mem rows network port below inc, ite_eq_right apart, SlotPassed]
    tauto

/-- The walk while no row bound to none was seen. -/
private theorem loop_iff {n : Usize} (start : Usize) (out : Option Usize) :
    Tcp.persistent_listener_slot_loop mem rows network port n n start = ok out ↔
      Loop.LoopFirst n (SlotSkip rowOf network port) (SlotFirst rowOf network port n) none start out := by
  refine Loop.loopSearch_iff (Tcp.persistent_listener_slot_loop mem rows network port n n) n
    (SlotSkip rowOf network port) (SlotFirst rowOf network port n) none ?_ ?_ start out
  · intro i result past
    rw [Tcp.persistent_listener_slot_loop.eq_def]
    simp only [show ¬ i < n from past, lt_irrefl, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro i next result below inc
    rw [loop_round mem rows network port below inc, ite_eq_left rfl, loop_seen_iff mem rows network port below]
    constructor
    · rintro (skip | found | ⟨hit, rest⟩)
      · exact .inr skip
      · exact .inl (.bound found)
      · exact .inl (.unbound hit inc rest)
    · rintro (first | skip)
      · cases first with
        | bound found => exact .inr (.inl found)
        | unbound hit inc' rest =>
          cases Library.ok_inj (inc.symm.trans inc')
          exact .inr (.inr ⟨hit, rest⟩)
      · exact .inl skip

/-- The effect lemma of `Tcp::persistent_listener_slot`. -/
theorem persistent_listener_slot_effect (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (port : U16) (out : Option Usize) :
    Tcp.persistent_listener_slot mem s network port = ok out ↔
      PersistentListenerSlotRun mem s network port out := by
  unfold Tcp.persistent_listener_slot
  constructor
  · intro run
    obtain ⟨n, count, run⟩ := Library.bind_ok_inv run
    exact .scan count ((loop_iff mem s.rows network port 0#usize out).mp run)
  · rintro ⟨count, search⟩
    rw [count, bind_ok]
    exact (loop_iff mem s.rows network port 0#usize out).mpr search

/-- Every read row is passed over, is bound to none, or is the answer. -/
private theorem slot_cases {rowAt : Usize → Result (Option (conn.Conn Bf Rn))} {i : Usize}
    {o : Option (conn.Conn Bf Rn)} (read : rowAt i = ok o) :
    SlotSkip rowAt network port i ∨ SlotUnbound rowAt network port i ∨
      ∃ out, SlotBound rowAt network port i out := by
  cases o with
  | none => exact .inl (.empty read)
  | some row =>
    cases listener : row.listener_port with
    | none => exact .inl (.noPort read listener)
    | some held =>
      by_cases other : held = port
      · subst other
        cases kept : row.orphaned with
        | true => exact .inl (.released read listener kept)
        | false =>
          by_cases state : row.incarnation.state = .Closed
          · exact .inl (.closed read listener kept state)
          · obtain ⟨covers, bound⟩ : ∃ covers, bound_to_peer row.bound network = ok covers := by
              cases row.bound <;> cases network <;> exact ⟨_, rfl⟩
            cases covers with
            | false => exact .inl (.unbound read listener kept state bound)
            | true =>
              have hit : SlotHit rowAt network held i row := ⟨read, listener, kept, state, bound⟩
              by_cases address : row.bound = .Any
              · exact .inr (.inl ⟨row, hit, address⟩)
              · exact .inr (.inr ⟨_, .holds hit address⟩)
      · exact .inl (.otherPort read listener other)

/-- The search answers on a table whose count and rows can be read. -/
theorem persistent_listener_slot_total (s : Tcp M Bf Rn Rw Ow) {n : Usize}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (rows : ∀ i, ∃ o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok o) :
    ∃ out, Tcp.persistent_listener_slot mem s network port = ok out := by
  obtain ⟨out, search⟩ := Loop.LoopFirst.exists_of_step (n := n) (dflt := none) (start := 0#usize)
    (Skip := SlotSkip (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port)
    (Hit := SlotFirst (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port n)
    fun i _ below => by
      rcases slot_cases network port (rows i).choose_spec with skip | unbound | ⟨out, bound⟩
      · exact .inl skip
      · obtain ⟨next, inc, -⟩ := Loop.loopIndex_next i n below
        obtain ⟨out, rest⟩ := Loop.LoopFirst.exists_of_step (n := n) (dflt := some i) (start := next)
          (Skip := SlotPassed (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port)
          (Hit := SlotBound (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port)
          fun j _ _ => or_assoc.mpr (slot_cases network port (rows j).choose_spec)
        exact .inr ⟨out, .unbound unbound inc rest⟩
      · exact .inr ⟨out, .bound bound⟩
  exact ⟨out, (persistent_listener_slot_effect mem s network port out).mpr (.scan count search)⟩

/-- A row passed over does not hold the port. -/
private theorem SlotSkip.not_hit {rowAt : Usize → Result (Option (conn.Conn Bf Rn))} {i : Usize}
    {row : conn.Conn Bf Rn} (skip : SlotSkip rowAt network port i) (hit : SlotHit rowAt network port i row) : False := by
  obtain ⟨read, listener, kept, state, bound⟩ := hit
  cases skip <;> simp_all

/-- A passed row that holds the port is bound to no address. -/
private theorem SlotPassed.unbound {rowAt : Usize → Result (Option (conn.Conn Bf Rn))} {i : Usize}
    {row : conn.Conn Bf Rn} (passed : SlotPassed rowAt network port i) (hit : SlotHit rowAt network port i row) :
    row.bound = .Any := by
  obtain skip | ⟨_, same, any⟩ := passed
  · exact (skip.not_hit network port hit).elim
  · cases Library.ok_inj (same.read.symm.trans hit.read)
    exact any

/-- The row the search answers holds the port, and comes before every other row that does: it is bound
to the address and the other is bound to none, or both are alike and it is the lower one. -/
theorem persistent_listener_slot_first {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    (run : Tcp.persistent_listener_slot mem s network port = ok (some i)) :
    ∃ n row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n ∧ i.val < n.val ∧
      SlotHit (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port i row ∧
      ∀ (j : Usize) other, j.val < n.val → j ≠ i →
        SlotHit (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows) network port j other →
        (row.bound ≠ .Any ∧ other.bound = .Any) ∨
          ((row.bound = .Any ↔ other.bound = .Any) ∧ i.val < j.val) := by
  obtain ⟨count, search⟩ := (persistent_listener_slot_effect mem s network port _).mp run
  cases search with
  | @hit p _ _ below early found =>
    cases found with
    | bound found =>
      obtain ⟨hit, address⟩ := found
      refine ⟨_, _, count, below, hit, fun j other _ apart held => ?_⟩
      have later : i.val < j.val := by
        by_contra lower
        exact (early j (Nat.zero_le _) (by scalar_tac)).not_hit network port held
      by_cases any : other.bound = .Any
      · exact .inl ⟨address, any⟩
      · exact .inr ⟨iff_of_false address any, later⟩
    | @unbound start first inc rest =>
      obtain ⟨row, hit, none_⟩ := first
      have next : ∀ j : Usize, ¬ j.val < p.val → j ≠ p → start.val ≤ j.val := by
        obtain ⟨_, inc', sum⟩ := Loop.loopIndex_next p _ below
        cases Library.ok_inj (inc.symm.trans inc')
        exact fun j low apart => by scalar_tac
      cases rest with
      | hit _ below' before found =>
        obtain ⟨hit', address⟩ := found
        refine ⟨_, _, count, below', hit', fun j other _ apart held => ?_⟩
        by_cases any : other.bound = .Any
        · exact .inl ⟨address, any⟩
        · refine .inr ⟨iff_of_false address any, ?_⟩
          by_contra lower
          by_cases low : j.val < p.val
          · exact (early j (Nat.zero_le _) low).not_hit network port held
          · by_cases same : j = p
            · subst same
              cases Library.ok_inj (hit.read.symm.trans held.read)
              exact any none_
            · exact any ((before j (next j low same) (by scalar_tac)).unbound network port held)
      | none all =>
        refine ⟨_, row, count, below, hit, fun j other inside apart held => ?_⟩
        have low : ¬ j.val < i.val := fun low => (early j (Nat.zero_le _) low).not_hit network port held
        exact .inr ⟨iff_of_true none_ ((all j (next j low apart) inside).unbound network port held), by scalar_tac⟩

end TcpEffect
