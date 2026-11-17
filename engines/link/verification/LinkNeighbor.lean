import LinkInitial
import Table
import Queue
import CodecMeaning.Equality

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkNeighbor

def nud : neighbor.Nud → LinkEngineSpec.Nud
  | .Incomplete => .incomplete
  | .Reachable => .reachable
  | .Stale => .stale
  | .Delay => .delay
  | .Probe => .probe

def view {B : Type} (packet : B → LinkEngineSpec.Packet6)
    (key : Array U8 16#usize) (entry : neighbor.Neighbor)
    (queued : List B) : LinkEngineSpec.Neighbor :=
  { address := LinkAddress.address key
    mac := entry.mac.map LinkInitial.mac
    isRouter := entry.is_router
    nud := nud entry.nud
    due := entry.due.val
    probes := entry.probes.val
    source := LinkAddress.address entry.source
    queue := queued.map packet
    lastUsed := entry.last_used.map (·.val)
    confirmedAt := entry.confirmed_at.val }

def rowKeys {N : Usize} (rows : fictionet_core.table.Table
    (Array U8 16#usize) neighbor.Neighbor N) : List (Array U8 16#usize) :=
  rows.rows.val.filterMap (fun row => row.map Prod.fst)

def PendingValid {B : Type} {N Q : Usize} (store : neighbor.Neighbors B N Q) : Prop :=
  ∀ i (inside : i < store.pending.val.length), ∃ packets, QueueProofs.Holds store.pending.val[i] packets

def Represents {B : Type} {N Q : Usize} (packet : B → LinkEngineSpec.Packet6)
    (store : neighbor.Neighbors B N Q) (neighbors : List LinkEngineSpec.Neighbor) : Prop :=
  PendingValid store ∧
  ∃ keys : List (Array U8 16#usize),
    QueueProofs.Holds store.order keys ∧ keys.Nodup ∧
    (rowKeys store.rows).Perm keys ∧
    List.Forall₂ (fun key n => ∃ (index : Nat) (entry : neighbor.Neighbor)
      (queued : List B) (buffer : fictionet_core.queue.Queue B Q),
      store.rows.rows.val[index]? = some (some (key, entry)) ∧
      store.pending.val[index]? = some buffer ∧
      QueueProofs.Holds buffer queued ∧ n = view packet key entry queued)
      keys neighbors

theorem new_queue_mut (B : Type) (N Q : Usize) (state : Unit) (index : Usize) :
    ∃ queue, neighbor.Neighbors.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQueue.call_mut
      (B := B) (N := N) (Q := Q) state index = ok (queue, state) ∧ QueueProofs.Holds queue [] := by
  obtain ⟨queue, create, held⟩ := QueueProofs.new_spec B Q
  exact ⟨queue, by simp [neighbor.Neighbors.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQueue.call_mut,
    create], held⟩

theorem new_queue_once (B : Type) (N Q : Usize) (state : Unit) (index : Usize) :
    ∃ queue, neighbor.Neighbors.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQueue.call_once
      (B := B) (N := N) (Q := Q) state index = ok queue ∧ QueueProofs.Holds queue [] := by
  obtain ⟨queue, call, held⟩ := new_queue_mut B N Q state index
  exact ⟨queue, by simp [neighbor.Neighbors.new.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeQueue.call_once,
    call], held⟩

theorem new_spec (B : Type) (N Q : Usize) :
    ∃ store, neighbor.Neighbors.new B N Q = ok store ∧
      store.rows.rows.val = List.replicate N.val none ∧ QueueProofs.Holds store.order [] ∧
      ∀ i (inside : i < store.pending.val.length), QueueProofs.Holds store.pending.val[i] [] := by
  obtain ⟨rows, hr, hre⟩ := TableProofs.new_spec (Array U8 16#usize) neighbor.Neighbor N
  obtain ⟨order, ho, hoe⟩ := QueueProofs.new_spec (Array U8 16#usize) N
  have arrays := core.array.from_fn.spec N
    (neighbor.Neighbors.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQueue B N Q) ()
    (fun _ _ => True) (fun _ queue => QueueProofs.Holds queue []) trivial (by
      intro i state _ _
      obtain ⟨queue, call, held⟩ := new_queue_mut B N Q state i
      simp only [call, WP.spec_ok]
      exact ⟨held, trivial⟩)
  obtain ⟨pending, hp, held⟩ := TableProofs.ok_of_spec arrays
  exact ⟨{ rows, order, pending }, by simp [neighbor.Neighbors.new, hr, ho, hp], hre, hoe, held⟩

theorem new_refines (B : Type) (N Q : Usize) (packet : B → LinkEngineSpec.Packet6) :
    ∃ store, neighbor.Neighbors.new B N Q = ok store ∧ Represents packet store [] := by
  obtain ⟨store, call, empty, order, pending⟩ := new_spec B N Q
  refine ⟨store, call, ⟨?_, ⟨[], order, by simp, ?_, by simp⟩⟩⟩
  · intro i inside
    exact ⟨[], pending i inside⟩
  · simp [rowKeys, empty]

theorem default_spec (B : Type) (N Q : Usize) :
    neighbor.Neighbors.Insts.CoreDefaultDefault.default B N Q = neighbor.Neighbors.new B N Q := rfl

theorem exact_matches (address key : Array U8 16#usize) :
    neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816.matches address key =
      ok (address.val == key.val) := by
  unfold neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816.matches
  exact CodecMeaning.byte_array_eq_value address key

theorem nud_incomplete (value : neighbor.Nud) :
    neighbor.Nud.Insts.CoreCmpPartialEqNud.eq value .Incomplete =
      ok (match value with | .Incomplete => true | _ => false) := by
  cases value <;> simp [neighbor.Nud.Insts.CoreCmpPartialEqNud.eq,
    neighbor.Nud.read_discriminant]

/-- Confirmation returns normally, preserves every table key and every
unselected row, and keeps the queue representation valid. -/
theorem confirm_total {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (keys : List (Array U8 16#usize))
    (held : QueueProofs.Holds store.order keys) (address : Array U8 16#usize)
    (now : U64) (reachable : U32) :
    ∃ next, neighbor.Neighbors.confirm store address now reachable = ok next ∧
      TableProofs.keys next.rows.rows.val = TableProofs.keys store.rows.rows.val ∧
      (∃ order, QueueProofs.Holds next.order order) ∧
      next.pending = store.pending ∧
      ∀ row, (∀ index, fictionet_core.table.Table.find
        neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address =
          ok (some index) → row ≠ index.val) →
        next.rows.rows.val[row]? = store.rows.rows.val[row]? := by
  have lookupPure : TableProofs.Pure
      neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 address
      (fun key => address.val == key.val) := exact_matches address
  obtain ⟨index, lookup, _⟩ := TableProofs.find_spec
    neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address
    (fun key => address.val == key.val) lookupPure
  unfold neighbor.Neighbors.confirm
  rw [lookup, bind_ok]
  cases index with
  | none => exact ⟨store, rfl, rfl, ⟨keys, held⟩, rfl, fun _ _ => rfl⟩
  | some index =>
    dsimp only
    obtain ⟨back, get, changed⟩ := TableProofs.get_mut_spec store.rows index
    have isolated (updated : Option neighbor.Neighbor) : ∀ row, row ≠ index.val →
        (back updated).rows.val[row]? = store.rows.rows.val[row]? := by
      intro row other
      exact (TableProofs.get_mut_only_its_row (M := neighbor.Exact)
        store.rows index updated _ back get).1 row other
    rw [get, bind_ok]
    simp only [uncurry_apply_pair]
    cases selected : (store.rows.rows.val[index.val]?).bind TableProofs.valueOf with
    | none =>
      refine ⟨{ store with rows := back none }, rfl, ?_, ⟨keys, held⟩, rfl,
        fun row other => isolated none row (other index rfl)⟩
      rw [changed, TableProofs.modify_keys]
    | some entry =>
      dsimp only
      rw [nud_incomplete]
      simp only [bind_ok]
      cases nud : entry.nud with
      | Incomplete =>
        refine ⟨{ store with rows := back (some entry) }, rfl, ?_,
          ⟨keys, held⟩, rfl, fun row other => isolated (some entry) row (other index rfl)⟩
        rw [changed, TableProofs.modify_keys]
      | Reachable | Stale | Delay | Probe =>
        have orderPure : ∀ item : Array U8 16#usize,
            (Array.Insts.CoreCmpPartialEqArray 16#usize core.cmp.PartialEqU8).eq item address =
              ok (item.val == address.val) := fun item => CodecMeaning.byte_array_eq_value item address
        obtain ⟨order, move, orderHeld⟩ := QueueProofs.move_to_back_spec
          (Array.Insts.CoreCmpPartialEqArray 16#usize core.cmp.PartialEqU8) address
          (fun item => item.val == address.val) orderPure store.order keys held
        have hnow : core.convert.num.FromU128U64.from now = UScalar.cast .U128 now := rfl
        have hreachable : core.convert.num.FromU128U32.from reachable = UScalar.cast .U128 reachable := rfl
        obtain ⟨due, add, dueValue⟩ := TableProofs.ok_of_spec
          (U128.add_spec (x := UScalar.cast .U128 now) (y := UScalar.cast .U128 reachable)
            (by have hn := now.hBounds; have hr := reachable.hBounds
                simp only [UScalar.cast_val_eq]; scalar_tac))
        refine ⟨{
            rows := back (some { entry with
              nud := .Reachable, due := due,
              probes := 0#u8, confirmed_at := UScalar.cast .U128 now })
            order := order, pending := store.pending }, ?_, ?_, ⟨_, orderHeld⟩, rfl,
              fun row other => isolated _ row (other index rfl)⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, lift, hnow, hreachable, bind_ok,
            add, move]
        · rw [changed, TableProofs.modify_keys]

end LinkNeighbor

#print axioms LinkNeighbor.new_refines
#print axioms LinkNeighbor.confirm_total
