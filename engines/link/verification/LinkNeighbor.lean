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

def view {B : Type} {Q : Usize} (packet : B → LinkEngineSpec.Packet6)
    (key : Array U8 16#usize) (entry : neighbor.Neighbor B Q)
    (queued : List B) : LinkEngineSpec.Neighbor :=
  { address := LinkAddress.address key
    mac := entry.mac.map LinkInitial.mac
    isRouter := entry.is_router
    nud := nud entry.nud
    due := entry.due.val
    probes := entry.probes.val
    source := LinkAddress.address entry.source
    queue := queued.map packet
    lastUsed := entry.last_used.val
    confirmedAt := entry.confirmed_at.val }

def rowKeys {B : Type} {N Q : Usize} (rows : fictionet_core.table.Table
    (Array U8 16#usize) (neighbor.Neighbor B Q) N) : List (Array U8 16#usize) :=
  rows.rows.val.filterMap (fun row => row.map Prod.fst)

def Represents {B : Type} {N Q : Usize} (packet : B → LinkEngineSpec.Packet6)
    (store : neighbor.Neighbors B N Q) (neighbors : List LinkEngineSpec.Neighbor) : Prop :=
  ∃ keys : List (Array U8 16#usize),
    QueueProofs.Holds store.order keys ∧ keys.Nodup ∧
    (rowKeys store.rows).Perm keys ∧
    List.Forall₂ (fun key n => ∃ entry queued,
      (key, entry) ∈ store.rows.rows.val.filterMap id ∧
      QueueProofs.Holds entry.queue queued ∧ n = view packet key entry queued)
      keys neighbors

theorem new_refines (B : Type) (N Q : Usize) (packet : B → LinkEngineSpec.Packet6) :
    ∃ store, neighbor.Neighbors.new B N Q = ok store ∧ Represents packet store [] := by
  obtain ⟨rows, hr, hre⟩ := TableProofs.new_spec (Array U8 16#usize)
    (neighbor.Neighbor B Q) N
  obtain ⟨order, ho, hoe⟩ := QueueProofs.new_spec (Array U8 16#usize) N
  refine ⟨{ rows, order }, ?_, ⟨[], hoe, by simp, ?_, by simp⟩⟩
  · simp [neighbor.Neighbors.new, hr, ho]
  · simp [rowKeys, hre]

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
  | none => exact ⟨store, rfl, rfl, ⟨keys, held⟩, fun _ _ => rfl⟩
  | some index =>
    dsimp only
    obtain ⟨back, get, changed⟩ := TableProofs.get_mut_spec store.rows index
    have isolated (updated : Option (neighbor.Neighbor B Q)) : ∀ row, row ≠ index.val →
        (back updated).rows.val[row]? = store.rows.rows.val[row]? := by
      intro row other
      exact (TableProofs.get_mut_only_its_row (M := neighbor.Exact)
        store.rows index updated _ back get).1 row other
    rw [get, bind_ok]
    simp only [uncurry_apply_pair]
    cases selected : (store.rows.rows.val[index.val]?).bind TableProofs.valueOf with
    | none =>
      refine ⟨{ store with rows := back none }, rfl, ?_, ⟨keys, held⟩,
        fun row other => isolated none row (other index rfl)⟩
      rw [changed, TableProofs.modify_keys]
    | some entry =>
      dsimp only
      rw [nud_incomplete]
      simp only [bind_ok]
      cases nud : entry.nud with
      | Incomplete =>
        refine ⟨{ store with rows := back (some entry) }, rfl, ?_,
          ⟨keys, held⟩, fun row other => isolated (some entry) row (other index rfl)⟩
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
            order := order }, ?_, ?_, ⟨_, orderHeld⟩,
              fun row other => isolated _ row (other index rfl)⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, lift, hnow, hreachable, bind_ok,
            add, move]
        · rw [changed, TableProofs.modify_keys]

end LinkNeighbor

#print axioms LinkNeighbor.new_refines
#print axioms LinkNeighbor.confirm_total
