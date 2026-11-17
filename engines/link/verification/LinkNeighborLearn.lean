import LinkNeighborConfirm

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkNeighborLearn

abbrev Address := Array U8 16#usize

def changed {B : Type} {Q : Usize} (entry : neighbor.Neighbor B Q) (mac : Array U8 6#usize) : Bool :=
  match entry.mac with
  | none => true
  | some previous => previous.val != mac.val

def learned {B : Type} {Q : Usize} (entry : neighbor.Neighbor B Q) (mac : Array U8 6#usize)
    (router : Option Bool) (empty : fictionet_core.queue.Queue B Q) : neighbor.Neighbor B Q :=
  { entry with
    mac := some mac, is_router := router.getD entry.is_router,
    nud := if changed entry mac then .Stale else entry.nud, queue := empty }

def fresh {B : Type} {Q : Usize} (mac : Array U8 6#usize) (router : Option Bool)
    (now : U64) (empty : fictionet_core.queue.Queue B Q) : neighbor.Neighbor B Q :=
  { mac := some mac, is_router := router.getD false, nud := .Stale,
    due := UScalar.cast .U128 now, probes := 0#u8,
    source := Array.repeat 16#usize 0#u8, queue := empty,
    last_used := 0#u128, confirmed_at := 0#u128 }

theorem existing {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (keys : List (Array U8 16#usize))
    (held : QueueProofs.Holds store.order keys) (address : Array U8 16#usize)
    (index : Usize) (entry : neighbor.Neighbor B Q) (mac : Array U8 6#usize)
    (router : Option Bool) (now : U64)
    (found : fictionet_core.table.Table.find
      neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address = ok (some index))
    (read : fictionet_core.table.Table.get store.rows index = ok (some entry)) :
    ∃ next empty, neighbor.Neighbors.learn store address mac router now = ok (some entry.queue, next) ∧
      QueueProofs.Holds empty [] ∧
      fictionet_core.table.Table.get next.rows index = ok (some (learned entry mac router empty)) ∧
      QueueProofs.Holds next.order
        (keys.filter (fun item => !(item.val == address.val)) ++
          (keys.find? (fun item => item.val == address.val)).toList) := by
  obtain ⟨back, get, _⟩ := TableProofs.get_mut_spec store.rows index
  rw [TableProofs.get_spec] at read
  have value : (store.rows.rows.val[index.val]?).bind TableProofs.valueOf = some entry := by
    simpa only [ok.injEq] using read
  rw [value] at get
  obtain ⟨empty, create, emptyHeld⟩ := QueueProofs.new_spec B Q
  have equal : ∀ item : Array U8 16#usize,
      (Array.Insts.CoreCmpPartialEqArray 16#usize core.cmp.PartialEqU8).eq item address =
        ok (item.val == address.val) := fun item => CodecMeaning.byte_array_eq_value item address
  obtain ⟨order, move, ordered⟩ := QueueProofs.move_to_back_spec
    (Array.Insts.CoreCmpPartialEqArray 16#usize core.cmp.PartialEqU8) address
    (fun item => item.val == address.val) equal store.order keys held
  refine ⟨{ rows := back (some (learned entry mac router empty)), order := order },
    empty, ?_, emptyHeld, ?_, ordered⟩
  · unfold neighbor.Neighbors.learn
    simp only [found, bind_ok]
    simp only [get, bind_ok, uncurry_apply_pair]
    cases choice : entry.mac <;> cases router <;>
      simp only [choice, CodecMeaning.byte_array_ne_value, bind_ok, create,
        Library.mem_replace, move, learned, changed, Option.getD]
    all_goals split <;> simp only [bind_ok, uncurry_apply_pair]
  · exact TableProofs.get_mut_value store.rows index entry back get _

theorem fresh_admitted {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (keys : List Address)
    (held : QueueProofs.Holds store.order keys) (address : Address)
    (mac : Array U8 6#usize) (router : Option Bool) (now : U64) (slot : Nat)
    (found : fictionet_core.table.Table.find
      neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address = ok none)
    (vacant : store.rows.rows.val.findIdx? Option.isNone = some slot)
    (room : keys.length < N.val) :
    ∃ next empty, neighbor.Neighbors.learn store address mac router now = ok (some empty, next) ∧
      QueueProofs.Holds empty [] ∧
      next.rows.rows.val = store.rows.rows.val.set slot (some (address, fresh mac router now empty)) ∧
      QueueProofs.Holds next.order (keys ++ [address]) := by
  obtain ⟨empty, create, emptyHeld⟩ := QueueProofs.new_spec B Q
  obtain ⟨result, rows, insert, inserted⟩ := TableProofs.insert_spec store.rows address
    (fresh mac router now empty)
  rw [vacant] at inserted
  obtain ⟨index, atSlot, rfl, rowValues⟩ := inserted
  have promote : core.convert.num.FromU128U64.from now = UScalar.cast .U128 now := rfl
  obtain ⟨result, order, push, pushed⟩ := QueueProofs.push_spec store.order keys held address
  have success : result = .Ok () ∧ QueueProofs.Holds order (keys ++ [address]) := by
    rcases pushed with ⟨_, success, ordered⟩ | ⟨full, _, _⟩
    · exact ⟨success, ordered⟩
    · exact False.elim (Nat.not_lt_of_ge full room)
  obtain ⟨rfl, ordered⟩ := success
  refine ⟨{ rows := rows, order := order }, empty, ?_, emptyHeld, rowValues, ordered⟩
  unfold neighbor.Neighbors.learn
  simp only [found, bind_ok]
  cases router <;> simp only [lift, fresh, Option.getD, promote] at insert ⊢ <;>
    simp only [bind_ok, create, insert, uncurry_apply_pair, push]

theorem full_refused {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (address : Array U8 16#usize)
    (mac : Array U8 6#usize) (router : Option Bool) (now : U64)
    (found : fictionet_core.table.Table.find
      neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address = ok none)
    (full : store.rows.rows.val.findIdx? Option.isNone = none) :
    neighbor.Neighbors.learn store address mac router now = ok (none, store) := by
  obtain ⟨empty, create, _⟩ := QueueProofs.new_spec B Q
  obtain ⟨result, rows, insert, inserted⟩ := TableProofs.insert_spec store.rows address
    (fresh mac router now empty)
  rw [full] at inserted
  obtain ⟨rfl, rfl⟩ := inserted
  have promote : core.convert.num.FromU128U64.from now = UScalar.cast .U128 now := rfl
  unfold neighbor.Neighbors.learn
  simp only [found, bind_ok]
  cases router <;> simp only [lift, fresh, Option.getD, promote] at insert ⊢ <;>
    simp only [bind_ok, create, insert, uncurry_apply_pair]

theorem total {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (keys : List Address)
    (held : QueueProofs.Holds store.order keys) (address : Address)
    (mac : Array U8 6#usize) (router : Option Bool) (now : U64) :
    ∃ result next order, neighbor.Neighbors.learn store address mac router now = ok (result, next) ∧
      QueueProofs.Holds next.order order := by
  obtain ⟨index, found, _⟩ := TableProofs.find_spec
    neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address
    (fun key => address.val == key.val) (LinkNeighbor.exact_matches address)
  cases index with
  | some index =>
    cases selected : (store.rows.rows.val[index.val]?).bind TableProofs.valueOf with
    | some entry =>
      have read : fictionet_core.table.Table.get store.rows index = ok (some entry) := by
        rw [TableProofs.get_spec, selected]
      obtain ⟨next, empty, call, _, _, ordered⟩ :=
        existing store keys held address index entry mac router now found read
      exact ⟨_, next, _, call, ordered⟩
    | none =>
      obtain ⟨back, get, _⟩ := TableProofs.get_mut_spec store.rows index
      rw [selected] at get
      refine ⟨none, { store with rows := back none }, keys, ?_, held⟩
      unfold neighbor.Neighbors.learn
      simp only [found, bind_ok, get, uncurry_apply_pair]
  | none =>
    obtain ⟨empty, create, _⟩ := QueueProofs.new_spec B Q
    obtain ⟨result, rows, insert, _⟩ := TableProofs.insert_spec store.rows address
      (fresh mac router now empty)
    have callForm : neighbor.Neighbors.learn store address mac router now = (do
        let (result, rows) ← fictionet_core.table.Table.insert store.rows address
          (fresh mac router now empty)
        match result with
        | .Ok index => do
          let (result, order) ← fictionet_core.queue.Queue.push store.order address
          match result with
          | .Ok _ => ok (some empty, { rows := rows, order := order })
          | .Err _ => do
            let (_, rows) ← fictionet_core.table.Table.remove rows index
            ok (none, { rows := rows, order := order })
        | .Err _ => ok (none, { store with rows := rows })) := by
      unfold neighbor.Neighbors.learn
      simp only [found, bind_ok]
      have promote : core.convert.num.FromU128U64.from now = UScalar.cast .U128 now := rfl
      cases router <;> simp only [lift, fresh, Option.getD, promote, bind_ok, create] <;> rfl
    rw [insert, bind_ok] at callForm
    cases result with
    | Err _ => exact ⟨none, _, keys, callForm, held⟩
    | Ok index =>
      obtain ⟨result, order, push, pushed⟩ := QueueProofs.push_spec store.order keys held address
      simp only [push, bind_ok, uncurry_apply_pair] at callForm
      rcases pushed with ⟨_, rfl, ordered⟩ | ⟨_, rfl, rfl⟩
      · exact ⟨some empty, _, _, callForm, ordered⟩
      · obtain ⟨rows, remove, _⟩ := TableProofs.remove_spec rows index
        simp only [remove, bind_ok, uncurry_apply_pair] at callForm
        exact ⟨none, _, keys, callForm, held⟩

theorem changed_view {B : Type} {Q : Usize} (entry : neighbor.Neighbor B Q)
    (mac : Array U8 6#usize) :
    changed entry mac = (entry.mac.map LinkInitial.mac != some (LinkInitial.mac mac)) := by
  apply Bool.eq_iff_iff.mpr
  cases previous : entry.mac <;>
    simp [changed, previous, LinkInitial.mac_injective.eq_iff, Array.eq_iff]

theorem learned_view {B : Type} {Q : Usize} (packet : B → LinkEngineSpec.Packet6)
    (key : Address) (entry : neighbor.Neighbor B Q) (queued : List B)
    (mac : Array U8 6#usize) (router : Option Bool) (empty : fictionet_core.queue.Queue B Q) :
    LinkNeighbor.view packet key (learned entry mac router empty) [] =
      { LinkNeighbor.view packet key entry queued with
        mac := some (LinkInitial.mac mac), isRouter := router.getD entry.is_router,
        nud := if entry.mac.map LinkInitial.mac != some (LinkInitial.mac mac)
          then .stale else LinkNeighbor.nud entry.nud,
        queue := [] } := by
  simp only [LinkNeighbor.view, learned, changed_view]
  split <;> rfl

#print axioms existing
#print axioms fresh_admitted
#print axioms full_refused
#print axioms total
#print axioms changed_view
#print axioms learned_view

end LinkNeighborLearn
