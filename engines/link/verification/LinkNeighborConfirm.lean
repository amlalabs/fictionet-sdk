import LinkNeighbor

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkNeighborConfirm

theorem resolved {B : Type} {N Q : Usize}
    (store : neighbor.Neighbors B N Q) (keys : List (Array U8 16#usize))
    (held : QueueProofs.Holds store.order keys) (address : Array U8 16#usize)
    (index : Usize) (entry : neighbor.Neighbor) (now : U64) (duration : U32)
    (found : fictionet_core.table.Table.find
      neighbor.Exact.Insts.Fictionet_coreTableMatchesArrayU816 store.rows address = ok (some index))
    (read : fictionet_core.table.Table.get store.rows index = ok (some entry))
    (resolved : entry.nud ≠ .Incomplete) :
    ∃ next due, neighbor.Neighbors.confirm store address now duration = ok next ∧
      due.val = now.val + duration.val ∧
      fictionet_core.table.Table.get next.rows index = ok (some { entry with
        nud := .Reachable, due := due, probes := 0#u8, confirmed_at := UScalar.cast .U128 now }) ∧
      QueueProofs.Holds next.order
        (keys.filter (fun item => !(item.val == address.val)) ++
          (keys.find? (fun item => item.val == address.val)).toList) := by
  obtain ⟨back, get, _⟩ := TableProofs.get_mut_spec store.rows index
  rw [TableProofs.get_spec] at read
  have value : (store.rows.rows.val[index.val]?).bind TableProofs.valueOf = some entry := by
    simpa only [ok.injEq] using read
  rw [value] at get
  have noIncomplete : (match entry.nud with | .Incomplete => true | _ => false) = false := by
    cases status : entry.nud <;> simp_all
  have equal : ∀ item : Array U8 16#usize,
      (Array.Insts.CoreCmpPartialEqArray 16#usize core.cmp.PartialEqU8).eq item address =
        ok (item.val == address.val) := fun item => CodecMeaning.byte_array_eq_value item address
  obtain ⟨order, move, ordered⟩ := QueueProofs.move_to_back_spec
    (Array.Insts.CoreCmpPartialEqArray 16#usize core.cmp.PartialEqU8) address
    (fun item => item.val == address.val) equal store.order keys held
  have promoteNow : core.convert.num.FromU128U64.from now = UScalar.cast .U128 now := rfl
  have promoteDuration : core.convert.num.FromU128U32.from duration = UScalar.cast .U128 duration := rfl
  obtain ⟨due, add, dueValue⟩ := TableProofs.ok_of_spec
    (U128.add_spec (x := UScalar.cast .U128 now) (y := UScalar.cast .U128 duration)
      (by have hn := now.hBounds; have hd := duration.hBounds
          simp only [UScalar.cast_val_eq]; scalar_tac))
  have sum : due.val = now.val + duration.val := by
    simpa only [UScalar.cast_val_eq, UScalarTy.numBits,
      Nat.mod_eq_of_lt (by scalar_tac : now.val < 2 ^ 128),
      Nat.mod_eq_of_lt (by scalar_tac : duration.val < 2 ^ 128)] using dueValue
  let updated : neighbor.Neighbor := { entry with
    nud := .Reachable, due := due, probes := 0#u8, confirmed_at := UScalar.cast .U128 now }
  refine ⟨{ rows := back (some updated), order := order, pending := store.pending }, due,
    ?_, sum, ?_, ordered⟩
  · unfold neighbor.Neighbors.confirm
    simp only [found, bind_ok]
    simp only [get, bind_ok, uncurry_apply_pair, LinkNeighbor.nud_incomplete,
      Bool.false_eq_true, ↓reduceIte, lift, promoteNow, promoteDuration, add, move, updated]
  · exact TableProofs.get_mut_value store.rows index entry back get _

theorem resolved_view {B : Type} (packet : B → LinkEngineSpec.Packet6)
    (key : Array U8 16#usize) (entry : neighbor.Neighbor) (queued : List B)
    (now : U64) (duration : U32) (due : U128) (sum : due.val = now.val + duration.val) :
    LinkNeighbor.view packet key { entry with
      nud := .Reachable, due := due, probes := 0#u8, confirmed_at := UScalar.cast .U128 now } queued =
      { LinkNeighbor.view packet key entry queued with
        nud := .reachable, due := now.val + duration.val, probes := 0, confirmedAt := now.val } := by
  simp only [LinkNeighbor.view, LinkNeighbor.nud, sum, UScalar.cast_val_eq, UScalarTy.numBits,
    Nat.mod_eq_of_lt (by scalar_tac : now.val < 2 ^ 128)]
  rfl

#print axioms resolved
#print axioms resolved_view

end LinkNeighborConfirm
