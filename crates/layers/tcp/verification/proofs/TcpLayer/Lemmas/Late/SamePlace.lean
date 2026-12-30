import TcpLayer.Lemmas.Late.SameEvents
import TcpLayer.Lemmas.ReceiveGives.Cut

/-! # An event of a connection in two readings of a record

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. A protocol event of the connection `k` of `xs` is one of the connection
`k` of `ys`, and what the connection had before it agrees up to `ProtoRel`. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl tl₁ tl₂ : List (Tagged M)} {zs xs ys : List (Inc M)}
  {s s₁ s₂ : Inc M → Nat → List (Option Bool)} {h h₁ h₂ : Inc M → Bool}

/-- Where an event of a connection stands on the record, and how many protocol events are before it. -/
private theorem on_record (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) {k j : Nat} {z : Inc M} {v : Ev M}
    (at_ : zs[k]? = some z) (own : z.own[j]? = some v) :
    ∃ x, tl[((zs.take k).map fun z => z.own).flatten.length + j]? = some x ∧ x.ev = v ∧
      (proj (entries ((tl.take (((zs.take k).map fun z => z.own).flatten.length + j)).map Tagged.ev))).length =
        ((zs.take k).map pevs).flatten.length + (proj (entries (z.own.take j))).length := by
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp at_
  have flat : tl.map Tagged.ev = ((zs.take k).map fun z => z.own).flatten ++ (z.own ++ ((zs.drop (k + 1)).map fun z => z.own).flatten) := by
    rw [reads.2.2.2.2.2.1, ← List.flatten_cons, ← List.map_cons (f := fun z : Inc M => z.own), ← List.flatten_append,
      ← List.map_append, ← is,
      List.getElem_cons_drop, List.take_append_drop]
  have small := (List.getElem?_eq_some_iff.mp own).1
  have there := congrArg (·[((zs.take k).map fun z => z.own).flatten.length + j]?) flat
  simp only [List.getElem?_map, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left small,
    own] at there
  obtain ⟨x, there, is⟩ := Option.map_eq_some_iff.mp there
  refine ⟨x, there, is, ?_⟩
  rw [List.map_take, flat, List.take_length_add_append, List.take_append_of_le_length small.le, entries_append, proj_append,
    List.length_append, proj_entries_flatten]

/-- **An event of the connection `k` in the shorter reading is one of the connection `k` in the longer**, at the same place of the record
and the connection had the same protocol events before it, up to `ProtoRel`. -/
theorem same_place (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁) (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) {k j : Nat} {x : Inc M} {v : Ev M} {e : Event}
    (atX : xs[k]? = some x) (own : x.own[j]? = some v) (shows : proj (entries [v]) = [e]) :
    ∃ y j', ys[k]? = some y ∧ y.own[j']? = some v ∧
      ((xs.take k).map fun z => z.own).flatten.length + j = ((ys.take k).map fun z => z.own).flatten.length + j' ∧
      ProtoRel (proj (entries (x.carried ++ x.own.take j))) (proj (entries (y.carried ++ y.own.take j'))) := by
  obtain ⟨small, is⟩ := List.getElem?_eq_some_iff.mp own
  have events : pevs x = proj (entries (x.own.take j)) ++ e :: proj (entries (x.own.drop (j + 1))) := by
    have split := (List.take_append_drop j x.own).symm
    rw [List.drop_eq_getElem_cons small, is] at split
    show proj (entries x.own) = _
    conv_lhs => rw [split, ← List.singleton_append, entries_append, proj_append, entries_append, proj_append, shows]
    rfl
  obtain ⟨y, p, ext, atY, -, rel, whole, longer, -⟩ := align_longer one two cleanReopen cleanListen atX (by
    rw [proto_eq_carried_append_pevs, events]; simp)
  rw [events] at longer
  obtain ⟨j', w, own', count, shows'⟩ := read_projected_event y.own (proj (entries (x.own.take j))).length e (by
    show (pevs y)[_]? = _
    rw [longer]; simp)
  obtain ⟨a, atA, rfl, countA⟩ := on_record one atX own
  obtain ⟨b, atB, rfl, countB⟩ := on_record two atY own'
  have small₁ := (List.getElem?_eq_some_iff.mp atA).1
  have place := projected_tag_index_unique ((List.getElem?_append_left small₁).trans atA) atB shows shows' (by
    rw [List.take_append_of_le_length small₁.le, countA, countB, count,
      front_events one two cleanReopen cleanListen k (List.getElem?_eq_some_iff.mp atX).1])
  rw [← place, List.getElem?_append_left small₁, atA] at atB
  cases atB
  refine ⟨y, j', atY, own', place, ?_⟩
  -- What each took over is as long.
  have cut {z : Inc M} {i : Nat} (few : (proj (entries (z.own.take i))).length = (proj (entries (x.own.take j))).length) :
      proj (entries (z.carried ++ z.own.take i)) =
        z.proto.take ((proj (entries z.carried)).length + (proj (entries (x.own.take j))).length) := by
    have split : z.proto = proj (entries (z.carried ++ z.own.take i)) ++ proj (entries (z.own.drop i)) := by
      rw [← proj_append, ← entries_append, List.append_assoc, List.take_append_drop]; rfl
    rw [split, List.take_left' (by rw [entries_append, proj_append, List.length_append, few])]
  have long := congrArg List.length whole
  have sizeX := rel.length
  rw [proto_eq_carried_append_pevs, longer] at long
  rw [proto_eq_carried_append_pevs, events] at sizeX
  simp only [List.length_append, List.length_cons] at long sizeX
  have carried : (proj (entries y.carried)).length = (proj (entries x.carried)).length := by omega
  rw [cut rfl, cut count, whole, carried, List.take_append_of_le_length (by omega)]
  exact rel.take _

end TcpLayerLate
