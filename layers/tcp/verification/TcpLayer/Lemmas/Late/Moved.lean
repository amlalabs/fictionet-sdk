import RfcFormTcpHeldCalls
import TcpLayer.Inv.TopInv.RowDefs.KeepAliveRests

/-! # The last movement of a connection is the same in every reading

A segment sent or received, or a user call, in the log of an open connection is not later than one its log
has in any other reading, once the connection has a segment. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

theorem movedAt_append {a b : List (Entry Message)} {t : Nat} :
    MovedAt (a ++ b) t ↔ MovedAt a t ∨ MovedAt b t := by
  constructor
  · rintro ⟨e, member, rest⟩
    exact (List.mem_append.mp member).imp (⟨e, ·, rest⟩) (⟨e, ·, rest⟩)
  · rintro (⟨e, member, rest⟩ | ⟨e, member, rest⟩)
    · exact ⟨e, List.mem_append_left _ member, rest⟩
    · exact ⟨e, List.mem_append_right _ member, rest⟩

theorem MovedAt.subset {a b : List (Entry Message)} {t : Nat} (moved : MovedAt a t) (inside : a ⊆ b) :
    MovedAt b t :=
  let ⟨e, member, rest⟩ := moved
  ⟨e, inside member, rest⟩

private theorem entry_mem {l : List (Ev Message)} {e : Entry Message} (there : .entry e ∈ l) :
    e ∈ entries l :=
  Uniq.entries_subset (before := [.entry e]) (by simpa using there) List.mem_cons_self

/-- The event a movement is in, and its time. -/
private theorem event_of_moves {l : List (Ev Message)} {e : Entry Message} (member : e ∈ entries l)
    (moves : Moves e) : ∃ x ∈ l, x.time = some e.time := by
  induction l with
  | nil => cases member
  | cons first rest ih =>
    have later (inside : e ∈ entries rest) : ∃ x ∈ first :: rest, x.time = some e.time :=
      let ⟨x, there, time⟩ := ih inside
      ⟨x, List.mem_cons_of_mem _ there, time⟩
    cases first with
    | entry f | rebuilt f =>
      rcases List.mem_cons.mp member with rfl | inside
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact later inside
    | dropped => exact later member
    | reset =>
      rcases List.mem_cons.mp member with rfl | inside
      · exact moves.elim
      · exact later inside

private theorem reopens_at : ∀ {zs : List (Inc Message)} {k : Nat} {b c : Inc Message},
    IncReopens cfgOf secret tolPpm zs → zs[k]? = some b → zs[k + 1]? = some c → c.start = .reopened →
    ∀ net, network b.pair = some net →
      ∃ x y tail, b.proto.getLast? = some (.received x) ∧ c.proto = .received y :: tail ∧ y.t = x.t
  | [], _, _, _, _, atB, _, _ => by cases atB
  | [_], _, _, _, _, _, atC, _ => by simp at atC
  | z :: w :: rest, 0, b, c, reopens, atB, atC, start => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at atB
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at atC
    subst atB atC
    intro net is
    obtain ⟨x, y, tail, last, -, opened, time, -⟩ := (reopens.1 start net is).2.2.1
    exact ⟨x, y, tail, last, opened, time⟩
  | z :: w :: rest, k + 1, _, _, reopens, atB, atC, start =>
    reopens_at reopens.2 (by simpa using atB) (by simpa using atC) start

/-- The SYN a reopened log starts with, and the same arrival at the end of the log before. -/
private theorem reopened_syn (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {k : Nat}
    {b c : Inc Message} (atB : zs[k]? = some b) (atC : zs[k + 1]? = some c) (start : c.start = .reopened) :
    ∃ x m y m', b.log.getLast? = some (.entry (.received x m)) ∧
      c.carried = reopenCarried b.log y m' ∧ y.t = x.t := by
  obtain ⟨_, ⟨-, -, carried⟩, -, -⟩ := Uniq.follows_at none zs k b c reads.2.1 atB atC
  change (match c.start with
    | .fresh => _ | .listen => _
    | .reopened => ∃ x y m', b.toConn.log.getLast? = some (.entry (.received x m')) ∧
        y.d.action = .process ∧ c.carried = reopenCarried b.toConn.log y m'
    | .resumed _ => _) at carried
  rw [start] at carried
  obtain ⟨x, y, m, last, -, carried⟩ := carried
  obtain ⟨net, is, -⟩ := reads.2.2.2.2.2.2.2.2 b (List.mem_of_getElem? atB)
  obtain ⟨x', y', tail, last', opened, time⟩ := reopens_at reads.2.2.2.1 atB atC start net is
  have sameX : x' = x := by
    obtain ⟨front, split⟩ := List.getLast?_eq_some_iff.mp last
    have proto : b.proto = proj (entries front) ++ [.received x] := by
      change proj (entries b.log) = _
      rw [show b.log = front ++ [.entry (.received x m)] from split, Uniq.entries_append, Uniq.proj_append]
      rfl
    rw [proto, List.getLast?_concat] at last'
    cases last'; rfl
  have sameY : y' = y := by
    have proto : c.proto = .received y :: proj (entries c.own) := by
      change proj (entries (c.carried ++ c.own)) = _
      rw [carried, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
      rfl
    rw [proto] at opened
    cases opened; rfl
  subst sameX sameY
  exact ⟨x', m, y', m, last, carried, time⟩

private theorem mem_own {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) :
    z.own ⊆ (zs.map fun z => z.own).flatten := fun _ there =>
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨z, List.mem_of_getElem? atZ, rfl⟩, there⟩

/-- A movement in a log of the record is one of the record's events. -/
theorem moved_events (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {t : Nat} :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → MovedAt (entries z.log) t →
      MovedAt (entries (tl.map Tagged.ev)) t := by
  intro k
  induction k with
  | zero =>
    intro z atZ moved
    rw [show z.log = z.own by change z.carried ++ z.own = _; rw [(Uniq.first_of_recReads reads atZ).2]; rfl]
      at moved
    rw [reads.2.2.2.2.2.1]
    exact MovedAt.subset moved (Uniq.entries_subset (mem_own atZ))
  | succ k ih =>
    intro z atZ moved
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atB : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    change MovedAt (entries (z.carried ++ z.own)) t at moved
    rw [Uniq.entries_append, movedAt_append] at moved
    rcases moved with moved | moved
    swap
    · rw [reads.2.2.2.2.2.1]
      exact MovedAt.subset moved (Uniq.entries_subset (mem_own atZ))
    obtain ⟨_, ⟨-, -, carried⟩, -, -⟩ := Uniq.follows_at none zs k zs[k] z reads.2.1 atB atZ
    change (match z.start with
      | .fresh => z.carried = []
      | .listen => z.carried = listenCarried zs[k].agreed zs[k].toConn.log
      | .reopened => _
      | .resumed _ => False) at carried
    cases start : z.start with
    | fresh =>
      rw [start] at carried
      rw [carried] at moved
      obtain ⟨_, member, _⟩ := moved
      cases member
    | listen =>
      rw [start] at carried
      rw [carried] at moved
      exact ih _ atB (MovedAt.subset moved fun _ => Uniq.mem_entries_listenCarried)
    | reopened =>
      obtain ⟨x, m, y, m', last, carried, time⟩ := reopened_syn reads atB atZ start
      rw [carried, reopenCarried, Uniq.entries_append, movedAt_append] at moved
      refine ih _ atB ?_
      rcases moved with moved | ⟨e, member, -, late⟩
      · exact MovedAt.subset moved (Uniq.entries_subset fun _ there => (List.mem_filter.mp there).1)
      · obtain rfl : e = .received y m' := by simpa [entries] using member
        have late : t ≤ y.t := late
        exact ⟨.received x m, entry_mem (List.mem_of_getLast? last), trivial, show t ≤ x.t by omega⟩
    | resumed _ => rw [start] at carried; exact carried.elim

/-- A log with a segment has a movement at least as late as each of the record's events up to its end. -/
theorem moved_log (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (clean : ∀ (k : Nat) (x z : Inc Message), zs[k]? = some x → zs[k + 1]? = some z →
      nextStart x.toConn = .listen → proj (entries (startPrefix x.agreed x.log)) = []) {t : Nat} :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z →
      (∃ e ∈ z.proto, Uniq.IsSegment e) →
      MovedAt (entries ((zs.take (k + 1)).map fun z => z.own).flatten) t → MovedAt (entries z.log) t := by
  intro k
  induction k with
  | zero =>
    intro z atZ _ moved
    rw [List.take_add_one, atZ] at moved
    refine MovedAt.subset moved (Uniq.entries_subset fun e there => ?_)
    exact List.mem_append_right _ (by simpa using there)
  | succ k ih =>
    intro z atZ segment moved
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atB : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
    rw [List.take_add_one, atZ, List.map_append, List.flatten_append, Uniq.entries_append,
      movedAt_append] at moved
    have kept (moved : MovedAt (entries z.own) t) : MovedAt (entries z.log) t := by
      change MovedAt (entries (z.carried ++ z.own)) t
      rw [Uniq.entries_append]
      exact movedAt_append.mpr (.inr moved)
    rcases moved with moved | moved
    swap
    · exact kept (by simpa using moved)
    -- A segment of the log's own comes after every event of the logs before.
    have after (quiet : proj (entries z.carried) = []) : MovedAt (entries z.log) t := by
      have own : ∃ e ∈ entries z.own, Moves e := by
        obtain ⟨sent, there, segment⟩ := segment
        change sent ∈ proj (entries (z.carried ++ z.own)) at there
        rw [Uniq.entries_append, Uniq.proj_append, quiet, List.nil_append] at there
        obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
        obtain ⟨e, member, event⟩ := List.mem_filterMap.mp there
        refine ⟨e, member, ?_⟩
        have shape := trace.1 e (by
          change e ∈ entries (z.carried ++ z.own)
          rw [Uniq.entries_append]; exact List.mem_append_right _ member)
        cases e with
        | wire _ =>
          cases event
          rcases segment with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact shape.elim
        | sent | received | user => trivial
        | _ => cases event
      obtain ⟨e', member', moves'⟩ := own
      obtain ⟨e, member, moves, late⟩ := moved
      obtain ⟨x, there, time⟩ := event_of_moves member moves
      obtain ⟨x', there', time'⟩ := event_of_moves member' moves'
      have ordered := reads.2.2.2.2.2.2.1
      rw [reads.2.2.2.2.2.1, ← List.take_append_drop (k + 1) zs, List.map_append,
        List.flatten_append] at ordered
      have later : x' ∈ ((zs.drop (k + 1)).map fun z => z.own).flatten :=
        List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨z, List.mem_of_getElem? (i := 0) (by simpa using atZ),
          rfl⟩, there'⟩
      exact kept ⟨e', member', moves',
        late.trans ((List.pairwise_append.mp ordered).2.2 x there x' later _ _ time time')⟩
    obtain ⟨_, ⟨-, -, carried⟩, -, -⟩ := Uniq.follows_at none zs k zs[k] z reads.2.1 atB atZ
    change (match z.start with
      | .fresh => z.carried = []
      | .listen => _
      | .reopened => _
      | .resumed _ => False) at carried
    cases start : z.start with
    | fresh => rw [start] at carried; exact after (by rw [carried]; rfl)
    | listen => exact after (Uniq.carried_clean reads.2.1 atB atZ (clean k _ z atB atZ) start)
    | reopened =>
      obtain ⟨x, m, y, m', last, carried, time⟩ := reopened_syn reads atB atZ start
      have received : .entry (.received x m) ∈ zs[k].log := List.mem_of_getLast? last
      have before : MovedAt (entries zs[k].log) t := ih _ atB
        ⟨.received x, List.mem_filterMap.mpr ⟨_, entry_mem received, rfl⟩, .inr ⟨x, rfl⟩⟩ moved
      obtain ⟨e, member, -, late⟩ := before
      obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 zs[k] (List.getElem_mem _)
      have upTo : e.time ≤ x.t := by
        obtain ⟨front, split⟩ := List.getLast?_eq_some_iff.mp last
        have times := trace.2.1
        rw [split, Uniq.entries_append] at times member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
          have short := (List.getElem?_eq_some_iff.mp at_).1
          exact times i (entries front).length short e (.received x m)
            (by rw [List.getElem?_append_left short]; exact at_) (by simp [entries])
        · obtain rfl : e = .received x m := by simpa [entries] using member
          exact Nat.le_refl _
      refine ⟨.received y m', ?_, trivial, ?_⟩
      · change _ ∈ entries (z.carried ++ z.own)
        rw [carried, reopenCarried]
        exact entry_mem (by simp)
      · change t ≤ y.t
        omega
    | resumed _ => rw [start] at carried; exact carried.elim

/-- Where the reading of the invariant has an open connection with an event, a listener of any other
reading that starts before it keeps no event. -/
private theorem listeners_clean {xs ys : List (Inc Message)} {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool} (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : Uniq.AllReopenClean xs) (cleanListen : Uniq.AllListenStartClean xs)
    {c : Inc Message} (last : xs.getLast? = some c) (live : ended c.proto = false) (some_ : c.proto ≠ [])
    (k : Nat) (y z : Inc Message) (atY : ys[k]? = some y) (atZ : ys[k + 1]? = some z)
    (listens : nextStart y.toConn = .listen) : proj (entries (startPrefix y.agreed y.log)) = [] := by
  rw [List.getLast?_eq_getElem?] at last
  have more := (List.getElem?_eq_some_iff.mp atZ).1
  obtain ⟨d, atD, -, rel, -⟩ := Uniq.align_same left right cleanReopen cleanListen last some_
  have before : k < xs.length - 1 := by
    by_contra after
    have closed := Uniq.ended_of_lt_pred right.2.1 atD (by omega)
    rw [← Uniq.ended_protoRel rel, live] at closed
    cases closed
  have atX : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
  have closed := Uniq.ended_of_lt_pred left.2.1 atX (by omega)
  obtain ⟨y', atY', start, rel, -⟩ :=
    Uniq.align_same left right cleanReopen cleanListen atX (Uniq.proto_ne_nil_of_ended closed)
  rw [atY] at atY'
  obtain rfl := Option.some.inj atY'
  refine Uniq.listenClean_protoRel rel (cleanListen _ (List.getElem_mem _) ?_)
  exact (Uniq.nextStart_protoRel (b₁? := none) (b₂? := none) start.reopened_iff rel closed rfl).trans listens

/-- A movement of the open connection of the invariant's reading is no later than one of the open
connection of any other reading. -/
theorem moved_every_reading {xs ys : List (Inc Message)} {s₁ s₂ : Inc Message → Nat → List (Option Bool)}
    {h₁ h₂ : Inc Message → Bool} (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : Uniq.AllReopenClean xs) (cleanListen : Uniq.AllListenStartClean xs)
    {c d : Inc Message} (last : xs.getLast? = some c) (member : d ∈ ys) (rel : Uniq.ProtoRel c.proto d.proto)
    (live : ended d.proto = false) (segment : ∃ e ∈ d.proto, Uniq.IsSegment e) {t : Nat}
    (moved : MovedAt (entries c.log) t) : MovedAt (entries d.log) t := by
  obtain ⟨n, atD⟩ := List.mem_iff_getElem?.mp member
  have lastD := Uniq.getLast_of_live right.2.1 atD live
  have some_ : c.proto ≠ [] := by
    intro none_
    have same := rel.length
    obtain ⟨e, there, -⟩ := segment
    have := List.length_pos_of_mem there
    rw [none_] at same
    simp only [List.length_nil] at same
    omega
  rw [List.getLast?_eq_getElem?] at lastD
  have inside := (List.getElem?_eq_some_iff.mp lastD).1
  obtain ⟨k, atC⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? last)
  have moved := moved_events left k c atC moved
  rw [right.2.2.2.2.2.1] at moved
  refine moved_log right (listeners_clean left right cleanReopen cleanListen last
    ((Uniq.ended_protoRel rel).trans live) some_) _ d lastD segment ?_
  rwa [List.take_of_length_le (by omega)]

end TcpLayerLetGo
