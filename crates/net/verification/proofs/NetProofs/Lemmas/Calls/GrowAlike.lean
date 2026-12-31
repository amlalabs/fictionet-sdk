import NetProofs.Acceptance.CloneOwned
import StackProofs.Lemmas.SameVec

/-! # On heaps that answer alike, the tables of sockets grow alike -/

open Aeneas Aeneas.Std Result fictionet_stack
open NetAccept NetClone SameVec
open fictionet_block.table (Table)
open fictionet_net.iface.heap (OnHeap)
open fictionet_layer_udp.memory (QueueSizes)
open sockets.layout (TcpPlaces)

set_option autoImplicit false

namespace NetCalls

/-- What `run` answers, `run'` answers too, up to `R`. -/
private def Follows {X : Type} (R : X → X → Prop) (run run' : Result X) : Prop :=
  ∀ x, run = ok x → ∃ x', run' = ok x' ∧ R x x'

variable {A G X Y Z T : Type} {R : X → X → Prop} {S : Y → Y → Prop}

private theorem Follows.bind {run run' : Result X} {f f' : X → Result Y} (first : Follows R run run')
    (rest : ∀ x x', R x x' → Follows S (f x) (f' x')) :
    Follows S (do let x ← run; f x) (do let x ← run'; f' x) := by
  intro y ran
  obtain ⟨x, is, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨x', is', alike⟩ := first x is
  obtain ⟨y', ran', alike'⟩ := rest x x' alike y ran
  exact ⟨y', thenOk is' ran', alike'⟩

/-- A step that asks no heap. -/
private theorem Follows.after {run : Result X} {f f' : X → Result Y} (rest : ∀ x, Follows S (f x) (f' x)) :
    Follows S (do let x ← run; f x) (do let x ← run; f' x) :=
  Follows.bind (R := Eq) (fun x is => ⟨x, is, rfl⟩) fun x _ is => is ▸ rest x

private theorem Follows.done {x x' : X} (alike : R x x') : Follows R (ok x) (ok x') :=
  fun _ is => ⟨x', rfl, Library.ok_inj is ▸ alike⟩

/-- The same answer, on heaps that are the same. -/
private def Same (same : G → G → Prop) (x x' : X × G) : Prop := x.1 = x'.1 ∧ same x.2 x'.2

/-- The same answer and the same table. -/
private def SameTable (same : G → G → Prop) (x x' : Bool × G × Table T A) : Prop :=
  x.1 = x'.1 ∧ same x.2.1 x'.2.1 ∧ x.2.2 = x'.2.2

variable {heap : fictionet_net.iface.heap.Heap G A} {same : G → G → Prop} {g g' : G}

private theorem places_alike (alike : AnswerAlike heap same) (is : same g g') (clone : core.clone.Clone X) (n : Usize)
    (value : X) : Follows (Same same) (heap.places clone g n value) (heap.places clone g' n value) := by
  rintro ⟨_, _⟩ ran
  obtain ⟨h', ran', is'⟩ := alike.places is ran
  exact ⟨_, ran', rfl, is'⟩

private theorem grow_alike (alike : AnswerAlike heap same) (is : same g g') (table : Table T A) (places : Usize) :
    Follows (SameTable same) (heap.grow g table places) (heap.grow g' table places) := by
  rintro ⟨_, _, _⟩ ran
  obtain ⟨h', ran', is'⟩ := alike.grow is ran
  exact ⟨_, ran', rfl, is', rfl⟩

private theorem with_alike (alike : AnswerAlike heap same) (is : same g g') (first : X) (second : Option Y) :
    Follows (Same same) (fictionet_net.iface.heap.with heap g first second)
      (fictionet_net.iface.heap.with heap g' first second) := by
  unfold fictionet_net.iface.heap.with
  cases second with
  | none => exact .bind (fun _ ran => alike.give_back is ran) fun _ _ is => .done ⟨rfl, is⟩
  | some _ => exact .done ⟨rfl, is⟩

/-- One more part from the heap, and the rest with it. -/
private theorem Follows.join (alike : AnswerAlike heap same) {second second' : Result (Option Y × G)} {first : X}
    {rest : Option (X × Y) × G → Result (Option Z × G)} (part : Follows (Same same) second second')
    (left : ∀ h, rest (none, h) = ok (none, h))
    (go : ∀ {both h h'}, same h h' → Follows (Same same) (rest (some both, h)) (rest (some both, h'))) :
    Follows (Same same)
      (do let (part, h) ← second
          let both ← fictionet_net.iface.heap.with heap h first part
          rest both)
      (do let (part, h) ← second'
          let both ← fictionet_net.iface.heap.with heap h first part
          rest both) := by
  refine .bind part ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  refine .bind (with_alike alike is _ _) ?_
  rintro ⟨_ | both, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · rw [left, left]
    exact .done ⟨rfl, is⟩
  · exact go is

private theorem more_alike (alike : AnswerAlike heap same) (is : same g g') (table : Table T A) :
    Follows (SameTable same) (fictionet_net.iface.heap.more heap g table) (fictionet_net.iface.heap.more heap g' table) := by
  unfold fictionet_net.iface.heap.more
  refine .after fun full => ?_
  split
  · refine .after fun _ => .after fun one => ?_
    split
    · exact .done ⟨rfl, is, rfl⟩
    · refine .after fun _ => .bind (grow_alike alike is _ _) ?_
      rintro ⟨grown, h, now⟩ ⟨_, h', _⟩ ⟨rfl, is, rfl⟩
      cases grown
      · exact grow_alike alike is _ _
      · exact .done ⟨rfl, is, rfl⟩
  · exact .done ⟨rfl, is, rfl⟩

private theorem queue_alike (alike : AnswerAlike heap same) (is : same g g') (sizes : QueueSizes) :
    Follows (Same same) (fictionet_net.iface.owned.queue heap g sizes) (fictionet_net.iface.owned.queue heap g' sizes) := by
  unfold fictionet_net.iface.owned.queue
  refine .bind (places_alike alike is _ _ _) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  refine .join alike (places_alike alike is _ _ _) (fun _ => rfl) fun is => ?_
  exact .after fun _ => .done ⟨rfl, is⟩

private theorem udp_memory_alike (alike : AnswerAlike heap same) (is : same g g') (sizes : QueueSizes) :
    Follows (Same same) (fictionet_net.iface.owned.udp_memory heap g sizes) (fictionet_net.iface.owned.udp_memory heap g' sizes) := by
  unfold fictionet_net.iface.owned.udp_memory
  refine .bind (queue_alike alike is sizes) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  refine .join alike (queue_alike alike is sizes) (fun _ => rfl) fun is => ?_
  exact .done ⟨rfl, is⟩

private theorem udp_row_alike (alike : AnswerAlike heap same) (is : same g g') (sizes : QueueSizes) :
    Follows (Same same) (fictionet_net.iface.owned.udp_row heap g sizes) (fictionet_net.iface.owned.udp_row heap g' sizes) := by
  unfold fictionet_net.iface.owned.udp_row
  refine .bind (udp_memory_alike alike is sizes) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  · exact .after fun _ => .done ⟨rfl, is⟩

private theorem tcp_memory_alike (alike : AnswerAlike heap same) (is : same g g') (places : TcpPlaces) :
    Follows (Same same) (fictionet_net.iface.owned.tcp_memory heap g places)
      (fictionet_net.iface.owned.tcp_memory heap g' places) := by
  unfold fictionet_net.iface.owned.tcp_memory
  refine .bind (places_alike alike is _ _ _) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  refine .join alike (places_alike alike is _ _ _) (fun _ => rfl) fun is => ?_
  refine .join alike (places_alike alike is _ _ _) (fun _ => rfl) fun is => ?_
  refine .join alike (places_alike alike is _ _ _) (fun _ => rfl) fun is => ?_
  refine .join alike (places_alike alike is _ _ _) (fun _ => rfl) fun is => ?_
  exact .done ⟨rfl, is⟩

private theorem tcp_row_alike (alike : AnswerAlike heap same) (is : same g g') (places : TcpPlaces) :
    Follows (Same same) (fictionet_net.iface.owned.tcp_row heap g places)
      (fictionet_net.iface.owned.tcp_row heap g' places) := by
  unfold fictionet_net.iface.owned.tcp_row
  refine .bind (tcp_memory_alike alike is places) ?_
  rintro ⟨_ | _, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  · exact .done ⟨rfl, is⟩
  · exact .after fun _ => .done ⟨rfl, is⟩

/-- The same answer and the same two tables, of rows and of entries. -/
private def SameTables (same : G → G → Prop) (x x' : Bool × OnHeap X A G × Table Y A) : Prop :=
  ∃ h, x' = (x.1, { x.2.1 with heap := h }, x.2.2) ∧ same x.2.1.heap h

/-- A row goes in one table and an entry in the other. -/
private theorem push_alike (is : same g g') (rows : Table X A) (row : X) (entries : Table Y A) (entry : Y) :
    let push (g : G) := do
      let (pushed, rows) ← Table.push rows row
      let rowIn ← core.result.Result.is_ok pushed
      if rowIn then
        let (pushed, entries) ← Table.push entries entry
        let entryIn ← core.result.Result.is_ok pushed
        ok (entryIn, (⟨rows, g⟩ : OnHeap X A G), entries)
      else ok (false, ⟨rows, g⟩, entries)
    Follows (SameTables same) (push g) (push g') := by
  refine .after fun _ => .after fun rowIn => ?_
  cases rowIn
  · exact .done ⟨_, rfl, is⟩
  · exact .after fun _ => .after fun _ => .done ⟨_, rfl, is⟩

/-- Two tables that grow by what `make` gives, added in `last`. -/
private theorem tables_alike (alike : AnswerAlike heap same) {make : G → Result (Option X × G)}
    (makes : ∀ {g g'}, same g g' → Follows (Same same) (make g) (make g'))
    {last : Table X A → Table Y A → Option X × G → Result (Bool × OnHeap X A G × Table Y A)}
    {rows rows' : OnHeap X A G} {entries entries' : Table Y A} {grown : Bool} (is : same rows.heap g') :
    let grow (g : G) := do
      let (more, g, rows) ← fictionet_net.iface.heap.more heap g rows.table
      if more then
        let (more', g, entries) ← fictionet_net.iface.heap.more heap g entries
        if more' then
          let given ← make g
          last rows entries given
        else ok (false, ⟨rows, g⟩, entries)
      else ok (false, (⟨rows, g⟩ : OnHeap X A G), entries)
    grow rows.heap = ok (grown, rows', entries') →
    (∀ {rows entries row g g'}, same g g' →
      Follows (SameTables same) (last rows entries (row, g)) (last rows entries (row, g'))) →
    ∃ h, grow g' = ok (grown, { rows' with heap := h }, entries') ∧ same rows'.heap h := by
  intro grow run lasts
  suffices alike : Follows (SameTables same) (grow rows.heap) (grow g') by
    obtain ⟨_, ran, h, rfl, is⟩ := alike _ run
    exact ⟨h, ran, is⟩
  refine .bind (more_alike alike is _) ?_
  rintro ⟨_ | _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, is, rfl⟩
  · exact .done ⟨_, rfl, is⟩
  refine .bind (more_alike alike is _) ?_
  rintro ⟨_ | _, _, _⟩ ⟨_, _, _⟩ ⟨rfl, is, rfl⟩
  · exact .done ⟨_, rfl, is⟩
  refine .bind (makes is) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, is⟩
  exact lasts is

/-- **The tables of TCP grow alike on heaps that answer alike**: the same answer, and the same tables. -/
theorem grow_tcp_alike (alike : AnswerAlike heap same) {rows rows' : OnHeap HeapTcpRow A G}
    {entries entries' : Table sockets.TcpEntry A} {more : Bool}
    (is : same rows.heap g') (run : fictionet_net.iface.owned.grow_tcp heap rows entries = ok (more, rows', entries')) :
    ∃ h, fictionet_net.iface.owned.grow_tcp heap { rows with heap := g' } entries =
      ok (more, { rows' with heap := h }, entries') ∧ same rows'.heap h := by
  unfold fictionet_net.iface.owned.grow_tcp at run ⊢
  refine tables_alike (rows := rows) alike (fun is => tcp_row_alike alike is _) is run fun {_ _ row _ _} is => ?_
  cases row
  · exact .done ⟨_, rfl, is⟩
  · exact push_alike is _ _ _ _

/-- **The tables of UDP grow alike on heaps that answer alike**: the same answer, and the same tables. -/
theorem grow_udp_alike (alike : AnswerAlike heap same) {rows rows' : OnHeap HeapUdpRow A G}
    {entries entries' : Table sockets.UdpEntry A} {more : Bool}
    (is : same rows.heap g') (run : fictionet_net.iface.owned.grow_udp heap rows entries = ok (more, rows', entries')) :
    ∃ h, fictionet_net.iface.owned.grow_udp heap { rows with heap := g' } entries =
      ok (more, { rows' with heap := h }, entries') ∧ same rows'.heap h := by
  unfold fictionet_net.iface.owned.grow_udp at run ⊢
  refine tables_alike (rows := rows) alike (fun is => udp_row_alike alike is _) is run fun {_ _ row _ _} is => ?_
  cases row
  · exact .done ⟨_, rfl, is⟩
  · exact push_alike is _ _ _ _

#print axioms grow_udp_alike

end NetCalls
