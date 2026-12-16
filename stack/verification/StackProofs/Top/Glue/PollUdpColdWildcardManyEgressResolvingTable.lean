import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingState
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

/-! # The table of a waiting wildcard, read without its lookup

`ColdWildcardManyResolvingBody.with_waits` is the frame for a change of nothing
but `wait_v6`. A proof can therefore read a resolving table as the old body on
the same table with those lookups taken off (`ready`), use the frames proved
there, and put the lookups back (`of_ready`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

@[simp] theorem ColdWildcardLookups.set_same (lookups : ColdWildcardLookups) (i : Usize)
    (l : ColdWildcardLookup) : lookups.set i l i = l := Function.update_self ..

theorem ColdWildcardLookups.set_other {lookups : ColdWildcardLookups} {i j : Usize}
    (l : ColdWildcardLookup) (other : j ≠ i) : lookups.set i l j = lookups j := Function.update_of_ne other ..

/-- The socket with its lookup taken off when `l` is one. -/
def ColdWildcardLookup.clear {U P : Type} (l : ColdWildcardLookup) (sock : Socket U P) : Socket U P :=
  match l with
  | .none => sock
  | _ => { sock with wait_v6 := .None }

theorem ColdWildcardLookup.clear_eq {U P : Type} (l : ColdWildcardLookup) (sock : Socket U P) :
    ∃ w, l.clear sock = { sock with wait_v6 := w } := by
  cases l <;> exact ⟨_, rfl⟩

section ColdWildcardManyResolvingTable

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `after` is `before` but for `wait_v6`. -/
structure UdpSameButWaits (mem : memory.Memory UM U P Rows Addr) (before after : Rows) : Prop where
  count : (uRowsRt mem).count after = (uRowsRt mem).count before
  row : ∀ i, ((uRowsRt mem).row before i = ok none ∧ (uRowsRt mem).row after i = ok none) ∨
    ∃ sock w, (uRowsRt mem).row before i = ok (some sock) ∧
      (uRowsRt mem).row after i = ok (some { sock with wait_v6 := w })

namespace UdpSameButWaits

variable {mem : memory.Memory UM U P Rows Addr} {before after : Rows}

theorem fwd (same_ : UdpSameButWaits mem before after) {i : Usize} {sock : Socket U P}
    (read : (uRowsRt mem).row before i = ok (some sock)) :
    ∃ w, (uRowsRt mem).row after i = ok (some { sock with wait_v6 := w }) := by
  rcases same_.row i with ⟨none_, _⟩ | ⟨old, w, here, there⟩
  · rw [none_] at read; cases Library.ok_inj read
  · obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans read)); exact ⟨w, there⟩

theorem back (same_ : UdpSameButWaits mem before after) {i : Usize} {sock : Socket U P}
    (read : (uRowsRt mem).row after i = ok (some sock)) :
    ∃ old w, (uRowsRt mem).row before i = ok (some old) ∧ sock = { old with wait_v6 := w } := by
  rcases same_.row i with ⟨_, none_⟩ | ⟨old, w, here, there⟩
  · rw [none_] at read; cases Library.ok_inj read
  · exact ⟨old, w, here, Option.some.inj (Library.ok_inj (read.symm.trans there))⟩

theorem none_back (same_ : UdpSameButWaits mem before after) {i : Usize}
    (read : (uRowsRt mem).row after i = ok none) : (uRowsRt mem).row before i = ok none := by
  rcases same_.row i with ⟨none_, _⟩ | ⟨old, w, _, there⟩
  · exact none_
  · rw [there] at read; cases Library.ok_inj read

end UdpSameButWaits

/-- Frame for a change of nothing but `wait_v6`, on rows whose first entry is a
wildcard. -/
theorem ColdWildcardManyResolvingBody.with_waits {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups lookups' : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {after : Rows}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (same_ : UdpSameButWaits mem s.rows after)
    (wild : ∀ i sock, (uRowsRt mem).row after i = ok (some sock) → coldWildcardAt tracked i 0 = true →
      sock.wait_v6 = (lookups' i).native)
    (others : ∀ i old sock, (uRowsRt mem).row s.rows i = ok (some old) →
      (uRowsRt mem).row after i = ok (some sock) → coldWildcardAt tracked i 0 = false →
      sock.wait_v6 = old.wait_v6)
    (lookupHead : ∀ i, lookups' i ≠ .none →
      ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6) :
    ColdWildcardManyResolvingBody mem c { s with rows := after } q ups n tagged tracked lookups' refusal := by
  have live : ∀ {i}, (∃ sock, (uRowsRt mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsRt mem).row after i = ok (some sock) :=
    fun ⟨_, read⟩ => let ⟨_, there⟩ := same_.fwd read; ⟨_, there⟩
  have hCount : (uRowsRt mem).count after = ok n := same_.count.trans b.count
  exact
  { b with
    count := hCount
    slots := (udpSlotCount_replace (uRowsRt mem) b.count hCount fun i _ =>
      ⟨fun ⟨_, read⟩ => let ⟨old, _, read', _⟩ := same_.back read; ⟨old, read'⟩, live⟩).trans b.slots
    ports := fun p => by
      rw [b.ports p]; constructor
      · rintro ⟨i, sk, hb, rfl⟩
        obtain ⟨w, there⟩ := same_.fwd hb.row
        exact ⟨i, _, ⟨hb.lt, there, hb.bound⟩, rfl⟩
      · rintro ⟨i, sk, hb, rfl⟩
        obtain ⟨old, w, read, rfl⟩ := same_.back hb.row
        exact ⟨i, old, ⟨hb.lt, read, hb.bound⟩, rfl⟩
    apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
      obtain ⟨oi, _, readI, rfl⟩ := same_.back hRi
      obtain ⟨oj, _, readJ, rfl⟩ := same_.back hRj
      exact b.apart i j oi oj hi hj readI readJ hPi hPj hNe
    report := by
      have old := b.report
      cases refusal with
      | none => exact old
      | some r => exact ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, live old.2.2.2.2⟩
    boot := boot_congr b.boot rfl
      (fun i sk _ read => let ⟨_, there⟩ := same_.fwd read; ⟨_, there, rfl, rfl, rfl, rfl⟩)
      (fun i sk _ read => by
        obtain ⟨old, w, read', rfl⟩ := same_.back read
        exact ⟨old, read', rfl, rfl, rfl, rfl⟩)
    present := fun t ht => ⟨(b.present t ht).1, live (b.present t ht).2⟩
    tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
    lookupHead := lookupHead
    heads := fun i sock inside read nonempty => by
      obtain ⟨old, w, here, rfl⟩ := same_.back read
      have head := b.heads i old inside here nonempty
      split at head
      · rename_i top
        rw [ite_eq_left top]; exact wild i _ read top
      · rename_i top
        rw [ite_eq_right top, others i old _ here read (Bool.not_eq_true _ ▸ top)]; exact head
    emptyRow := fun i inside read => b.emptyRow i inside (same_.none_back read)
    fifo := fun i sock inside read => by
      obtain ⟨old, w, here, rfl⟩ := same_.back read
      obtain ⟨handle, ⟨es, met, pay, rx⟩, tx⟩ := b.fifo i old inside here
      exact ⟨handle, RxQueue.socket ⟨es, met, pay, rx⟩ rfl rfl rfl rfl, tx⟩
    emptyReady := fun i sock inside read empty => by
      obtain ⟨old, w, here, rfl⟩ := same_.back read
      have top : coldWildcardAt tracked i 0 = false := by
        rw [← Bool.not_eq_true, coldWildcardAt_iff]
        rintro ⟨t, ht, rfl, pos⟩
        obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old inside here).tx
        obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
        have len := tx.view.len
        rw [pos] at at_
        have : old.tx.len = 0#usize := empty
        rw [this] at len
        cases es with
        | nil => cases at_
        | cons _ _ => simp at len
      rw [others i old _ here read top]
      exact b.emptyReady i old inside here empty }

/-- `p` is the state `s` with every lookup of `lookups` taken off its row. -/
structure UdpLookupsCleared (mem : memory.Memory UM U P Rows Addr) (lookups : ColdWildcardLookups)
    (s p : UdpState) : Prop where
  frame : p = { s with rows := p.rows }
  count : (uRowsRt mem).count p.rows = (uRowsRt mem).count s.rows
  row : ∀ i, (uRowsRt mem).row p.rows i = do
    let place ← (uRowsRt mem).row s.rows i
    ok (place.map (lookups i).clear)
  waits : ∀ i sock, lookups i ≠ .none → (uRowsRt mem).row s.rows i = ok (some sock) →
    sock.wait_v6 = (lookups i).native

namespace UdpLookupsCleared

variable {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}
variable {s p : Udp UM U P Rows Addr}

theorem choice (cleared : UdpLookupsCleared mem lookups s p) :
    p.chosen = s.chosen ∧ p.send_error = s.send_error := by
  rw [cleared.frame]; exact ⟨rfl, rfl⟩

theorem fwd (cleared : UdpLookupsCleared mem lookups s p) {i : Usize} {sock : Socket U P}
    (read : (uRowsRt mem).row s.rows i = ok (some sock)) :
    (uRowsRt mem).row p.rows i = ok (some ((lookups i).clear sock)) := by
  rw [cleared.row, read, Std.bind_ok, Option.map_some]

theorem none_fwd (cleared : UdpLookupsCleared mem lookups s p) {i : Usize}
    (read : (uRowsRt mem).row s.rows i = ok none) : (uRowsRt mem).row p.rows i = ok none := by
  rw [cleared.row, read, Std.bind_ok, Option.map_none]

theorem back (cleared : UdpLookupsCleared mem lookups s p) {i : Usize} {sock : Socket U P}
    (read : (uRowsRt mem).row p.rows i = ok (some sock)) :
    ∃ old, (uRowsRt mem).row s.rows i = ok (some old) ∧ sock = (lookups i).clear old := by
  rw [cleared.row] at read
  obtain ⟨place, old, read⟩ := Library.bind_ok_inv read
  cases place with
  | none => cases Library.ok_inj read
  | some sk => exact ⟨sk, old, (Option.some.inj (Library.ok_inj read)).symm⟩

theorem none_back (cleared : UdpLookupsCleared mem lookups s p) {i : Usize}
    (read : (uRowsRt mem).row p.rows i = ok none) : (uRowsRt mem).row s.rows i = ok none := by
  rw [cleared.row] at read
  obtain ⟨place, old, read⟩ := Library.bind_ok_inv read
  cases place with
  | none => exact old
  | some sk => cases Library.ok_inj read

/-- A row with no lookup of its own is the same in both. -/
theorem same_row (rows : RowsOk (uRowsRt mem)) (cleared : UdpLookupsCleared mem lookups s p)
    {i : Usize} (idle : lookups i = .none) :
    (uRowsRt mem).row p.rows i = (uRowsRt mem).row s.rows i := by
  obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
  rw [cleared.row, idle, acc.row]
  cases o <;> simp [ColdWildcardLookup.clear]

theorem sameButWaits (rows : RowsOk (uRowsRt mem)) (cleared : UdpLookupsCleared mem lookups s p) :
    UdpSameButWaits mem s.rows p.rows ∧ UdpSameButWaits mem p.rows s.rows := by
  refine ⟨⟨cleared.count, fun i => ?_⟩, ⟨cleared.count.symm, fun i => ?_⟩⟩ <;>
  · obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
    cases o with
    | none => first
      | exact .inl ⟨acc.row, cleared.none_fwd acc.row⟩
      | exact .inl ⟨cleared.none_fwd acc.row, acc.row⟩
    | some sock =>
      obtain ⟨w, eq⟩ := (lookups i).clear_eq sock
      have there := cleared.fwd acc.row
      rw [eq] at there
      first
      | exact .inr ⟨sock, w, acc.row, there⟩
      | exact .inr ⟨_, sock.wait_v6, there, acc.row⟩

/-- Native rows can be written one place at a time, so the cleared state exists. -/
theorem exists_ (rows : RowsOk (uRowsRt mem)) {n : Usize} (count : (uRowsRt mem).count s.rows = ok n)
    (waits : ∀ i sock, lookups i ≠ .none → (uRowsRt mem).row s.rows i = ok (some sock) →
      sock.wait_v6 = (lookups i).native) : ∃ p, UdpLookupsCleared mem lookups s p := by
  have steps : ∀ k, k ≤ n.val → ∃ after, (uRowsRt mem).count after = (uRowsRt mem).count s.rows ∧
      ∀ i : Usize, (uRowsRt mem).row after i = (do
        let place ← (uRowsRt mem).row s.rows i
        ok (place.map fun sock => if i.val < k then (lookups i).clear sock else sock)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s.rows, rfl, fun i => ?_⟩
      obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
      rw [acc.row]; cases o <;> simp
    | succ k ih =>
      intro le
      obtain ⟨mid, midCount, midRow⟩ := ih (by omega)
      obtain ⟨at_, atVal⟩ : ∃ at_ : Usize, at_.val = k :=
        ⟨Usize.ofNatCore k (by have := n.hBounds; scalar_tac), by simp⟩
      obtain ⟨o, back, acc⟩ := rows.law.agree mid at_
      have here := midRow at_
      rw [acc.row] at here
      obtain ⟨place, old, here⟩ := Library.bind_ok_inv here.symm
      cases place with
      | none =>
        refine ⟨mid, midCount, fun i => ?_⟩
        rw [midRow]
        by_cases eq : i = at_
        · subst eq; simp [old]
        · have : i.val ≠ k := fun h => eq (UScalar.eq_of_val_eq (h.trans atVal.symm))
          simp only [show i.val < k ↔ i.val < k + 1 by omega]
      | some sock =>
        obtain rfl := Library.ok_inj here
        have written := rows.law.write mid at_ _ back acc.row_mut ((lookups at_).clear sock)
        refine ⟨_, written.count.trans midCount, fun i => ?_⟩
        rw [written.rows]
        by_cases eq : i = at_
        · subst eq; rw [old]; simp [atVal]
        · have : i.val ≠ k := fun h => eq (UScalar.eq_of_val_eq (h.trans atVal.symm))
          rw [ite_eq_right eq, midRow]
          simp only [show i.val < k ↔ i.val < k + 1 by omega]
  obtain ⟨after, afterCount, afterRow⟩ := steps n.val (le_refl _)
  refine ⟨{ s with rows := after }, rfl, afterCount, fun i => ?_, waits⟩
  rw [afterRow]
  by_cases inside : i.val < n.val
  · simp only [ite_eq_left inside]
  · simp [rows.past s.rows n i count (Nat.le_of_not_gt inside)]

end UdpLookupsCleared

/-- A row with a lookup is the row of a tracked IPv6 wildcard at index 0, and its
native socket reads that lookup. -/
theorem ColdWildcardManyResolvingBody.waiting {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal) {i : Usize}
    {sock : Socket U P} (waits : lookups i ≠ .none) (read : (uRowsRt mem).row s.rows i = ok (some sock)) :
    sock.wait_v6 = (lookups i).native := by
  obtain ⟨t, ht, rfl, pos, _⟩ := b.lookupHead i waits
  have inside := (b.present t ht).1
  have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
    obtain ⟨es, met, pay, tx⟩ := (b.fifo _ sock inside read).tx
    obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
    have len := tx.view.len
    rw [pos] at at_
    rw [empty] at len
    cases es with
    | nil => cases at_
    | cons _ _ => simp at len
  have head := b.heads _ sock inside read nonempty
  rwa [ite_eq_left (coldWildcardAt_iff.mpr ⟨t, ht, rfl, pos⟩)] at head

/-- The old body of the table with the lookups taken off. -/
theorem ColdWildcardManyResolvingBody.ready {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsRt mem)) {c : Cfg} {s p : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (cleared : UdpLookupsCleared mem lookups s p) :
    ColdWildcardManyBody mem c p q ups n tagged tracked refusal := by
  rw [cleared.frame, ← coldWildcardManyResolvingBody_none_iff]
  refine b.with_waits (cleared.sameButWaits rows).1 (fun i sock read top => ?_)
    (fun i old sock here read top => ?_) (fun _ h => (h rfl).elim)
  · obtain ⟨old, here, rfl⟩ := cleared.back read
    obtain ⟨t, ht, rfl, pos⟩ := coldWildcardAt_iff.mp top
    have inside := (b.present t ht).1
    have nonempty : old.tx.len ≠ 0#usize := fun empty => by
      obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old inside here).tx
      obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
      have len := tx.view.len
      rw [pos] at at_
      rw [empty] at len
      cases es with
      | nil => cases at_
      | cons _ _ => simp at len
    have head := b.heads _ old inside here nonempty
    rw [ite_eq_left top] at head
    cases l : lookups t.occ.slot with
    | none => rw [l] at head; exact head
    | resolving _ | failed _ => rfl
  · obtain ⟨old', here', rfl⟩ := cleared.back read
    obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans here'))
    cases l : lookups i with
    | none => rfl
    | resolving _ | failed _ =>
      obtain ⟨t, ht, slot, pos, _⟩ := b.lookupHead i (by rw [l]; intro h; cases h)
      rw [coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩] at top; cases top

/-- The old body gives the resolving one once the lookups are put back. -/
theorem ColdWildcardManyBody.of_ready {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsRt mem)) {c : Cfg} {s p : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c p q ups n tagged tracked refusal)
    (cleared : UdpLookupsCleared mem lookups s p)
    (lookupHead : ∀ i, lookups i ≠ .none →
      ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6) :
    ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal := by
  have state : s = { p with rows := s.rows } := by rw [cleared.frame]
  rw [state]
  have read_ : ∀ {i sock}, (uRowsRt mem).row s.rows i = ok (some sock) → lookups i = .none →
      (uRowsRt mem).row p.rows i = ok (some sock) := fun read idle => by
    rw [cleared.same_row rows idle]; exact read
  refine (coldWildcardManyResolvingBody_none_iff.mpr b).with_waits (cleared.sameButWaits rows).2
    (fun i sock read top => ?_) (fun i old sock here read top => ?_) lookupHead
  · cases l : lookups i with
    | none =>
      have here := read_ read l
      obtain ⟨t, ht, rfl, pos⟩ := coldWildcardAt_iff.mp top
      have inside := (b.present t ht).1
      have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
        obtain ⟨es, met, pay, tx⟩ := (b.fifo _ sock inside here).tx
        obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
        have len := tx.view.len
        rw [pos] at at_
        rw [empty] at len
        cases es with
        | nil => cases at_
        | cons _ _ => simp at len
      have head := b.heads _ sock inside here nonempty
      rw [ite_eq_left top] at head
      exact head
    | resolving _ | failed _ => rw [← l]; exact cleared.waits i sock (by rw [l]; intro h; cases h) read
  · cases l : lookups i with
    | none => rw [Option.some.inj (Library.ok_inj ((read_ read l).symm.trans here))]
    | resolving _ | failed _ =>
      obtain ⟨t, ht, slot, pos, _⟩ := lookupHead i (by rw [l]; intro h; cases h)
      rw [coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩] at top; cases top

end ColdWildcardManyResolvingTable

#print axioms ColdWildcardManyResolvingBody.with_waits
#print axioms UdpLookupsCleared.exists_
#print axioms ColdWildcardManyResolvingBody.ready
#print axioms ColdWildcardManyBody.of_ready

end StackGlue.Poll
