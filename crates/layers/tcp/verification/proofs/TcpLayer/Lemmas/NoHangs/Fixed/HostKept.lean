import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OwedRing

/-! # What a call keeps of the host

`HostKept mem scope s₁ s`: the host `s` has the arena counts of `s₁` (`Fixed`), and what the layer below put
off in `s` was put off in `s₁`, at the same time (`PutOffAt`): a row between the same ends (`RowKept.mark`), and a
reset (`PutOffReset`). It is plain (`PlainHost`) if `s₁` was, and a row that has a peer has the initial number it had, or one that
the call chose by its clock (`callSeat`). Every call keeps it but `deferred`, which puts off,
and the setting that offers ECN.

* `TableKept`: what a write-back of `row_mut` keeps of the row table, from what the row keeps
  (`TableKept.some`, `TableKept.none`, `TableKept.back`);
* `HostKept.of_frame`: the frame, for a call that writes the table alone;
* `host_walk`: walks a call's `do` block to its exits, each the host the fact is about with at most a
  row written back (`host_close`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpRowKept
open TcpLayerSackInv (tablePlaces tablePlaces_some)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The table `t'` has the places of `t` and the sizes of each, and each of its rows was in its place
in `t`, put off there if it is now, plain now if it was there, and with the number it had there or one of `seat`. -/
structure TableKept (seat : Seat) (t t' : Rw) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t
  ticks : placeTicks mem t' = placeTicks mem t
  runs : tablePlaces mem t' = tablePlaces mem t
  rows : ∀ i row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' i = ok (some row') →
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) ∧
      MarkKept row' row ∧ PlainKept row' row ∧ NumberKept seat row' row

/-- `owed` is the first reset TCP owes. -/
def FirstOwed (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop :=
  0 < s.owed_len.val ∧ ∃ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places ∧
    places.val[s.owed_start.val]? = some owed

/-- `owed` is the reset `nth` from the first that TCP owes, if it owes so many. -/
def OwedNth (s : Tcp M Bf Rn Rw Ow) (nth : Nat) (owed : Owed) : Prop :=
  ∃ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places ∧
    places.val[(s.owed_start.val + nth) % places.length]? = some owed

variable {mem} in
theorem owedNth_iff {s : Tcp M Bf Rn Rw Ow} {nth : Nat} {owed : Owed}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst) :
    OwedNth mem s nth owed ↔ owedAt lw s nth = some owed := by
  refine ⟨fun ⟨_, read, at_⟩ => ?_, fun at_ => ⟨_, lw.as_ref _, at_⟩⟩
  obtain rfl := Library.ok_inj ((lw.as_ref s.owed).symm.trans read)
  exact at_

/-- `owed` is a reset TCP owes. -/
def OwesReset (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop := ∃ nth < s.owed_len.val, OwedNth mem s nth owed

variable {mem} in
theorem FirstOwed.nth {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (first : FirstOwed mem s owed) : OwedNth mem s 0 owed := by
  obtain ⟨_, places, read, at_⟩ := first
  exact ⟨places, read, by rwa [Nat.add_zero, Nat.mod_eq_of_lt (List.getElem?_eq_some_iff.mp at_).1]⟩

variable {mem} in
theorem FirstOwed.owes {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (first : FirstOwed mem s owed) : OwesReset mem s owed :=
  ⟨0, first.1, first.nth⟩

/-- The queue of the resets owed lies in its storage, and the chosen place is one of its places or the next. -/
structure QueueStands (s : Tcp M Bf Rn Rw Ow) : Prop where
  inside : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places →
    s.owed_start.val < places.length ∧ s.owed_len.val ≤ places.length
  chosen : (TcpEffect.chosenOwed s).val ≤ s.owed_len.val

variable {mem} in
theorem QueueStands.ring {s : Tcp M Bf Rn Rw Ow} (stands : QueueStands mem s)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst) :
    OwedRing lw s :=
  let ⟨start_lt, len_le⟩ := stands.inside _ (lw.as_ref _)
  ⟨start_lt, len_le⟩

variable {mem} in
theorem QueueStands.of_ring {s : Tcp M Bf Rn Rw Ow}
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    (ring : OwedRing lw s) (chosen : (TcpEffect.chosenOwed s).val ≤ s.owed_len.val) : QueueStands mem s where
  inside places read := by
    obtain rfl := Library.ok_inj ((lw.as_ref s.owed).symm.trans read)
    exact ⟨ring.start_lt, ring.len_le⟩
  chosen := chosen

/-- `owed` is a reset that the layer below put off: it stands before the chosen place, and none before it goes to its remote
address. One behind another to its address was not offered. -/
def PutOffReset (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop :=
  ∃ nth < (TcpEffect.chosenOwed s).val, OwedNth mem s nth owed ∧
    ∀ earlier < nth, ∀ other, OwedNth mem s earlier other →
      TcpLayerTop.remoteAddrOf other.ends.network ≠ TcpLayerTop.remoteAddrOf owed.ends.network

/-- The resets put off in `s'` were put off in `s`, if the queue of `s` stood. -/
def ResetsKept (s s' : Tcp M Bf Rn Rw Ow) : Prop :=
  QueueStands mem s → QueueStands mem s' ∧ ∀ owed, PutOffReset mem s' owed → PutOffReset mem s owed

variable {mem} in
theorem ResetsKept.trans {s₁ s s' : Tcp M Bf Rn Rw Ow} (h : ResetsKept mem s₁ s) (k : ResetsKept mem s s') :
    ResetsKept mem s₁ s' := fun stands =>
  have ⟨stands, was⟩ := h stands
  have ⟨stands', now⟩ := k stands
  ⟨stands', fun owed => was owed ∘ now owed⟩

variable {mem} in
/-- Those before the chosen place stayed where they were. -/
theorem ResetsKept.of_places {s s' : Tcp M Bf Rn Rw Ow} (chosen : TcpEffect.chosenOwed s' = TcpEffect.chosenOwed s)
    (places : QueueStands mem s → QueueStands mem s' ∧
      ∀ nth < (TcpEffect.chosenOwed s).val, ∀ owed, OwedNth mem s' nth owed ↔ OwedNth mem s nth owed) :
    ResetsKept mem s s' := fun stands =>
  have ⟨stands', same⟩ := places stands
  ⟨stands', fun owed ⟨nth, before, here, alone⟩ =>
    have before := chosen ▸ before
    ⟨nth, before, (same nth before owed).mp here, fun earlier lt other there =>
      alone earlier lt other ((same earlier (lt.trans before) other).mpr there)⟩⟩

/-- `owed` is the reset that is chosen: the first that was not put off, but for those behind
another to their address. -/
def ChosenOwed (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop :=
  ∃ lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst, OwedRing lw s ∧ ChosenReply lw s owed

variable {mem} in
theorem ChosenOwed.owes {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (chosen : ChosenOwed mem s owed) :
    OwesReset mem s owed :=
  let ⟨lw, _, reply⟩ := chosen
  ⟨_, reply.below, (owedNth_iff lw).mpr reply.read⟩

variable {mem} in
theorem ChosenOwed.at_clock {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (chosen : ChosenOwed mem s owed)
    (clock : U64) : ChosenOwed mem { s with clock } owed :=
  let ⟨lw, ring, reply⟩ := chosen
  ⟨lw, ⟨ring.start_lt, ring.len_le⟩, ⟨reply.below, reply.read, reply.alone⟩⟩

/-- No row offers or uses ECN, no reset owed has a mark of it, and no hop limit that TCP names is zero. -/
structure PlainHost (s : Tcp M Bf Rn Rw Ow) : Prop where
  rows : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) → PlainRow row
  owed : ∀ reset, OwesReset mem s reset → PlainSend reset.tos reset.hop_limit

/-- The layer below put something off at `t`, and TCP's clock has not moved on since. -/
def PutOffAt (t : Nat) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.deferred_mask ≠ 0#u8 ∧ s.deferred_at.val = t ∧ s.clock.val ≤ t

/-- What chooses an initial number is that of `s`, and the clock has not gone back. -/
structure SameChoice (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  key : s'.key = s.key
  micros : s'.micros = s.micros
  cookies : s'.cookies = s.cookies
  clock : s.clock.val ≤ s'.clock.val

/-- What a call may do to initial sequence numbers: choose one, no earlier than `start`, open a connection, send a segment, and
take a SYN. -/
structure Scope where
  start : Nat
  opens : Prop
  sends : Prop
  takes : Prop

/-- A call of which nothing is known. -/
def Scope.any : Scope := ⟨0, True, True, True⟩

/-- The initial numbers a call from `s₁` to `s` may choose: the clock's at a time from its start to the end
of the call. A host that has a key for cookies may seat the connection of one. -/
def callSeat (scope : Scope) (s₁ s : Tcp M Bf Rn Rw Ow) : Seat where
  numbers ends time number := ∃ now, scope.start ≤ now.val ∧ now.val ≤ s.clock.val ∧
    (Seat.clock s₁.key s₁.micros now).numbers ends time number
  opens := scope.opens
  cookies := s₁.cookies ≠ none
  sends := scope.sends
  takes := scope.takes

/-- What a call keeps of the host `s₁`, if it does no more to initial numbers than `scope` allows. -/
structure HostKept (scope : Scope) (s₁ s : Tcp M Bf Rn Rw Ow) : Prop where
  table : TableKept mem (callSeat scope s₁ s) s₁.rows s.rows
  choice : SameChoice s₁ s
  owed : owedPlaces mem s = owedPlaces mem s₁
  time : ∀ {t}, PutOffAt t s → PutOffAt t s₁
  reset : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → (s₁.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ ResetsKept mem s₁ s
  plain : PlainHost mem s₁ → PlainHost mem s

/-- The resets owed, what is put off and what chooses a number are those of `s`, and the clock has not gone back. -/
structure SameOwed (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  owed : s'.owed = s.owed
  start : s'.owed_start = s.owed_start
  len : s'.owed_len = s.owed_len
  mask : s'.deferred_mask = s.deferred_mask
  behind : s'.owed_behind = s.owed_behind
  at_ : s'.deferred_at = s.deferred_at
  choice : SameChoice s s'

variable {mem} {seat seat' : Seat} {scope : Scope} {t₁ t t' : Rw} {s₁ s s' : Tcp M Bf Rn Rw Ow}

@[refl] theorem SameChoice.refl (s : Tcp M Bf Rn Rw Ow) : SameChoice s s := ⟨rfl, rfl, rfl, le_rfl⟩

theorem SameChoice.trans (h : SameChoice s₁ s) (k : SameChoice s s') : SameChoice s₁ s' :=
  ⟨k.key.trans h.key, k.micros.trans h.micros, k.cookies.trans h.cookies, h.clock.trans k.clock⟩

/-- A longer call may choose what a part of it may. -/
theorem callSeat_first (k : SameChoice s s') : (callSeat scope s₁ s).Within (callSeat scope s₁ s') :=
  ⟨fun _ _ _ ⟨now, from_, upTo, chosen⟩ => ⟨now, from_, upTo.trans k.clock, chosen⟩, id, id, id, id, id⟩

theorem callSeat_last (h : SameChoice s₁ s) : (callSeat scope s s').Within (callSeat scope s₁ s') :=
  ⟨fun _ _ _ ⟨now, from_, upTo, chosen⟩ => ⟨now, from_, upTo, h.key ▸ h.micros ▸ chosen⟩, id, h.cookies.symm.trans_ne, id, id, id⟩

/-- The clock's number at a time of the call. -/
theorem callSeat_clock (h : SameChoice s₁ s) {now : U64} (from_ : scope.start ≤ now.val) (upTo : now.val ≤ s'.clock.val) :
    (Seat.clock s.key s.micros now).Within (callSeat scope s₁ s') :=
  ⟨fun _ _ _ chosen => ⟨now, from_, upTo, h.key ▸ h.micros ▸ chosen⟩, False.elim, False.elim, False.elim, id, False.elim⟩

/-- The same of an arrival, which may take a SYN. -/
theorem callSeat_arrives (h : SameChoice s₁ s) {now : U64} (from_ : scope.start ≤ now.val) (upTo : now.val ≤ s'.clock.val)
    (takes : scope.takes) : (Seat.clock s.key s.micros now).taking.Within (callSeat scope s₁ s') :=
  { callSeat_clock h from_ upTo with takes := fun _ => takes }

@[refl] theorem TableKept.refl (t : Rw) : TableKept mem seat t t :=
  ⟨rfl, rfl, rfl, fun _ row read => ⟨row, read, .same rfl rfl, id, .same rfl⟩⟩

theorem TableKept.mono (h : TableKept mem seat t t') (more : seat.Within seat') :
    TableKept mem seat' t t' := { h with
  rows i row' read := let ⟨row, before, kept, plain, number⟩ := h.rows i row' read; ⟨row, before, kept, plain, number.mono more⟩ }

theorem TableKept.trans (h : TableKept mem seat t₁ t) (k : TableKept mem seat t t') : TableKept mem seat t₁ t' where
  count := k.count.trans h.count
  ticks := k.ticks.trans h.ticks
  runs := k.runs.trans h.runs
  rows i row' read :=
    let ⟨row, before, kept, plain, number⟩ := k.rows i row' read
    let ⟨row₁, first, keeps, plain₁, number₁⟩ := h.rows i row before
    ⟨row₁, first, kept.trans keeps, plain.trans plain₁, number.trans number₁⟩

/-- Nothing written back where `row_mut` read nothing. -/
theorem TableKept.none (laws : TcpStorageLaws mem) {i : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back)) :
    TableKept mem seat t (back .none) := by
  rw [laws.rows.2.2.2 t i back hmut]

/-- A row written back that kept the row `row_mut` read. -/
theorem TableKept.some (laws : TcpStorageLaws mem) {i : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (some row, back))
    (kept : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst seat row' row) : TableKept mem seat t (back (.some row')) where
  count := count_some laws hmut row'
  ticks := ticks_some laws hmut kept.storage
  runs := tablePlaces_some laws hmut kept.runs
  rows u r read := by
    obtain ⟨_, _, before, again⟩ := laws.rows.1 t i
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans hmut)
    rw [(laws.rows.2.1 t i row back hmut row').2 u] at read
    split at read
    · next at_ =>
      obtain rfl := Option.some.inj (Library.ok_inj read)
      exact ⟨row, at_ ▸ before, kept.mark, kept.plain, kept.number⟩
    · exact ⟨r, read, .same rfl rfl, id, .same rfl⟩

/-- What `row_mut` read, written back after a call that kept it. -/
theorem TableKept.back (laws : TcpStorageLaws mem) {i : Usize} {o o' : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back))
    (kept : Option.Rel (fun a b => RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst seat b a) o o') : TableKept mem seat t (back o') := by
  cases kept with
  | none => exact .none laws hmut
  | some kept => exact .some laws hmut kept

/-- The place written back as `row_mut` read it. -/
theorem TableKept.unwritten (laws : TcpStorageLaws mem) {i : Usize} {o : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back)) :
    TableKept mem seat t (back o) := by
  cases o with
  | none => exact .none laws hmut
  | some => exact .some laws hmut (.same rfl rfl rfl)

theorem HostKept.refl (s : Tcp M Bf Rn Rw Ow) : HostKept mem scope s s :=
  ⟨.refl _, .refl _, rfl, id, fun on => ⟨on, fun stands => ⟨stands, fun _ => id⟩⟩, id⟩

/-- The queue stays as it is. -/
theorem ResetsKept.of_same (mask : s'.deferred_mask &&& DEFERRED_OWED = s.deferred_mask &&& DEFERRED_OWED := by rfl)
    (behind : s'.owed_behind = s.owed_behind := by rfl) (owed : s'.owed = s.owed := by rfl)
    (start : s'.owed_start = s.owed_start := by rfl) (len : s'.owed_len = s.owed_len := by rfl) : ResetsKept mem s s' := by
  have chosen := TcpEffect.chosenOwed_congr mask behind
  refine .of_places chosen fun ⟨inside, low⟩ => ⟨⟨?_, ?_⟩, fun _ _ _ => ?_⟩
  · rw [owed, start, len]; exact inside
  · rw [chosen, len]; exact low
  · unfold OwedNth; rw [owed, start]

/-- A host is plain whose table is kept, with the same resets. -/
theorem PlainHost.kept (plain : PlainHost mem s) (table : TableKept mem seat s.rows s'.rows) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) : PlainHost mem s' where
  rows i row' read := have ⟨row, before, _, kept, _⟩ := table.rows i row' read; kept (plain.rows i row before)
  owed := by unfold OwesReset OwedNth; rw [owed, start, len]; exact plain.owed

/-- The row that `row_mut` hands out is plain. -/
theorem PlainHost.slot (plain : PlainHost mem s) (laws : TcpStorageLaws mem) {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back)) :
    PlainRow row := by
  obtain ⟨_, _, read, again⟩ := laws.rows.1 s.rows i
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans slot)
  exact plain.rows i row read

/-- **The frame of `HostKept`**: the table kept, the resets owed and what is put off as they were. -/
theorem HostKept.of_frame (p : HostKept mem scope s₁ s) (table : TableKept mem (callSeat scope s₁ s') s.rows s'.rows)
    (same : SameOwed s s' := by first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, le_rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, TcpLayerStepClock.clock_le_effNow _ _⟩
      | (rw [TcpLayerStepClock.stepped_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, TcpLayerStepClock.clock_le_effNow _
          _⟩)
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp only; omega⟩) :
    HostKept mem scope s₁ s' where
  table := (p.table.mono (callSeat_first same.choice)).trans table
  choice := p.choice.trans same.choice
  owed := (owedPlaces_congr same.owed).trans p.owed
  time on := p.time ⟨same.mask ▸ on.1, same.at_ ▸ on.2.1, same.choice.clock.trans on.2.2⟩
  reset := by
    have kept := ResetsKept.of_same (mem := mem) (by rw [same.mask]) same.behind same.owed same.start same.len
    rw [same.mask]
    exact fun on => (p.reset on).imp_right fun was => was.trans kept
  plain was := (p.plain was).kept table same.owed same.start same.len

theorem HostKept.trans (h : HostKept mem scope s₁ s) (k : HostKept mem scope s s') : HostKept mem scope s₁ s' where
  table := (h.table.mono (callSeat_first k.choice)).trans (k.table.mono (callSeat_last h.choice))
  choice := h.choice.trans k.choice
  owed := k.owed.trans h.owed
  time := h.time ∘ k.time
  reset on :=
    let ⟨was, first⟩ := k.reset on
    let ⟨was₁, first₁⟩ := h.reset was
    ⟨was₁, first₁.trans first⟩
  plain := k.plain ∘ h.plain

/-- Nothing is put off now. -/
theorem HostKept.cleared (table : TableKept mem (callSeat scope s₁ s) s₁.rows s.rows) (choice : SameChoice s₁ s)
    (owed : owedPlaces mem s = owedPlaces mem s₁)
    (mask : s.deferred_mask = 0#u8) (plain : PlainHost mem s₁ → PlainHost mem s) : HostKept mem scope s₁ s :=
  ⟨table, choice, owed, fun on => (on.1 mask).elim, fun on => (on (by rw [mask, DEFERRED_OWED_eq]; decide)).elim, plain⟩

/-- **The frame of `Fixed`**: the row table kept, and the owed arena the same. -/
theorem Fixed.of_frame (p : Fixed mem s₁ s) (table : TableKept mem seat s.rows s'.rows) (owed : s'.owed = s.owed) :
    Fixed mem s₁ s' :=
  p.of_owed table.count (owedPlaces_congr owed) table.ticks table.runs

/-- A host that is kept has the arena counts. -/
theorem Fixed.kept (p : Fixed mem s₁ s) (kept : HostKept mem .any s s') : Fixed mem s₁ s' :=
  p.of_owed kept.table.count kept.owed kept.table.ticks kept.table.runs

end TcpLayerNoHangs

set_option hygiene false in
/-- Close an exit of a walk: the state is the host `hq` is about, with at most a row written back where
`row_mut` read it (a hypothesis in context), that row kept (`kept_facts`). -/
macro "host_close" : tactic => `(tactic| first
  | exact hq
  | exact hq.of_frame (.refl _)
  | exact hq.of_frame (.some laws (by with_reducible assumption) (by kept_auto))
  | exact hq.of_frame (.none laws (by with_reducible assumption))
  | exact hq.of_frame (.back laws (by with_reducible assumption)
      (by first | exact .none | exact .some (.same rfl rfl rfl) | (subst_vars; first
        | exact .none | exact .some (.same rfl rfl rfl) | exact .some (by kept_auto)))))

set_option hygiene false in
/-- Walk `h : <do block> = ok r` to its exits and close each with `host_close`;
`step` is tried first at every point, for the calls the walk must not enter. -/
macro "host_walk_with " step:tacticSeq : tactic => `(tactic| (
  repeat' (first
    | $step
    | (have hp := Library.ok_pair_inj h; obtain ⟨-, rfl⟩ := hp); host_close
    | (have hp := Library.ok_inj h; subst hp); host_close
    | with_reducible (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs
    | with_reducible (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (simp only [Aeneas.Std.uncurry_apply_pair] at h)
    | (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨-, h⟩ | ⟨-, h⟩)
    | (have hb := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := hb); split_pairs
    | (split at h)
    | (dsimp only at h))))

/-- Walk `h : <do block> = ok r` to its exits and close each with `host_close`. -/
macro "host_walk" : tactic => `(tactic| host_walk_with fail)
