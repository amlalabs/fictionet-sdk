import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OwedRing

/-! # What a call keeps of the host

`HostKept mem s₁ s`: the host `s` has the arena counts of `s₁` (`Fixed`), and what the layer below put
off in `s` was put off in `s₁`, at the same time (`PutOffAt`): a row between the same ends (`RowKept.mark`), and the
first reset TCP owes. And it is plain (`PlainHost`) if `s₁` was. Every call keeps it but `deferred`, which puts off,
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
in `t`, put off there if it is now, and plain now if it was there. -/
structure TableKept (t t' : Rw) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t
  ticks : placeTicks mem t' = placeTicks mem t
  runs : tablePlaces mem t' = tablePlaces mem t
  rows : ∀ i row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' i = ok (some row') →
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) ∧
      MarkKept row' row ∧ PlainKept row' row

/-- `owed` is the first reset TCP owes. -/
def FirstOwed (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop :=
  0 < s.owed_len.val ∧ ∃ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places ∧
    places.val[s.owed_start.val]? = some owed

/-- `owed` is a reset TCP owes. -/
def OwesReset (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop :=
  ∃ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok places ∧
    ∃ k < s.owed_len.val, places.val[(s.owed_start.val + k) % places.length]? = some owed

variable {mem} in
theorem FirstOwed.owes {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (first : FirstOwed mem s owed) : OwesReset mem s owed := by
  obtain ⟨some_, places, read, at_⟩ := first
  exact ⟨places, read, 0, some_, by rwa [Nat.add_zero, Nat.mod_eq_of_lt (List.getElem?_eq_some_iff.mp at_).1]⟩

/-- `owed` is the reset that is chosen: the first that was not put off, but for those behind
another to their address. -/
def ChosenOwed (s : Tcp M Bf Rn Rw Ow) (owed : Owed) : Prop :=
  ∃ lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst, OwedRing lw s ∧ ChosenReply lw s owed

variable {mem} in
theorem ChosenOwed.owes {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (chosen : ChosenOwed mem s owed) :
    OwesReset mem s owed :=
  let ⟨lw, _, reply⟩ := chosen
  ⟨_, lw.as_ref _, _, reply.below, reply.read⟩

variable {mem} in
theorem ChosenOwed.first_of_zero {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (chosen : ChosenOwed mem s owed)
    (zero : (TcpEffect.chosenOwed s).val = 0) : FirstOwed mem s owed := by
  obtain ⟨lw, ring, reply⟩ := chosen
  have read := reply.read
  rw [zero] at read
  exact ⟨Nat.zero_lt_of_lt reply.below, _, lw.as_ref _,
    by simpa [owedAt, ringAt, Nat.mod_eq_of_lt ring.start_lt] using read⟩

variable {mem} in
/-- While no reset is put off the first is chosen. -/
theorem ChosenOwed.first {s : Tcp M Bf Rn Rw Ow} {owed : Owed} (chosen : ChosenOwed mem s owed)
    (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8) : FirstOwed mem s owed :=
  chosen.first_of_zero (congrArg UScalar.val (TcpEffect.chosenOwed_first clear))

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

/-- What a call keeps of the host `s₁`. -/
structure HostKept (s₁ s : Tcp M Bf Rn Rw Ow) : Prop where
  table : TableKept mem s₁.rows s.rows
  owed : owedPlaces mem s = owedPlaces mem s₁
  time : ∀ {t}, PutOffAt t s → PutOffAt t s₁
  reset : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → (s₁.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
    ∀ owed, FirstOwed mem s₁ owed → FirstOwed mem s owed
  plain : PlainHost mem s₁ → PlainHost mem s

/-- The resets owed and what is put off are those of `s`, and the clock has not gone back. -/
structure SameOwed (s s' : Tcp M Bf Rn Rw Ow) : Prop where
  owed : s'.owed = s.owed
  start : s'.owed_start = s.owed_start
  len : s'.owed_len = s.owed_len
  mask : s'.deferred_mask = s.deferred_mask
  at_ : s'.deferred_at = s.deferred_at
  clock : s.clock.val ≤ s'.clock.val

variable {mem} {t₁ t t' : Rw} {s₁ s s' : Tcp M Bf Rn Rw Ow}

@[refl] theorem TableKept.refl (t : Rw) : TableKept mem t t := ⟨rfl, rfl, rfl, fun _ row read => ⟨row, read, .same rfl rfl, id⟩⟩

theorem TableKept.trans (h : TableKept mem t₁ t) (k : TableKept mem t t') : TableKept mem t₁ t' where
  count := k.count.trans h.count
  ticks := k.ticks.trans h.ticks
  runs := k.runs.trans h.runs
  rows i row' read :=
    let ⟨row, before, kept, plain⟩ := k.rows i row' read
    let ⟨row₁, first, keeps, plain₁⟩ := h.rows i row before
    ⟨row₁, first, kept.trans keeps, plain.trans plain₁⟩

/-- Nothing written back where `row_mut` read nothing. -/
theorem TableKept.none (laws : TcpStorageLaws mem) {i : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (none, back)) :
    TableKept mem t (back .none) := by
  rw [laws.rows.2.2.2 t i back hmut]

/-- A row written back that kept the row `row_mut` read. -/
theorem TableKept.some (laws : TcpStorageLaws mem) {i : Usize} {row row' : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (some row, back))
    (kept : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst row' row) : TableKept mem t (back (.some row')) where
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
      exact ⟨row, at_ ▸ before, kept.mark, kept.plain⟩
    · exact ⟨r, read, .same rfl rfl, id⟩

/-- What `row_mut` read, written back after a call that kept it. -/
theorem TableKept.back (laws : TcpStorageLaws mem) {i : Usize} {o o' : Option (conn.Conn Bf Rn)}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t i = ok (o, back))
    (kept : Option.Rel (fun a b => RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst b a) o o') : TableKept mem t (back o') := by
  cases kept with
  | none => exact .none laws hmut
  | some kept => exact .some laws hmut kept

theorem HostKept.refl (s : Tcp M Bf Rn Rw Ow) : HostKept mem s s :=
  ⟨.refl _, rfl, id, fun on => ⟨on, fun _ => id⟩, id⟩

/-- A host is plain whose table is kept, with the same resets. -/
theorem PlainHost.kept (plain : PlainHost mem s) (table : TableKept mem s.rows s'.rows) (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) : PlainHost mem s' where
  rows i row' read := have ⟨row, before, _, kept⟩ := table.rows i row' read; kept (plain.rows i row before)
  owed := by unfold OwesReset; rw [owed, start, len]; exact plain.owed

/-- The row that `row_mut` hands out is plain. -/
theorem PlainHost.slot (plain : PlainHost mem s) (laws : TcpStorageLaws mem) {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back)) :
    PlainRow row := by
  obtain ⟨_, _, read, again⟩ := laws.rows.1 s.rows i
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans slot)
  exact plain.rows i row read

/-- **The frame of `HostKept`**: the table kept, the resets owed and what is put off as they were. -/
theorem HostKept.of_frame (p : HostKept mem s₁ s) (table : TableKept mem s.rows s'.rows)
    (same : SameOwed s s' := by first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, le_rfl⟩
      | exact ⟨rfl, rfl, rfl, rfl, rfl, TcpLayerStepClock.clock_le_effNow _ _⟩
      | (rw [TcpLayerStepClock.stepped_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, TcpLayerStepClock.clock_le_effNow _ _⟩)
      | exact ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only; omega⟩) :
    HostKept mem s₁ s' where
  table := p.table.trans table
  owed := (owedPlaces_congr same.owed).trans p.owed
  time on := p.time ⟨same.mask ▸ on.1, same.at_ ▸ on.2.1, same.clock.trans on.2.2⟩
  reset := by unfold FirstOwed; rw [same.mask, same.owed, same.start, same.len]; exact p.reset
  plain was := (p.plain was).kept table same.owed same.start same.len

theorem HostKept.trans (h : HostKept mem s₁ s) (k : HostKept mem s s') : HostKept mem s₁ s' where
  table := h.table.trans k.table
  owed := k.owed.trans h.owed
  time := h.time ∘ k.time
  reset on :=
    let ⟨was, first⟩ := k.reset on
    let ⟨was₁, first₁⟩ := h.reset was
    ⟨was₁, fun owed => first owed ∘ first₁ owed⟩
  plain := k.plain ∘ h.plain

/-- Nothing is put off now. -/
theorem HostKept.cleared (table : TableKept mem s₁.rows s.rows) (owed : owedPlaces mem s = owedPlaces mem s₁)
    (mask : s.deferred_mask = 0#u8) (plain : PlainHost mem s₁ → PlainHost mem s) : HostKept mem s₁ s :=
  ⟨table, owed, fun on => (on.1 mask).elim, fun on => (on (by rw [mask, DEFERRED_OWED_eq]; decide)).elim, plain⟩

/-- **The frame of `Fixed`**: the row table kept, and the owed arena the same. -/
theorem Fixed.of_frame (p : Fixed mem s₁ s) (table : TableKept mem s.rows s'.rows) (owed : s'.owed = s.owed) :
    Fixed mem s₁ s' :=
  p.of_owed table.count (owedPlaces_congr owed) table.ticks table.runs

/-- A host that is kept has the arena counts. -/
theorem Fixed.kept (p : Fixed mem s₁ s) (kept : HostKept mem s s') : Fixed mem s₁ s' :=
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
