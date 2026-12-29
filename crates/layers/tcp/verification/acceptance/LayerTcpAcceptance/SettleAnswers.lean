import LayerTcpAcceptance.ReleaseMutants
import LayerTcpAcceptance.HeapStorage
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec

/-! # What `Tcp::settle` must answer

`net` asks `Tcp::settle` whether the place of a closed connection is over, before it gives the place
to another one. RFC 9293 has no such call. What it fixes is what must not be lost by it: a connection
leaves the host only by one of its own ends (3.10.4, 3.10.5, 3.10.7, 3.10.8), its user is told of that
end (3.6, MUST-12), and an aborted connection sends its reset (3.10.5).

`SettleAnswers takes settle` is the release theorem's statement (`ReleaseWith`) with these rules on
the settlement `settle`, in every state the calls reach and under every reading of its log:

* `true` exactly when no `Unsettled` cause holds, so `false` is an answer only with a cause;
* `false` changes nothing;
* after `true`, a call on a name of the place is answered "connection does not exist";
* no connection of the log is ended by a request for resources (`NothingReclaimed`): this host has no
  call that makes one, and with the event allowed a log could end a connection nothing ended.

`SettledGone` and `NothingReclaimed` are rules about our own call and our own host, not RFC 9293's; they
stand beside `tcpForm` in `settleForm`.

`SettleAnswers tcpTakes Tcp.settle` is what must be proved. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## The place, as the log tells it -/

/-- A connection of the place `slot` is not CLOSED (RFC 9293 3.10.4: "i.e., TCB does not exist"): one
of its names holds a TCB or is in LISTEN. -/
def PlaceOpen (cs : Nat → List (Inc Msg)) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ nm ∈ names (toHostLog (project l)), nameRow nm = slot ∧
    recordAt cs (toHostLog (project l)) nm ≠ ⟨[], []⟩

/-- A report to the user of a connection of the place is not pulled yet. -/
def ReportWaits (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ reports, pendingReports (project l) = some reports ∧ ∃ r ∈ reports, nameRow r.1 = slot

/-- The place owes the reset of an aborted connection, and the host's `ring` places for resets are
all taken. -/
def ResetStuck (ring : Nat) (l : List TcpSettleEv) (slot : Nat) : Prop :=
  ∃ owed, owedState (project l) = some owed ∧ (∃ r ∈ owed.aborts, nameRow r.1 = slot) ∧
    ring ≤ owed.replies.length

/-- Why the place `slot` is not over; `filled` says whether the place holds a row. -/
inductive Unsettled (cs : Nat → List (Inc Msg)) (filled : Bool) (ring : Nat) (l : List TcpSettleEv)
    (slot : Nat) : Prop where
  | noRow (empty : filled = false)
  | open_ (still : PlaceOpen cs l slot)
  | report (waits : ReportWaits l slot)
  | reset (stuck : ResetStuck ring l slot)

/-- After a settlement answered `true`, every call on a name of its place is answered "connection
does not exist" (RFC 9293 3.10.2 to 3.10.6, CLOSED STATE). -/
def SettledGone (l : List TcpSettleEv) : Prop :=
  ∀ before e after, l = before ++ .base e :: after →
    ∀ nm ask answer, SettledBefore before (project before).length nm →
      .call nm ask ∈ e.above → .user nm answer ∈ e.up → answer = .refused .connectionDoesNotExist

/-- No connection ends because a resource manager asked for it (`Entry.reclaimed`, RFC 6429 1). -/
def NothingReclaimed (l : List TcpSettleEv) : Prop :=
  ∀ nm x t, .conn nm x ∈ toHostLog (project l) → x.ev ≠ .entry (.reclaimed t)

/-- `tcpForm` over logs in which `NothingReclaimed` and `SettledGone` hold. -/
noncomputable def settleForm (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) :=
  let base := tcpForm config key cookieKey deviceMtu
  { base with Allowed := fun l => base.Allowed l ∧ NothingReclaimed l ∧ SettledGone l }

/-- The log `l` of a host started from `c`, read as the connection logs `cs`. -/
def Reads {M Bf Rn Rw Ow : Type} (c : TcpInit M Bf Rn Rw Ow) (l : List TcpSettleEv)
    (cs : Nat → List (Inc Msg)) : Prop :=
  HostReads (tcpLocalConfigOf c.config.receive_bytes c.deviceMtu.val) c.key 0 tcpEndpointConfig
    (toHostLog (project l)) cs (c.cookieKey.map TcpLayerCookieTag.keyTag)

/-! ## The statement -/

/-- The layer `takes` with the settlement `settle` meets RFC 9293, and `settle` answers as the head
of this file says. -/
def SettleAnswers
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ c, MeetsRfc (takes mem) (settlesBy mem c.deviceMtu.val (settle mem))
          (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
          TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
          (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val)) ∧
        ∀ s l h, Rel c s l h → ∀ slot did s', settle mem s slot = ok (did, s') →
          (did = false → s' = s) ∧
          ∀ row ring,
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok row →
            mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok ring →
            ∀ cs, Reads c l cs → (did = true ↔ ¬ Unsettled cs row.isSome ring.val.length l slot.val)

/-! ## Wrong settlements -/

/-- Nothing happened yet: a log with no event has a reading. -/
theorem reads_nil {M Bf Rn Rw Ow : Type} (c : TcpInit M Bf Rn Rw Ow) :
    ∃ cs, Reads c [] cs := by
  obtain ⟨cs, reads, -⟩ := HostForm.form_finished_nil (Message := Msg)
    (cfgOf := tcpLocalConfigOf c.config.receive_bytes c.deviceMtu.val) (secret := c.key) (tolPpm := 0)
    (cfg := tcpEndpointConfig) (cookies := c.cookieKey.map TcpLayerCookieTag.keyTag)
  exact ⟨cs, reads⟩

/-- Before the first call only a place without a row is unsettled. -/
private theorem unsettled_nil {cs : Nat → List (Inc Msg)} {filled : Bool} {ring slot : Nat}
    (cause : Unsettled cs filled ring [] slot) : filled = false := by
  cases cause with
  | noRow empty => exact empty
  | open_ still => obtain ⟨nm, inside, -⟩ := still; cases inside
  | report waits =>
    obtain ⟨reports, none_, r, inside, -⟩ := waits
    obtain rfl : reports = [] := (Option.some.inj none_).symm
    cases inside
  | reset stuck =>
    obtain ⟨owed, none_, ⟨r, inside, -⟩, -⟩ := stuck
    obtain rfl : owed = OwedState.empty := (Option.some.inj none_).symm
    cases inside

/-- A settlement that always answers `true` is refused: it says so of a place that holds no
row. -/
theorem settle_yes_refused : ¬ SettleAnswers tcpTakes (fun _ s _ => ok (true, s)) := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨cs, reads⟩ := reads_nil topInit
  have answered := ((meets topInit).2 topHost [] [] start 0#usize true topHost rfl).2
    none (sl1 owedRst) rfl rfl cs reads
  exact answered.mp rfl (.noRow rfl)

/-- A new host has as many places as its arena. -/
private theorem new_count {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (made : Tcp.new mem config arenas key = ok (some s))
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
  rw [TcpEffect.Tcp.new_eq] at made
  obtain ⟨_, -, made⟩ := Library.bind_ok_inv made
  split at made
  · cases Library.ok_inj made
  obtain ⟨_, -, made⟩ := Library.bind_ok_inv made
  obtain ⟨m, counted', made⟩ := Library.bind_ok_inv made
  obtain rfl := Library.ok_inj (counted.symm.trans counted')
  split at made
  · cases Library.ok_inj made
  obtain ⟨_, -, made⟩ := Library.bind_ok_inv made
  dsimp only at made
  split at made
  · cases Library.ok_inj made
  obtain ⟨_, -, made⟩ := Library.bind_ok_inv made
  split at made
  · obtain ⟨table, reset, made⟩ := Library.bind_ok_inv made
    obtain rfl := Option.some.inj (Library.ok_inj made)
    exact (TcpLayerTopStart.reset_rows_spec laws.rows counted reset).1
  · cases Library.ok_inj made

private theorem heap_count (rows : alloc.vec.Vec HeapRow) :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok (Slice.len rows.slice) := by
  have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
    ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows >>= fun s => ok (Slice.len s)) := rfl
  rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows = ok rows.slice from rfl,
    bind_tc_ok]

private theorem heap_row (rows : alloc.vec.Vec HeapRow) (at_ : Usize) :
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ = ok rows.slice[at_]? := by
  have read : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows at_ =
    ((alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows >>=
      fun s => core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s at_) := rfl
  rw [read, show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice HeapRow).as_ref rows = ok rows.slice from rfl,
    bind_tc_ok]
  rfl

/-- `net`'s vector host has one place, and a row in it. -/
theorem heap_first_row : ∃ s row, startTcp heapMem heapInit = ok (some s) ∧
    heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok (some row) := by
  obtain ⟨s, made⟩ := heap_gives_host
  have counted : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows =
      ok (Slice.len heapArenas.rows.slice) := by
    have given := made
    unfold startTcp at given
    obtain ⟨o, new, given⟩ := Library.bind_ok_inv given
    cases o with
    | none => cases Library.ok_inj given
    | some s₀ =>
      have unkeyed : heapInit.cookieKey = none := rfl
      have placed : Tcp.set_device_mtu heapMem s₀ heapInit.deviceMtu.val =
          ok { s₀ with device_mtu := heapInit.deviceMtu.val } := rfl
      simp only [unkeyed, placed, bind_ok] at given
      obtain rfl := Option.some.inj (Library.ok_inj given)
      exact new_count (s := s₀) heap_laws new (heap_count heapArenas.rows)
  have one : s.rows.slice.val.length = 1 := by
    have same := congrArg UScalar.val (Library.ok_inj ((heap_count s.rows).symm.trans counted))
    rw [Slice.len_val, Slice.len_val, Slice.length, Slice.length, heapArenas, Slice.from_val] at same
    exact same
  obtain ⟨row, alone⟩ := List.length_eq_one_iff.mp one
  refine ⟨s, row, made, (heap_row s.rows 0#usize).trans (congrArg ok ?_)⟩
  show s.rows.slice.val[(0#usize : Usize).val]? = some row
  rw [alone]; rfl

/-- A settlement that always answers `false` is refused: the place of a new host is free. -/
theorem settle_no_refused : ¬ SettleAnswers tcpTakes (fun _ s _ => ok (false, s)) := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim heapMem heap_laws heap_counts
  obtain ⟨s, row, made, found⟩ := heap_first_row
  obtain ⟨o, given, start⟩ := starts heapInit
  have start := start s (Library.ok_inj (given.symm.trans made))
  obtain ⟨cs, reads⟩ := reads_nil heapInit
  obtain ⟨ring, -, held, -⟩ := heap_laws.owed s.owed
  have answered := ((meets heapInit).2 s [] [] start 0#usize false s rfl).2 (some row) ring found held cs reads
  exact absurd (answered.mpr fun cause => nomatch unsettled_nil cause) (by decide)

end TcpLayerAcceptance
