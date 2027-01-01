import LayerTcpAcceptance.HeapStorage
import LayerTcpAcceptance.ReleaseMutants
import LayerTcpAcceptance.SettleAnswers
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec

/-! # Settlements that `SettleAnswers` refuses

A `Tcp::settle` or a `Tcp::refit` that always answers `true` (`settle_yes_refused`, `refit_yes_refused`), and one that
always answers `false` (`settle_no_refused`, `refit_no_refused`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- Nothing happened yet: a log with no event has a reading. -/
theorem reads_nil {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) :
    ∃ cs, Reads mem c [] cs := by
  obtain ⟨cs, reads, -⟩ := HostForm.form_finished_nil (Message := Msg)
    (cfgOf := tcpNamedConfigOf (c.host mem).receive_bytes c.deviceMtu.val) (secret := c.key) (tolPpm := 0)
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

/-- The settlements, on a host that holds no row, do not answer `true`. -/
private theorem no_row_settled {settle : Settle} {refit : Refit} (claim : SettleAnswers tcpTakes settle refit) (did : Bool)
    (s' : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed)) :
    (settle topMem topHost 0#usize = ok (did, s') → did ≠ true) ∧
      ∀ replacement sizes,
        MemoryHas topMem replacement.receive replacement.send replacement.early replacement.scoreboard sizes →
        refit topMem topHost 0#usize replacement = ok (did, s') → did ≠ true := by
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨cs, reads⟩ := reads_nil topMem topInit
  have wrong {sizes} (answer : SettlementAnswer topMem topInit topHost [] 0#usize sizes did s') : did ≠ true :=
    fun yes => ((answer.2 none (sl1 owedRst) rfl rfl cs reads).mp yes).1.elim (fun settled => settled (.noRow rfl))
      fun ⟨_, _, inside, _⟩ => nomatch inside
  obtain ⟨settled, refitted⟩ := (meets topMemoryOf topInit).2 topHost [] [] start 0#usize did s'
  exact ⟨fun run => wrong (settled run), fun replacement sizes has run => wrong (refitted replacement sizes has run)⟩

/-- A `Tcp::settle` that always answers `true` is refused: it says so of a place that holds no
row. -/
theorem settle_yes_refused : ¬ SettleAnswers tcpTakes (fun _ s _ => ok (true, s)) Tcp.refit := fun claim =>
  (no_row_settled claim true topHost).1 rfl rfl

/-- So is a `Tcp::refit` that always answers `true`. -/
theorem refit_yes_refused : ¬ SettleAnswers tcpTakes Tcp.settle (fun _ s _ _ => ok (true, s)) := fun claim =>
  (no_row_settled claim true topHost).2
    { receive := .new _, send := .new _, early := .new _, scoreboard := .new _, flights := .new _ }
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩ rfl rfl

/-- A new host has as many places as its arena. -/
private theorem new_count {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (made : Tcp.new mem config arenas key = ok (some s))
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows = ok n) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
  obtain ⟨-, -, -, _, reset, rfl⟩ := (TcpEffect.Tcp.new_some ..).mp made
  exact (TcpLayerTopStart.reset_rows_spec laws.rows counted reset).1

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

/-- The settlements, on a new host with one place, answer `true` for it, with other memory if its buffers are not too
long. -/
theorem new_place_settled {settle : Settle} {refit : Refit} (claim : SettleAnswers tcpTakes settle refit)
    {s row} (made : startTcp heapMem heapInit = ok (some s))
    (found : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows 0#usize = ok (some row)) (did : Bool)
    (s' : Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed)) :
    (settle heapMem s 0#usize = ok (did, s') → did = true) ∧
      ∀ replacement sizes,
        MemoryHas heapMem replacement.receive replacement.send replacement.early replacement.scoreboard sizes →
        BuffersFit (some sizes) → refit heapMem s 0#usize replacement = ok (did, s') → did = true := by
  obtain ⟨Rel, starts, meets⟩ := claim heapMem heap_laws heap_counts
  obtain ⟨o, given, start⟩ := starts heapInit
  have start := start s (Library.ok_inj (given.symm.trans made))
  obtain ⟨cs, reads⟩ := reads_nil heapMem heapInit
  obtain ⟨ring, -, held, -⟩ := heap_laws.owed s.owed
  have right {sizes} (answer : SettlementAnswer heapMem heapInit s [] 0#usize sizes did s') (fits : BuffersFit sizes) :
      did = true :=
    (answer.2 (some row) ring found held cs reads).mpr ⟨.inl fun cause => (nomatch unsettled_nil cause), fits⟩
  obtain ⟨settled, refitted⟩ := (meets heapMemoryOf heapInit).2 s [] [] start 0#usize did s'
  exact ⟨fun run => right (settled run) trivial,
    fun replacement sizes has fits run => right (refitted replacement sizes has run) fits⟩

/-- A `Tcp::settle` that always answers `false` is refused: the place of a new host is free. -/
theorem settle_no_refused : ¬ SettleAnswers tcpTakes (fun _ s _ => ok (false, s)) Tcp.refit := fun claim =>
  have ⟨s, _, made, found⟩ := heap_first_row
  nomatch (new_place_settled claim made found false s).1 rfl

/-- So is a `Tcp::refit` that always answers `false`. -/
theorem refit_no_refused : ¬ SettleAnswers tcpTakes Tcp.settle (fun _ s _ _ => ok (false, s)) := fun claim =>
  have ⟨s, _, made, found⟩ := heap_first_row
  nomatch (new_place_settled claim made found false s).2
    { receive := ⟨.new _⟩, send := ⟨.new _⟩, early := ⟨.new _⟩, scoreboard := ⟨.new _⟩, flights := ⟨.new _⟩ }
    ⟨0#usize, 0#usize, 0#usize, 0#usize⟩ ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩
    ⟨Nat.zero_le _, Nat.zero_le _⟩ rfl

end TcpLayerAcceptance
