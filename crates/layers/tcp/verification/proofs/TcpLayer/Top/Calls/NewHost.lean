import TcpLayer.Lemmas.Reads.NewTotal

/-! # The host `Tcp::new` gives

`new_is`: the host a run of `Tcp::new` gave. Its table has as many places as the one it was given, every connection in
it is closed, keeps nothing of an earlier one and lies on the memory it came with, and the host has the caller's key and
places for owed resets, with no reset, report, offer or lesson waiting, and no text without its time. `new_host`: when
the arenas fit the configuration, there is such a host. `new_refuses`: when they do not fit, the answer is `None`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- `row` is closed and keeps nothing of a connection, on the memory of `was`, whose buffers `bR` reads. -/
structure RowCleared (bR : core.convert.AsRef Bf (Slice U8)) (was row : conn.Conn Bf Rn) : Prop where
  state : row.incarnation.state = .Closed
  resend : row.incarnation.resend = .No
  wake : row.incarnation.timers.wake = seq.FAR
  cold_mask : row.incarnation.cold_mask = 0#u8
  no_urgent : row.incarnation.send_cold.urgent_active = false
  no_advice : row.incarnation.retrans.negative_advice_owed = false
  last_keep_alive : row.incarnation.last_keep_alive = seq.FAR
  next_rtt_config : row.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  orphaned : row.orphaned = false
  owes : row.owes = false
  changed : row.changed = false
  now : row.now = 0#u64
  reset : row.reset = .None
  generation : row.generation = 0#u64
  reports : row.reports = conn.Reports.EMPTY
  receive : ∃ octets, bR.as_ref was.recv_buffer.storage = ok octets ∧
    row.recv_buffer = { was.recv_buffer with size := Slice.len octets, start := 0#usize, len := 0#usize }
  send : ∃ octets, bR.as_ref was.send_buffer.storage = ok octets ∧
    row.send_buffer = { was.send_buffer with size := Slice.len octets, start := 0#usize, len := 0#usize }
  early : row.early.rows = was.early.rows
  scoreboard : row.sacked.rows = was.sacked.rows
  flights : row.flight.arena = was.flight.arena

/-- The host `s` that `Tcp::new` gives for `arenas` and `key`. -/
structure NewHost (mem : memory.Memory M Bf Rn Rw Ow) (arenas : memory.Arenas M Bf Rn Rw Ow) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) : Prop where
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count arenas.rows
  rows : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
    ∃ was, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i = ok (some was) ∧
      RowCleared mem.coreconvertAsRefSelf_BufferSliceU8Inst was row
  /-- Rows made from the same row are the same. -/
  alike : ∀ i j one two, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some one) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some two) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row arenas.rows j → one = two
  owed : s.owed = arenas.owed
  key : s.key = key
  owed_len : s.owed_len = 0#usize
  cookies : s.cookies = none
  cookie_sent_at : s.cookie_sent_at = none
  generation : s.generation = 0#u64
  turn : s.turn = 0#usize
  prepared : s.prepared = .Nothing
  reports_owed : s.reports_owed = false
  too_big : s.too_big = none
  micros : s.micros = 0#u64
  deferred_mask : s.deferred_mask = 0#u8
  text_untimed : s.text_untimed = false
  clock : s.clock = 0#u64

private theorem rowCleared_of_reset {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {was row : conn.Conn Bf Rn} (run : conn.Conn.reset_closed_in_place bR bM eR eM was = ok row) :
    RowCleared bR was row := by
  rw [conn.Conn.reset_closed_in_place_eq] at run
  obtain ⟨_, empty, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, send, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, receive, run⟩ := Library.bind_ok_inv run
  have send := TcpEffect.ring_reset_run send
  have receive := TcpEffect.ring_reset_run receive
  simp only [TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq, bind_ok] at run
  cases Library.ok_inj run
  rw [conn.Incarnation.EMPTY_eq] at empty
  obtain ⟨_, -, empty⟩ := Library.bind_ok_inv empty
  obtain ⟨_, -, empty⟩ := Library.bind_ok_inv empty
  cases Library.ok_inj empty
  constructor <;> first | rfl | assumption | simp only [conn.Timers.NONE_eq, conn.SendCold.EMPTY_eq, conn.RetransLimits.DEFAULT_eq]

/-- What a run of `Tcp::new` gave. -/
theorem new_is {mem : memory.Memory M Bf Rn Rw Ow}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) {config : memory.Config}
    {arenas : memory.Arenas M Bf Rn Rw Ow} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow}
    (made : Tcp.new mem config arenas key = ok (some s)) : NewHost mem arenas key s := by
  obtain ⟨⟨n, counted, -⟩, -, -, ⟨table, reset, rfl⟩⟩ := (TcpEffect.Tcp.new_some _ _ _ _ _).mp made
  obtain ⟨after, cleared⟩ := TcpLayerTopStart.reset_rows_spec rows counted reset
  have cleared i row (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some row)) :=
    cleared i (not_le.mp fun past => nomatch Library.ok_inj (read.symm.trans (rows.2.2.1 table n i after past))) row read
  exact
    { count := after.trans counted.symm
      rows := fun i row read => (cleared i row read).imp fun _ => And.imp_right rowCleared_of_reset
      alike := fun i j one two readOne readTwo same => by
        obtain ⟨_, was, clear⟩ := cleared i one readOne
        obtain ⟨_, was', clear'⟩ := cleared j two readTwo
        cases Library.ok_inj (was.symm.trans (same.trans was'))
        exact Library.ok_inj (clear.symm.trans clear')
      owed := rfl, key := rfl, owed_len := rfl, cookies := rfl, cookie_sent_at := rfl, generation := rfl, turn := rfl
      prepared := rfl, reports_owed := rfl, too_big := rfl, micros := rfl, deferred_mask := rfl, text_untimed := rfl
      clock := rfl }

/-- `Tcp::new` gives a host when the arenas fit the configuration. -/
theorem new_host {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (counts : Counts mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    (fits : Fits mem config arenas) (key : Std.Array U8 32#usize) :
    ∃ s, Tcp.new mem config arenas key = ok (some s) ∧ NewHost mem arenas key s := by
  obtain ⟨o, made, some_iff⟩ := new_answers laws counts config arenas key
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp (some_iff.mpr fits)
  exact ⟨s, made, new_is laws.rows made⟩

/-- `Tcp::new` answers `None` when the arenas do not fit the configuration. -/
theorem new_refuses {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (counts : Counts mem) {config : memory.Config} {arenas : memory.Arenas M Bf Rn Rw Ow}
    (unfit : ¬ Fits mem config arenas) (key : Std.Array U8 32#usize) :
    Tcp.new mem config arenas key = ok none := by
  obtain ⟨o, made, some_iff⟩ := new_answers laws counts config arenas key
  cases o with
  | none => exact made
  | some _ => exact absurd (some_iff.mp rfl) unfit

end TcpTop
