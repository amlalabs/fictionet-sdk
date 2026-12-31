import StackProofs.Lemmas.TcpPlacesOf
import StackProofs.Top.Glue.PollReturnsTcpClose
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptionsReach
import StackProofs.Top.Glue.PollTcpTableReadyAdd
import TcpLayer.Top.Calls.MemoryMut

/-! # `add_tcp` returns while the table counts its named sockets, and `options` while the stored
times fit

`add_tcp` adds one to the count of named sockets. The count is that of the entries with a tag, and the entry it takes was
free and has none, so the sum fits. `TcpEntriesCounted` says it, and
`TcpTableSettingsFit` that every stored number of milliseconds fits a `Duration`. `PublicReached`
carries neither. `PollReturnsTcpTable` shows that every public call keeps both. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

private theorem tag_of_returns (set generation : U32) : ∃ tag, sockets.tag_of set generation = ok tag := by
  unfold sockets.tag_of
  simp only [lift, Std.bind_ok]
  obtain ⟨_, shifts, _, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := UScalar.cast .U64 set) (y := 32#i32) (by decide) (by decide))
  simp only [shifts, Std.bind_ok]
  exact ⟨_, rfl⟩

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {table : p.TcpTable} {at_ : Usize}

/-- A free row takes a name. -/
private theorem name_returns (counted : TcpEntriesCounted p.tcp table)
    (free : sockets.tcp.TcpSockets.free p.tcp table at_ = ok true) :
    ∃ r, sockets.tcp.TcpSockets.name p.tcp table at_ = ok r := by
  obtain ⟨entries, read, tags, untagged⟩ := counted.read
  obtain ⟨_, again, whether⟩ := StackEffect.tcpSockets_free_iff (table := table) (at_ := at_) read
  cases Library.ok_inj (free.symm.trans again)
  obtain ⟨e, here, state, young⟩ := whether.mp rfl
  obtain ⟨_, back, read', lent, -⟩ := p.storage.tcpEntries table.entries
  cases Library.ok_inj (read.symm.trans read')
  have room : table.count.val < entries.val.length := by
    rw [tags]
    refine Nat.lt_of_le_of_ne List.countP_le_length fun all => ?_
    have tagged := List.countP_eq_length.mp all e (List.mem_of_getElem? ((slice_getElem?_eq_val _ _).symm.trans here))
    exact of_decide_eq_true tagged (untagged at_ e here (by rw [state]; nofun))
  have most : entries.val.length ≤ Usize.max := entries.property
  obtain ⟨count, counts, -⟩ := Library.ok_of_spec (Usize.add_spec (x := table.count) (y := 1#usize) (by
    change table.count.val + 1 ≤ Usize.max; omega))
  obtain ⟨generation, ages, -⟩ := Library.ok_of_spec (U32.add_spec (x := e.generation) (y := 1#u32) (by
    have young : e.generation.val < core.num.U32.MAX.val := young
    simp only [core.num.U32.MAX, U32.rMax] at young
    scalar_tac))
  obtain ⟨tag, tagIs⟩ := tag_of_returns table.set generation
  obtain ⟨row, width⟩ : ∃ row, sockets.row_u32 at_ = ok row := by
    unfold sockets.row_u32
    simp only [lift, Std.bind_ok]
    split <;> exact ⟨_, rfl⟩
  unfold sockets.tcp.TcpSockets.name
  simp only [lent, core.slice.Slice.get_mut, here, width, ages, tagIs, counts, Std.bind_ok, uncurry_apply_pair]
  cases row <;> exact ⟨_, rfl⟩

/-- A free row is given memory, or none, and then a name. -/
private theorem given_returns (memory_ : TcpTableLive p m table) (counted : TcpEntriesCounted p.tcp table)
    (free : sockets.tcp.TcpSockets.free p.tcp table at_ = ok true) (buffers : sockets.layout.TcpBuffers) :
    ∃ places given rows, sockets.layout.TcpPlaces.at_open buffers = ok places ∧
      p.tcp.row_memory table.host.rows places = ok (given, rows) ∧ ∀ new, given = some new →
        ∃ did next, fictionet_layer_tcp.Tcp.refit p.tcp.fictionet_layer_tcpmemoryMemoryInst { table.host with rows } at_ new =
          ok (did, next) ∧ ∃ r, sockets.tcp.TcpSockets.name p.tcp { table with host := next } at_ = ok r := by
  obtain ⟨_, _, places, -⟩ := StackEffect.tcpPlaces_at_open buffers
  obtain ⟨given, rows, brought, same, has, -⟩ := p.storage.tcpMemory.rowMemory table.host.rows _
  refine ⟨_, given, rows, places, brought, fun new is => ?_⟩
  have live : TcpTableLive p m { table with host := { table.host with rows } } :=
    memory_.ran (opens := fun _ => False) ⟨⟨[], .rows same (.nil _)⟩, .inl rfl, rfl⟩
  obtain ⟨did, next, refit⟩ := live.refit at_ (has new is)
  exact ⟨did, next, refit, name_returns (table := { table with host := next }) ⟨counted.read⟩ free⟩

/-- What is left of `fitted_row` once it has its row. -/
local macro "row_given " given:ident : tactic => `(tactic| (
  obtain ⟨_, new, _, places, brought, fits⟩ := $given
  simp only [places, TcpTop.memory_mut_eq, brought, Std.bind_ok, uncurry_apply_pair]
  cases new with
  | none => exact ⟨_, _, rfl, nofun⟩
  | some new =>
    obtain ⟨did, _, refit, named⟩ := fits new rfl
    simp only [refit, Std.bind_ok, uncurry_apply_pair]
    cases did with
    | false => exact ⟨_, _, rfl, nofun⟩
    | true => exact ⟨_, _, rfl, fun _ is => by cases is; exact named⟩))

theorem TcpTableLive.add_returns (live : TcpTableLive p m table) (sized : StackEffect.TcpTableSized p.tcp table)
    (counted : TcpEntriesCounted p.tcp table) (buffers : sockets.layout.TcpBuffers) :
    ∃ r, sockets.tcp.TcpSockets.add p.tcp table buffers = ok r := by
  have laws := p.storage.tcpLayer
  obtain ⟨rows, _, many, read, -⟩ := id sized
  have rowsRead := (StackEffect.tcpSockets_rows_eq table).trans many
  obtain ⟨atOpen, whether⟩ := p.storage.tcpMemory.atOpen
  unfold sockets.tcp.TcpSockets.add
  cases atOpen with
  | false =>
    obtain ⟨found, looked, -⟩ := StackEffect.tcpSockets_free_row_spec laws rowsRead read
      ⟨buffers.receive_bytes, buffers.send_bytes⟩
    simp only [whether, sockets.layout.TcpBuffers.sizes, looked, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
    cases found with
    | none => exact ⟨_, rfl⟩
    | some at_ => exact name_returns counted (StackEffect.free_of_free_row laws sized looked)
  | true =>
    suffices fits : ∃ found after, sockets.tcp.TcpSockets.fitted_row p.tcp table buffers = ok (found, after) ∧
        ∀ row, found = some row → ∃ r, sockets.tcp.TcpSockets.name p.tcp after row = ok r by
      obtain ⟨found, after, fitted, named⟩ := fits
      simp only [whether, fitted, Std.bind_ok, ↓reduceIte, uncurry_apply_pair]
      cases found with
      | none => exact ⟨_, rfl⟩
      | some row => exact named row rfl
    obtain ⟨found, looked, -⟩ := StackEffect.tcpSockets_free_row_spec laws rowsRead read ⟨0#usize, 0#usize⟩
    simp only [sockets.tcp.TcpSockets.fitted_row, rowsRead, looked, Std.bind_ok]
    rcases found with _ | at_
    · obtain ⟨more, larger, ran, grown⟩ := StackEffect.tcpSockets_grow_exact laws.rows p.storage.tcpMemory whether many
      simp only [ran, Std.bind_ok, uncurry_apply_pair]
      cases more with
      | false => exact ⟨_, _, rfl, nofun⟩
      | true =>
        have given := given_returns (live.grown grown) (counted.grown p.storage.tcpEntries grown)
          (StackEffect.free_of_grown sized grown rowsRead) buffers
        row_given given
    · have given := given_returns live counted (StackEffect.free_of_free_row laws sized looked) buffers
      row_given given

theorem PublicReached.addTcp_returns (reached : PublicReached p before m)
    (sized : StackEffect.TcpTableSized p.tcp before.sockets.tcp) (counted : TcpEntriesCounted p.tcp before.sockets.tcp)
    (buffers : sockets.layout.TcpBuffers) : (PublicAsk.addTcp buffers : PublicAsk p).Returns before := by
  obtain ⟨⟨answer, table⟩, run⟩ := reached.tcpLive.add_returns sized counted buffers
  exact ⟨answer, { before.sockets with tcp := table }, StackEffect.add_tcp_iff.mpr ⟨run, rfl⟩⟩

theorem PublicAsk.tcpOptions_returns (fit : TcpTableSettingsFit p.tcp before.sockets.tcp) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) : (PublicAsk.tcpOptions handle minted : PublicAsk p).Returns before := by
  obtain ⟨answer, run, _⟩ := fit.options_returns p.storage.tcpEntries handle
  exact ⟨answer, run⟩

#print axioms PublicReached.addTcp_returns
#print axioms PublicAsk.tcpOptions_returns

end StackGlue.Poll
