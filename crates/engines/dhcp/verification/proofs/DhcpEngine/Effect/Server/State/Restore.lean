import FictionetEngineDhcp.Groups.server_State_restore
import DhcpEngine.Lemmas.Server.Run
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Lemmas.Server.Count
import DhcpEngine.Effect.Builder.Checks
import DhcpEngine.Effect.Server.Receive.NowS

/-! # `State::restore`, the one place proofs read it

`restore config bindings declined` copies the stored rows to the start of the server's two
tables and builds the free lists over them. `restore_ok`: the rows pass their checks, no more
of the declined ones are outside every pool than the table has room for, and the state that
`build_places` starts from has the rows (`Copied`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpEffect (try_ok)
open DhcpServerView (viewOf ip outside)
open DhcpServerRun (Laws)
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerRestore

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

theorem fits_ok {table : server.builder.Table} {rows room : Usize}
    (run : server.fits table rows room = ok (.Ok ())) : rows.val ≤ room.val := by
  unfold server.fits at run
  split at run
  · simp at run
  · next few => exact Nat.le_of_not_lt few

/-- Rows written over the first of a table: the table then begins with them. -/
theorem overwrite {X T : Type} {cp : core.marker.Copy T} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (laws : Machines.Storage.SliceLawful r m) {x : X}
    {s s1 s2 rows : Slice T} {back : Slice T → X} {back1 : Slice T → Slice T}
    (table : m.as_mut x = ok (s, back))
    (open_ : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := rows.len } = ok (s1, back1))
    (copy : core.slice.Slice.copy_from_slice cp s1 rows = ok s2) :
    (viewOf r (back (back1 s2))).length = (viewOf r x).length ∧
      (viewOf r (back (back1 s2))).take rows.val.length = rows.val := by
  obtain ⟨sl, back', view, table', held⟩ := laws x
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (table.symm.trans table'))
  unfold core.slice.Slice.copy_from_slice at copy
  split at copy
  case isFalse => simp at copy
  next even =>
  obtain rfl := ok_inj copy
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at open_
  split at open_
  case isFalse => simp at open_
  next le =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj open_)
  have le : rows.val.length ≤ s.val.length := by simpa using le
  rw [DhcpServerSound.viewOf_of _ _ _ view, DhcpServerSound.viewOf_of _ _ _ (held _ (by
    simp [Slice.length]))]
  simpa [List.setSlice!, Nat.min_eq_left le] using Nat.add_sub_cancel' le

/-- What `restore` does with rows it takes. -/
structure Restored (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (bindings : Slice server.Binding) (declined : Slice server.Declined) (now_s : U64)
    (b : B) (d : D) : Prop where
  second : s.now_ms / 1000#u64 = ok now_s
  bindings_room : bindings.val.length ≤
    (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length
  declined_room : declined.val.length ≤
    (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length
  bindings_sound : server.table.bindings_sound config bindings now_s = ok (.Ok ())
  declined_sound : server.table.declined_sound declined now_s = ok (.Ok ())
  outside_room : declined.val.countP (fun d => outside config.pools.val (ip (num d.address))) ≤
    s.declined_outside_max.val
  bindings_length : (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst b).length =
    (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length
  bindings_rows : (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst b).take
    bindings.val.length = bindings.val
  declined_length : (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst d).length =
    (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length
  declined_rows : (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst d).take
    declined.val.length = declined.val
  built : server.upkeep.State.build_places inst
    { s with bindings_len := bindings.len, declined_len := declined.len,
             bindings := b, declined := d } config = ok s'

/-- The effect lemma of `State::restore`. -/
theorem restore_ok {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (laws : Laws inst)
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {bindings : Slice server.Binding} {declined : Slice server.Declined}
    (run : server.State.restore inst s config bindings declined = ok (.Ok (), s')) :
    ∃ now_s b d, Restored inst s s' config bindings declined now_s b d := by
  unfold server.State.restore at run
  dsimp only at run
  obtain ⟨sb, view_b, run⟩ := bind_ok_iff.1 run
  obtain ⟨r, fit_b, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  simp only [Library.result_branch_ok, bind_ok] at run
  obtain ⟨sd, view_d, run⟩ := bind_ok_iff.1 run
  obtain ⟨r, fit_d, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  simp only [Library.result_branch_ok, bind_ok, DhcpServerRecv.now_s_eq] at run
  obtain ⟨now_s, second, run⟩ := bind_ok_iff.1 run
  obtain ⟨r, bindings_sound, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  simp only [Library.result_branch_ok, bind_ok] at run
  obtain ⟨r, declined_sound, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  simp only [Library.result_branch_ok, bind_ok] at run
  obtain ⟨n, outside_, run⟩ := bind_ok_iff.1 run
  obtain ⟨r, fit_o, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  simp only [Library.result_branch_ok, bind_ok] at run
  obtain ⟨⟨s2, back2⟩, mut_b, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s3, back3⟩, open_b, run⟩ := bind_ok_iff.1 run
  obtain ⟨s4, copy_b, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s5, back5⟩, mut_d, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s6, back6⟩, open_d, run⟩ := bind_ok_iff.1 run
  obtain ⟨s7, copy_d, run⟩ := bind_ok_iff.1 run
  obtain ⟨s1, built, run⟩ := bind_ok_iff.1 run
  obtain rfl := by simpa using run
  have copied_b := overwrite laws.bindings mut_b open_b copy_b
  have copied_d := overwrite laws.declined mut_d open_d copy_d
  obtain ⟨n', outside', count⟩ :=
    DhcpServerCount.outside_rows_spec declined declined.len config.pools (by simp)
  cases ok_inj (outside_.symm.trans outside')
  rw [Slice.len_val, List.take_length] at count
  exact ⟨now_s, _, _, {
    second, bindings_sound, declined_sound, built
    bindings_room := by
      rw [DhcpServerSound.viewOf_of _ _ _ view_b]; simpa using fits_ok fit_b
    declined_room := by
      rw [DhcpServerSound.viewOf_of _ _ _ view_d]; simpa using fits_ok fit_d
    outside_room := count ▸ fits_ok fit_o
    bindings_length := copied_b.1
    bindings_rows := copied_b.2
    declined_length := copied_d.1
    declined_rows := copied_d.2 }⟩

end DhcpServerRestore
