import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Effect.Server.Config.VendorValueSound
import DhcpEngine.Effect.Server.Select.ConfigParam
import DhcpEngine.Effect.Server.State.Restore
import DhcpEngine.Effect.Server.Table.Active
import DhcpEngine.Effect.Server.Table.BindingFor
import DhcpEngine.Effect.Server.Table.BindingSound
import DhcpEngine.Effect.Server.Table.BindingsSound
import DhcpEngine.Effect.Server.Table.DeclinedRow
import DhcpEngine.Effect.Server.Table.DeclinedSound
import DhcpEngine.Effect.Server.Table.ParamsSound
import DhcpEngine.Effect.Server.Table.StoredSound
import DhcpEngine.Lemmas.Server.Answers
import DhcpEngine.Lemmas.Server.Places.Upkeep

/-! # `State::restore` returns, whatever rows a program stored

A stored row is read only after its lengths are checked, and it is compared only with rows that
passed. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect
open DhcpServerView (viewOf poolSum)
open DhcpServerRun (Laws)

set_option autoImplicit false

namespace DhcpServerRestore

/-! ## The parameters of a stored row -/

private theorem params_sound_returns (p : server.Params) :
    ∃ r, server.table.params_sound p = ok r := by
  unfold server.table.params_sound
  rw [PARAMS_MAX_eq]
  split
  · exact ⟨_, rfl⟩
  next few =>
  have few : ¬ (154#usize).val < p.count.val := few
  simp only [UScalar.ofNatCore_val_eq] at few
  have loop := loop_returns (n := p.count.val) (by scalar_tac) (fun _ (_ : Unit) => True) (P :=
      fun _ => True)
    (fun i _ => server.table.params_sound_loop p.count p.entries p.octets i) ?_ ?_
    (i := 0#usize) (s := ()) (Nat.zero_le _) trivial
  · exact loop.imp fun _ is_ => is_.1
  · intro i z _ hi next_ _
    have more : i < p.count := hi
    obtain ⟨en, end_, value, start⟩ := stored_end (p.entries.val[i.val]'(by simp; omega))
    rw [server.table.params_sound_loop]
    simp only [more, ↓reduceIte, stored_index p i (by omega), lift, bind_ok, end_,
      PARAM_BYTES_MAX_eq]
    split
    · exact .inl ⟨_, rfl, trivial⟩
    next inside =>
    have inside : ¬ (308#usize).val < en.val := inside
    simp only [UScalar.ofNatCore_val_eq] at inside
    obtain ⟨s, octets, same⟩ := stored_value_exists p _ en value start (by omega)
    have short : s.val.length ≤ 308 := by
      rw [same, storedOctets, List.length_take, List.length_drop]
      simp
    obtain ⟨r, valid⟩ : ∃ r, dhcp.option_valid (p.entries.val[i.val]'(by simp; omega)).code s =
        ok r := ⟨_, DhcpRfc.option_valid_rfc _ s (by
      have := DhcpEncode.usize_max_ge_2_32
      omega)⟩
    simp only [DhcpServerRecorded.config_param_spec, octets, valid, bind_ok, next_]
    split
    · cases r
      · exact .inl ⟨_, rfl, trivial⟩
      · exact .inr ⟨(), rfl, trivial⟩
    · exact .inl ⟨_, rfl, trivial⟩
  · intro i _ done _
    have over : ¬ i < p.count := by change ¬ i.val < p.count.val; omega
    rw [server.table.params_sound_loop, ite_eq_right over]
    exact ⟨_, rfl, trivial⟩

private theorem params_vendor_returns (several : Bool) (p : server.Params)
    (sound : server.table.params_sound p = ok true) :
    ∃ r, server.table.params_vendor several p = ok r := by
  obtain ⟨few, rows⟩ := (params_sound_true p).1 sound
  unfold server.table.params_vendor
  have loop := loop_returns (n := p.count.val) (by scalar_tac) (fun _ (_ : Unit) => True) (P :=
      fun _ => True)
    (fun i _ => server.table.params_vendor_loop several p i) ?_ ?_
    (i := 0#usize) (s := ()) (Nat.zero_le _) trivial
  · exact loop.imp fun _ is_ => is_.1
  · intro i z _ hi next_ _
    have more : i < p.count := hi
    obtain ⟨en, end_, value, start⟩ := stored_end (p.entries.val[i.val]'(by simp; omega))
    obtain ⟨s, octets, -⟩ := stored_value_exists p _ en value start (rows i.val hi).inside
    obtain ⟨r, vendor⟩ : ∃ r, server.config.vendor_value_sound several
        (p.entries.val[i.val]'(by simp; omega)).code s = ok r := by
      rw [vendor_value_sound_eq, DhcpRfc.encapsulated_rfc]
      split <;> exact ⟨_, rfl⟩
    rw [server.table.params_vendor_loop]
    simp only [more, ↓reduceIte, stored_index p i (by omega), lift, bind_ok, end_, octets, vendor,
      next_]
    cases r
    · exact .inl ⟨_, rfl, trivial⟩
    · exact .inr ⟨(), rfl, trivial⟩
  · intro i _ done _
    have over : ¬ i < p.count := by change ¬ i.val < p.count.val; omega
    rw [server.table.params_vendor_loop, ite_eq_right over]
    exact ⟨_, rfl, trivial⟩

private theorem stored_sound_returns (several : Bool) (p : server.Params) :
    ∃ r, server.table.stored_sound several p = ok r := by
  obtain ⟨r, sound⟩ := params_sound_returns p
  rw [server.table.stored_sound, sound, bind_ok]
  cases r
  · exact ⟨_, rfl⟩
  · exact params_vendor_returns several p sound

/-! ## The stored rows -/

private theorem binding_sound_returns (config : server.config.Config) (b : server.Binding)
    (now : U64) : ∃ r, server.table.binding_sound config b now = ok r := by
  obtain ⟨r, stored⟩ := stored_sound_returns config.rules.several_vendor_items b.params
  unfold server.table.binding_sound
  dsimp only
  split
  · exact ⟨_, rfl⟩
  next inside =>
  have inside : ¬ config.pools.len.val ≤ b.pool.val := inside
  rw [Slice.len_val, Nat.not_le] at inside
  split
  · exact ⟨_, rfl⟩
  simp only [index_ok config.pools b.pool inside, DhcpAddress.to_bits_eq, on_pool_eq, stored]
  have later : ∀ t : U64, t > now → ∃ d, t - now = ok d := fun t h => by
    obtain ⟨d, sub, -⟩ := ok_of_spec (U64.sub_spec (Nat.le_of_lt h))
    exact ⟨d, sub⟩
  cases b.key.kind <;> simp only [bind_ok] <;> repeat' split
  all_goals first
    | exact ⟨_, rfl⟩
    | (obtain ⟨d, sub⟩ := later _ ‹_ > now›
       rw [sub, bind_ok]
       repeat' split
       all_goals exact ⟨_, rfl⟩)

private theorem other_holder_returns {rows : Slice server.Binding} {i : Usize}
    (hi : i.val < rows.val.length) (now : U64) :
    ∃ r, server.table.other_holder rows i now = ok r := by
  simp only [server.table.other_holder, index_ok rows i hi, active_eq, bind_ok]
  split
  · have loop := loop_returns (n := i.val) (by scalar_tac) (fun _ (_ : Unit) => True) (P :=
      fun _ => True)
      (fun j _ => server.table.other_holder_loop rows i now rows.val[i.val] j) ?_ ?_
      (i := 0#usize) (s := ()) (Nat.zero_le _) trivial
    · exact loop.imp fun _ is_ => is_.1
    · intro j z _ hj next_ _
      have more : j < i := hj
      rw [server.table.other_holder_loop]
      simp only [more, ↓reduceIte, index_ok rows j (by omega), active_eq, DhcpAddress.eq_eq,
        bind_ok, next_]
      split
      · exact .inl ⟨_, rfl, trivial⟩
      · exact .inr ⟨(), rfl, trivial⟩
    · intro j _ done _
      have over : ¬ j < i := by change ¬ j.val < i.val; omega
      rw [server.table.other_holder_loop, ite_eq_right over]
      exact ⟨_, rfl, trivial⟩
  · exact ⟨_, rfl⟩

private theorem bindings_answers (config : server.config.Config) (rows : Slice server.Binding)
    (now : U64) : Answers (server.table.bindings_sound config rows now) := by
  refine list_answers (bindings_sound_scans config rows now) (fun i hi before => ?_) (by simp)
  obtain ⟨r, sound⟩ := binding_sound_returns config rows.val[i.val] now
  rw [server.table.restored_sound, index_ok rows i hi, bind_ok, sound, bind_ok]
  cases r with
  | Err e =>
    simp only [Library.result_branch_err, Library.result_residual_same, bind_ok]
    exact ⟨_, rfl⟩
  | Ok u =>
  have short {b : server.Binding} (h : server.table.binding_sound config b now = ok (.Ok ())) :
      b.key.length.val ≤ 255 := (binding_sound_passes h).key
  obtain ⟨o, first, -⟩ := binding_for_first rows i rows.val[i.val].pool rows.val[i.val].key
    (Nat.le_of_lt hi) (by
      intro b mem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      rw [List.length_take] at hj
      obtain ⟨k, rfl⟩ := usize_of rows j (by omega)
      rw [List.getElem_take]
      exact short (restored_passes (by omega) (before k (by omega) (by omega))).sound)
    (short sound)
  obtain ⟨o1, sole⟩ := other_holder_returns hi now
  simp only [Library.result_branch_ok, first, sole, bind_ok]
  cases o <;> cases o1 <;> exact ⟨_, rfl⟩

private theorem declined_answers (rows : Slice server.Declined) (now : U64) :
    Answers (server.table.declined_sound rows now) := by
  have row : ∀ i hi, ∃ o, declinedRefusal rows now i hi = ok o ∧ o ≠ some (.Err .Allocation) := by
    intro i hi
    obtain ⟨o, same, -⟩ := declined_row_ok rows i (DhcpAddress.num rows.val[i.val].address)
      (Nat.le_of_lt hi)
    simp only [declinedRefusal, same, bind_ok]
    split
    · exact ⟨_, rfl, by simp⟩
    · cases o <;> exact ⟨_, rfl, by simp⟩
  refine (declined_sound_scans rows now).answers (fun i hi _ => (row i hi).imp fun _ is_ => is_.1)
    fun i hi run => ?_
  obtain ⟨o, answer, other⟩ := row i hi
  exact other (ok_inj (answer.symm.trans run))

/-! ## The copies and the free lists -/

private theorem fits_answers (table : server.builder.Table) (rows room : Usize) :
    Answers (server.fits table rows room) := by
  unfold server.fits
  split
  · exact .err (by simp)
  · exact .ok_ _

/-- A table with room takes the rows at its start. -/
private theorem overwrite_returns {X T : Type} {cp : core.marker.Copy T}
    {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (laws : Machines.Storage.SliceLawful r m) (x : X) {rows : Slice T}
    (room : rows.val.length ≤ (viewOf r x).length) :
    ∃ s back s1 back1 s2, m.as_mut x = ok (s, back) ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := rows.len } = ok (s1, back1) ∧
      core.slice.Slice.copy_from_slice cp s1 rows = ok s2 := by
  obtain ⟨s, back, view, table, -⟩ := laws x
  rw [DhcpServerSound.viewOf_of _ _ _ view] at room
  obtain ⟨⟨s1, back1⟩, open_, -, same, -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      { «end» := rows.len } s (by simpa using room))
  refine ⟨s, back, s1, back1, rows, table, open_, ?_⟩
  rw [core.slice.Slice.copy_from_slice, ite_eq_left]
  exact UScalar.eq_of_val_eq (by simpa using same)

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

theorem restore_returns {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (laws : Laws inst)
    {s : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    (sum : poolSum config.pools.val ≤ s.heads.val)
    (room : s.heads.val + 2 * config.pools.val.length ≤
      (viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst s.places).length)
    (bindings : Slice server.Binding) (declined : Slice server.Declined) :
    ∃ r, server.State.restore inst s config bindings declined = ok r ∧
      r.1 ≠ .Err .Allocation := by
  obtain ⟨sb, -, view_b, -, -⟩ := laws.bindings s.bindings
  obtain ⟨sd, -, view_d, -, -⟩ := laws.declined s.declined
  obtain ⟨pl, -, view_p, -, -⟩ := laws.places s.places
  obtain ⟨now_s, second, -⟩ := Library.ok_of_spec
    (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
  obtain ⟨n, outside, -⟩ :=
    DhcpServerCount.outside_rows_spec declined declined.len config.pools (by simp)
  have stop : ∀ e : server.builder.BuildError, e ≠ .Allocation →
      ∃ r, (do
        let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame server.builder.BuildError) (.Err e)
        ok (r, s)) = ok r ∧ r.1 ≠ .Err .Allocation :=
    fun e other => ⟨_, by rw [Library.result_residual_same, bind_ok], by simpa using other⟩
  unfold server.State.restore
  dsimp only
  rw [view_b, bind_ok]
  refine (fits_answers _ _ _).step (fun _ fit_b => ?_) stop
  dsimp only
  rw [view_d, bind_ok]
  refine (fits_answers _ _ _).step (fun _ fit_d => ?_) stop
  dsimp only
  rw [DhcpServerRecv.now_s_eq, second, bind_ok]
  refine (bindings_answers _ _ _).step (fun _ _ => ?_) stop
  refine (declined_answers _ _).step (fun _ _ => ?_) stop
  dsimp only
  rw [outside, bind_ok]
  refine (fits_answers _ _ _).step (fun _ _ => ?_) stop
  have room_b : bindings.val.length ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length := by
    rw [DhcpServerSound.viewOf_of _ _ _ view_b]; simpa using fits_ok fit_b
  have room_d : declined.val.length ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length := by
    rw [DhcpServerSound.viewOf_of _ _ _ view_d]; simpa using fits_ok fit_d
  obtain ⟨b0, back0, b1, back1, b2, mut_b, open_b, copy_b⟩ := overwrite_returns
    (cp := server.Binding.Insts.CoreMarkerCopy) laws.bindings s.bindings room_b
  obtain ⟨d0, back2, d1, back3, d2, mut_d, open_d, copy_d⟩ := overwrite_returns
    (cp := server.Declined.Insts.CoreMarkerCopy) laws.declined s.declined room_d
  have copied_b := overwrite laws.bindings mut_b open_b copy_b
  have copied_d := overwrite laws.declined mut_d open_d copy_d
  obtain ⟨sb', -, view_b', -, -⟩ := laws.bindings (back0 (back1 b2))
  obtain ⟨sd', -, view_d', -, -⟩ := laws.declined (back2 (back3 d2))
  rw [DhcpServerSound.viewOf_of _ _ _ view_b'] at copied_b
  rw [DhcpServerSound.viewOf_of _ _ _ view_d'] at copied_d
  rw [DhcpServerSound.viewOf_of _ _ _ view_p] at room
  obtain ⟨_, _, built, -⟩ := DhcpServerUpkeep.build_places_spec inst laws.places
    { s with bindings_len := bindings.len, declined_len := declined.len,
             bindings := back0 (back1 b2), declined := back2 (back3 d2) } config sb' sd' pl view_b'
    (by dsimp only; rw [Slice.len_val, copied_b.1]; exact room_b) view_d'
    (by dsimp only; rw [Slice.len_val, copied_d.1]; exact room_d) view_p sum room
    fun _ => Iff.rfl
  simp only [mut_b, open_b, copy_b, mut_d, open_d, copy_d, built, bind_ok, uncurry_apply_pair]
  exact ⟨_, rfl, by simp⟩

end DhcpServerRestore
