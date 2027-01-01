import DhcpEngine.Effect.Client.Limit
import DhcpEngine.Effect.Server.Returns.BuildIn
import DhcpEngine.Effect.Server.Table.ParamsSound
import DhcpEngine.Effect.Server.Table.ParamsVendor
import DhcpEngine.Effect.Server.Table.StoredSound
import DhcpEngine.Top.Server.SampleSound
import DhcpEngine.Lemmas.Server.Setup.Spec

/-! # `Builder::build_in` makes a server of `sample`

`made`: the server that `build_in` makes on tables of plain slices (`mem`), with the one binding
stored and no offer held. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpEngineRfc
open DhcpServerSetup (KeptRows RulesOf keep_ok rules_ok)

set_option autoImplicit false

namespace DhcpServerCheck

/-! ## The memory -/

abbrev Memory : Type := server.Memory Unit (Slice server.Binding) (Slice server.Offer)
  (Slice server.Declined) (Slice server.places.Place) (Slice U8) (Slice server.config.PoolRow)
  (Slice U8) (Slice server.config.ParamRow) (Slice server.config.ClientParamRow)
  (Slice server.config.ClassParamRow) (Slice server.config.SubnetParamRow)

abbrev Server : Type := server.Server Unit (Slice server.Binding) (Slice server.Offer)
  (Slice server.Declined) (Slice server.places.Place) (Slice U8) (Slice server.config.PoolRow)
  (Slice U8) (Slice server.config.ParamRow) (Slice server.config.ClientParamRow)
  (Slice server.config.ClassParamRow) (Slice server.config.SubnetParamRow)

/-- Each table a slice, read and written in place. -/
def mem : Memory where
  coreconvertAsRefSelf_BindingsSliceBindingInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_BindingsSliceBindingInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_OffersSliceOfferInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_OffersSliceOfferInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_DeclinedSliceDeclinedInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_DeclinedSliceDeclinedInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_PlacesSlicePlaceInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_PlacesSlicePlaceInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_JoinedSliceU8Inst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_JoinedSliceU8Inst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_PoolsSlicePoolRowInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_PoolsSlicePoolRowInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_ValuesSliceU8Inst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_ValuesSliceU8Inst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_ParametersSliceParamRowInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_ParametersSliceParamRowInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_ClientParametersSliceClientParamRowInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_ClientParametersSliceClientParamRowInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_ClassParametersSliceClassParamRowInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_ClassParametersSliceClassParamRowInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_SubnetParametersSliceSubnetParamRowInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_SubnetParametersSliceSubnetParamRowInst := ⟨fun s => ok (s, fun s' => s')⟩

theorem lawful : srvLawful mem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun x => ⟨x, fun s' => s', rfl, rfl, fun _ _ => rfl⟩

/-- `n` rows `x`. -/
@[irreducible] def table {T : Type} (n : Nat) (x : T) (h : n ≤ 4294967295 := by decide) : Slice T :=
  Slice.from (List.replicate n x) (by rw [List.length_replicate]; scalar_tac)

theorem table_val {T : Type} (n : Nat) (x : T) (h : n ≤ 4294967295) :
    (table n x h).val = List.replicate n x := by
  unfold table
  exact Slice.from_val _ _

theorem table_len {T : Type} (n : Nat) (x : T) (h : n ≤ 4294967295) :
    (table n x h).val.length = n := by
  rw [table_val, List.length_replicate]

theorem new_len (T : Type) : (Slice.new T).len = 0#usize := UScalar.eq_of_val_eq (by simp)

/-- An offer row that no offer was written to, held until 0 ms. -/
def offer : server.Offer where
  pool := 0#usize
  key := server.Key.EMPTY
  hardware := server.Hardware.EMPTY
  address := DhcpAddress.unspecified
  xid := 0#u32
  lease_s := none
  params := server.Params.EMPTY
  held_until_ms := 0#u64

/-- Memory of the lengths `layout` answers for `sample`. -/
def arenas : server.Arenas Unit (Slice server.Binding) (Slice server.Offer)
    (Slice server.Declined) (Slice server.places.Place) (Slice U8) (Slice server.config.PoolRow)
    (Slice U8) (Slice server.config.ParamRow) (Slice server.config.ClientParamRow)
    (Slice server.config.ClassParamRow) (Slice server.config.SubnetParamRow) where
  bindings := rows0
  offers := Slice.from [offer] (by scalar_tac)
  declined := table 101 DhcpBuild.declined
  places := table 103 server.places.Place.EMPTY
  joined := table 196521 0#u8
  pools := Slice.from [server.config.PoolRow.EMPTY] (by scalar_tac)
  values := Slice.new _
  parameters := Slice.new _
  client_parameters := Slice.new _
  class_parameters := Slice.new _
  subnet_parameters := Slice.new _

/-! ## The stages of `build_in` -/

private theorem fits_run {l : server.builder.Layout} (layout : sample.layout = ok (.Ok l))
    (values : l.values.val = 0) : server.builder.fits mem l arenas = ok (.Ok ()) := by
  have layout := DhcpServerSetup.layout_ok layout
  have bindings := layout.bindings
  have offers := layout.offers
  have declined := layout.declined
  have places := layout.places
  have joined := layout.joined
  have pools := layout.pools
  have parameters := layout.parameters
  have clients := layout.client_parameters
  have classes := layout.class_parameters
  have subnets := layout.subnet_parameters
  rw [leased] at declined places
  simp only [sample, settings, Slice.new_val, Slice.from_val, List.length_nil,
    List.length_singleton]
    at bindings offers declined places pools parameters clients classes subnets
  simp only [server.builder.fits, mem, bind_ok]
  refine DhcpServerBuild.fits_loop_true.2 fun k hk => ?_
  have hk : k < 11 := by simpa using hk
  iterate 11
    rcases k with _ | k
    · simp [arenas, rows0, table_len, new_len, bindings, offers, declined, places, joined, pools,
        values, parameters, clients, classes, subnets]
  omega

private theorem mask_run : server.setup.mask 24#u8 = ok 4294967040#u32 := by
  obtain ⟨m, run⟩ := DhcpServerSetup.mask_returns (length := 24#u8) (by simp)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (DhcpServerSetup.mask_ok run).2)

private theorem row_run : pool.row = ok (.Ok poolRow) := by
  simp only [server.setup.Pool.row, pool, fictionet_core.addresses.Cidr.impl.address,
    fictionet_core.addresses.Cidr.impl.length, mask_run, server.setup.timer, bind_ok, lift,
    DhcpAddress.to_bits_eq, DhcpAddress.num_addr]
  have network : core.num.U32.from_be_bytes (DhcpAddress.addr 3232235520#u32).octets &&&
      4294967040#u32 = 3232235520#u32 := by
    rw [show core.num.U32.from_be_bytes (DhcpAddress.addr 3232235520#u32).octets = 3232235520#u32
      from DhcpAddress.num_addr _]
    decide
  rw [network]
  rfl

private theorem given_run {n : U64} {m : U32} (same : m.val = n.val) (some_ : m.val ≠ 0)
    (few : n.val < 4294967295) :
    server.setup.given (some { seconds := n, nanoseconds := 0#u32 }) = ok (.Ok (.Seconds m)) := by
  have whole : UScalar.cast .U32 (core.num.U64.saturating_add n
      (UScalar.cast_fromBool .U64 false)) = m := UScalar.eq_of_val_eq (by
    simp [UScalar.cast_val_eq, core.num.U64.saturating_add_val_eq, UScalar.cast_fromBool_val_eq]
    scalar_tac)
  have carried : setup.TimeSpan.carried { seconds := n, nanoseconds := 0#u32 } = ok (.Ok (.Seconds m)) := by
    simp [setup.TimeSpan.carried, core.num.U64.saturating_add_val_eq, UScalar.cast_fromBool_val_eq, DhcpAddress.max_eq, lift,
      whole]
    omega
  simp only [server.setup.given, carried, bind_ok]
  split
  · exact absurd rfl some_
  · rfl

private theorem rules_run : sample.settings.rules = ok (.Ok rules) := by
  have most : builder.LEASE_MOST_S = ok 4294967294#u32 := by
    rw [builder.LEASE_MOST_S, DhcpAddress.max_eq]
    rfl
  have limit : (4611686018427387904#u64 / 1000#u64 : Result U64) = ok 4611686018427387#u64 := rfl
  have up : (UScalar.cast .U64 0#u32 + 999999#u64 : Result U64) = ok 999999#u64 := rfl
  have part : (999999#u64 / 1000000#u64 : Result U64) = ok 0#u64 := rfl
  have minute : (60#u64 * 1000#u64 : Result U64) = ok 60000#u64 := rfl
  have minute' : (60000#u64 + 0#u64 : Result U64) = ok 60000#u64 := rfl
  have order : dur_le (.Seconds 3600#u32) (.Seconds 86400#u32) = ok true := by
    simp +decide [DhcpEffect.dur_le_eq, DhcpEffect.durLe]
  have hour : server.setup.given settings.default_lease = ok (.Ok (.Seconds 3600#u32)) :=
    given_run (by simp) (by simp) (by simp)
  have day : server.setup.given settings.maximum_lease = ok (.Ok (.Seconds 86400#u32)) :=
    given_run (by simp) (by simp) (by simp)
  have hold : settings.offer_hold.milliseconds = ok (some 60000#u64) := by
    simp [setup.TimeSpan.milliseconds, settings, DhcpEngineClient.limit_eq, lift, limit, up, part,
      minute,
      minute']
  have text (most : Usize) : server.setup.text (Slice.new U8) most = ok (.Ok ()) := by
    rw [server.setup.text, server.setup.text_loop]
    simp
  have codes : server.setup.codes (Slice.new U8) = ok Codes.NONE := by
    rw [server.setup.codes, server.setup.codes_loop]
    simp
  simp only [server.setup.Settings.rules, sample, most, hour, day, order, hold, bind_ok]
  simp [settings, server.setup.probation, Library.result_branch_ok, text, codes, rules, new_len,
    server.setup.CLIENT_ID_MOST, builder.KEEPALIVE_LEAST_S, DhcpBuild.hostContext]

private theorem write_run {values : Slice U8} : setup.write (Slice.new U8) values 0#usize =
    ok (({ start := 0#usize, length := 0#usize }, 0#usize), values) := by
  obtain ⟨z, sum, zv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize) (y := 0#usize) (by simp))
  obtain rfl : z = 0#usize := UScalar.eq_of_val_eq zv
  rw [setup.write, setup.write_loop]
  simp [new_len, sum]

private theorem each_run {T K : Type} (row : server.setup.Row T K) (values : Slice U8) :
    server.setup.keep_each row (Slice.new T) (Slice.new K) values 0#usize =
      ok (0#usize, Slice.new K, values) := by
  rw [server.setup.keep_each, server.setup.keep_each_loop]
  simp

private theorem keep_run : sample.settings.keep arenas.pools arenas.values arenas.parameters
    arenas.client_parameters arenas.class_parameters arenas.subnet_parameters =
      ok (.Ok (), config.pools, config.values, config.explicit, config.clients, config.classes,
        config.subnets) := by
  have pools : server.setup.keep_pools sample.settings.pools arenas.pools =
      ok (.Ok (), config.pools) := by
    obtain ⟨z, next_, zv⟩ := next 0#usize (by scalar_tac)
    have read : Slice.index_usize sample.settings.pools 0#usize = ok pool :=
      index_ok sample.settings.pools 0#usize (by simp [sample, settings])
    have put : Slice.update arenas.pools 0#usize poolRow = ok config.pools := by
      obtain ⟨w, put, same⟩ := ok_of_spec (Slice.update_spec arenas.pools 0#usize poolRow
        (by simp [arenas]))
      rw [put, same]
      exact congrArg ok ((Slice.eq_iff _ _).2 (by simp [arenas, config]))
    have more : 0#usize < sample.settings.pools.len := by
      rw [len_lt]
      simp [sample, settings]
    have done : ¬ z < sample.settings.pools.len := by
      rw [len_lt, zv]
      simp [sample, settings]
    rw [server.setup.keep_pools, server.setup.keep_pools_loop]
    simp only [more, ↓reduceIte, read, row_run, put, next_, bind_ok]
    rw [server.setup.keep_pools_loop, ite_eq_right done]
  rw [server.setup.Settings.keep, pools]
  simp only [bind_ok, uncurry_apply_pair, Library.result_branch_ok, sample, settings, arenas,
    write_run, each_run, config]

/-- `config` is what the server keeps of `sample`. -/
theorem config_run : KeptRows sample.settings config ∧ RulesOf sample.settings config.rules :=
  ⟨(keep_ok (by simp [arenas, sample, settings]) rfl rfl rfl rfl keep_run rules).2,
    rules_ok rules_run⟩

/-- The spec's rules select for a client what `wantOf` reads of `config`. -/
theorem selects (binding : Option Dhcp.Binding) (net : Dhcp.IPv4) (m : Dhcp.Message) :
    (srvCfg sample.settings).SelectOk binding net m
      (DhcpServerChoice.wantOf config binding net m) := by
  have choices := DhcpServerChoice.wantOf_choices config binding net m
  rw [specCfg_eq config_run.1 config_run.2] at choices
  exact choices

private theorem row0_run : server.table.binding_sound config row0 1#u64 = ok (.Ok ()) := by
  have stored : server.table.stored_sound config.rules.several_vendor_items
      server.Params.EMPTY = ok true := by
    refine (stored_sound_true _ _).2 ⟨(params_sound_true _).2 ⟨by simp [server.Params.EMPTY],
      ?_⟩, (params_vendor_true _ _).2 ⟨by simp [server.Params.EMPTY], ?_⟩⟩ <;>
      exact fun k hk => by simp [server.Params.EMPTY] at hk
  have read : Slice.index_usize config.pools 0#usize = ok poolRow :=
    index_ok config.pools 0#usize (by simp [config])
  have on : server.config.on_pool poolRow 3232235620#u32 = ok true := by
    rw [on_pool_eq]
    exact congrArg ok (by decide)
  have pool_ : ¬ row0.pool ≥ config.pools.len := by
    change ¬ config.pools.len.val ≤ row0.pool.val
    simp [config, row0]
  have key : ¬ row0.key.length > server.KEY_BYTES_MAX := by
    simp [row0, server.KEY_BYTES_MAX]
  simp only [server.table.binding_sound, pool_, key, ↓reduceIte]
  simp [row0, read, on, server.Hardware.EMPTY, stored]

private theorem bindings_run : server.table.bindings_sound config rows0 1#u64 = ok (.Ok ()) := by
  refine (bindings_sound_scans _ _ _).passes fun i hi => refusal_none.2 ?_
  obtain rfl : i = 0#usize := UScalar.eq_of_val_eq (by simpa [rows0] using hi)
  have read : Slice.index_usize rows0 0#usize = ok row0 := index_ok rows0 0#usize hi
  have first : server.table.binding_for rows0 0#usize row0.pool row0.key = ok none := by
    rw [server.table.binding_for, server.table.binding_for_loop]
    simp
  have sole : server.table.other_holder rows0 0#usize 1#u64 = ok none := by
    simp only [server.table.other_holder, read, active_eq, bind_ok]
    rw [server.table.other_holder_loop]
    simp
  simp only [server.table.restored_sound, read, row0_run, first, sole, Library.result_branch_ok,
    bind_ok]

private theorem fits_room {table : server.builder.Table} {rows room : Usize}
    (fits : rows.val ≤ room.val) : server.fits table rows room = ok (.Ok ()) := by
  rw [server.fits, ite_eq_right (by simpa using fits)]

private theorem restore_run {s s' : server.State Unit (Slice server.Binding) (Slice server.Offer)
    (Slice server.Declined) (Slice server.places.Place) (Slice U8) (Slice server.config.PoolRow)
    (Slice U8) (Slice server.config.ParamRow) (Slice server.config.ClientParamRow)
    (Slice server.config.ClassParamRow) (Slice server.config.SubnetParamRow)} {r}
    (now : s.now_ms = 1000#u64) (bindings : s.bindings = rows0)
    (run : server.State.restore mem s config rows0 (Slice.new _) = ok (r, s')) : r = .Ok () := by
  obtain ⟨n, outside, nv⟩ := DhcpServerCount.outside_rows_spec (Slice.new server.Declined)
    (Slice.new server.Declined).len config.pools (by simp)
  have second : (1000#u64 / 1000#u64 : Result U64) = ok 1#u64 := rfl
  have declined : server.table.declined_sound (Slice.new _) 1#u64 = ok (.Ok ()) :=
    (declined_sound_scans _ _).passes fun i hi => by simp at hi
  have views : mem.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref rows0 = ok rows0 := rfl
  have viewd : mem.coreconvertAsRefSelf_DeclinedSliceDeclinedInst.as_ref s.declined =
      ok s.declined := rfl
  unfold server.State.restore at run
  simp only [views, viewd, bindings, DhcpServerRecv.now_s_eq, now, second, bindings_run, declined,
    outside, fits_room (Nat.le_refl _), fits_room (table := .Declined) (rows := (Slice.new _).len)
      (room := s.declined.len) (by simp),
    fits_room (table := .Declined) (rows := n) (room := s.declined_outside_max) (by simp [nv]),
    Library.result_branch_ok, bind_ok] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨_, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨_, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨_, -, run⟩ := bind_ok_iff.1 run
  exact (Prod.mk.inj (ok_inj run)).1.symm

theorem made : ∃ s, server.builder.Builder.build_in mem sample ⟨1000000#u64⟩ arenas = ok (.Ok s) := by
  obtain ⟨r, run, -⟩ := DhcpServerBuild.build_in_answers (laws_of lawful) sample prefixes ⟨1000000#u64⟩
    arenas
  cases r with
  | Ok s => exact ⟨s, run⟩
  | Err e =>
  exfalso
  obtain ⟨l, layout, values⟩ := layout_run
  obtain ⟨ms, read, value⟩ := Machines.as_millis_spec ⟨1000000#u64⟩
  obtain rfl : ms = 1000#u64 := UScalar.eq_of_val_eq (by simpa using value)
  have pools : mem.coreconvertAsMutSelf_PoolsSlicePoolRowInst.as_mut arenas.pools =
    ok (arenas.pools, fun s => s) := rfl
  have octets : mem.coreconvertAsMutSelf_ValuesSliceU8Inst.as_mut arenas.values =
    ok (arenas.values, fun s => s) := rfl
  have all : mem.coreconvertAsMutSelf_ParametersSliceParamRowInst.as_mut arenas.parameters =
    ok (arenas.parameters, fun s => s) := rfl
  have clients : mem.coreconvertAsMutSelf_ClientParametersSliceClientParamRowInst.as_mut
    arenas.client_parameters = ok (arenas.client_parameters, fun s => s) := rfl
  have classes : mem.coreconvertAsMutSelf_ClassParametersSliceClassParamRowInst.as_mut
    arenas.class_parameters = ok (arenas.class_parameters, fun s => s) := rfl
  have subnets : mem.coreconvertAsMutSelf_SubnetParametersSliceSubnetParamRowInst.as_mut
    arenas.subnet_parameters = ok (arenas.subnet_parameters, fun s => s) := rfl
  have view : server.Kept.view mem ⟨config.pools, config.values, config.explicit, config.clients,
    config.classes, config.subnets, rules⟩ = ok config := by
    simp only [server.Kept.view, mem, bind_ok]
    rfl
  unfold server.builder.Builder.build_in at run
  simp only [layout, read, rules_run, fits_run layout values, pools,
    octets, all, clients, classes, subnets, keep_run, view, sound_run, uncurry_apply_pair,
    Library.result_branch_ok, bind_ok] at run
  obtain ⟨heads, -, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨r, s⟩, restore, run⟩ := bind_ok_iff.1 run
  obtain rfl := restore_run rfl rfl restore
  simp [Library.result_branch_ok] at run

end DhcpServerCheck
