import Millis
import FictionetEngineDhcp.Groups.server_builder_Builder_build_in
import DhcpEngine.Effect.Client.Limit
import DhcpEngine.Effect.Server.Config.Sound
import DhcpEngine.Effect.Server.Setup.Keep
import DhcpEngine.Effect.Server.Setup.Layout
import DhcpEngine.Effect.Server.Setup.Rules
import DhcpEngine.Effect.Server.State.Restore

/-! # `Builder::build_in`, the one place proofs read it

`build_in` keeps the settings in the program's memory and starts the server on them.
`build_in_ok` says what a server it made is: its configuration (`Kept::view`) has the lists and
the rules of the settings, passes `config::sound`, and its state is one that `State::restore`
made of the stored rows in tables as long as `layout` says (`Built`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerSetup
open DhcpEffect (try_ok)
open DhcpServerView (viewOf)
open DhcpServerRestore (Restored restore_ok)

set_option autoImplicit false

namespace DhcpServerBuild

variable {A M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The laws of the eleven tables of a server's memory. -/
structure MemoryLaws (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) : Prop
    extends DhcpServerRun.Laws inst where
  pools : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PoolsSlicePoolRowInst
    inst.coreconvertAsMutSelf_PoolsSlicePoolRowInst
  values : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
    inst.coreconvertAsMutSelf_ValuesSliceU8Inst
  parameters : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ParametersSliceParamRowInst
    inst.coreconvertAsMutSelf_ParametersSliceParamRowInst
  clients : Machines.Storage.SliceLawful
    inst.coreconvertAsRefSelf_ClientParametersSliceClientParamRowInst
    inst.coreconvertAsMutSelf_ClientParametersSliceClientParamRowInst
  classes : Machines.Storage.SliceLawful
    inst.coreconvertAsRefSelf_ClassParametersSliceClassParamRowInst
    inst.coreconvertAsMutSelf_ClassParametersSliceClassParamRowInst
  subnets : Machines.Storage.SliceLawful
    inst.coreconvertAsRefSelf_SubnetParametersSliceSubnetParamRowInst
    inst.coreconvertAsMutSelf_SubnetParametersSliceSubnetParamRowInst

/-- The tables whose lengths the proofs use are as long as `l` says. -/
structure Fits (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (l : server.builder.Layout)
    (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  declined : (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst arenas.declined).length =
    l.declined.val
  places : (viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst arenas.places).length =
    l.places.val
  joined : (viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst arenas.joined).length = l.joined.val
  pools : (viewOf inst.coreconvertAsRefSelf_PoolsSlicePoolRowInst arenas.pools).length =
    l.pools.val
  values : (viewOf inst.coreconvertAsRefSelf_ValuesSliceU8Inst arenas.values).length = l.values.val
  parameters : (viewOf inst.coreconvertAsRefSelf_ParametersSliceParamRowInst
    arenas.parameters).length = l.parameters.val
  clients : (viewOf inst.coreconvertAsRefSelf_ClientParametersSliceClientParamRowInst
    arenas.client_parameters).length = l.client_parameters.val
  classes : (viewOf inst.coreconvertAsRefSelf_ClassParametersSliceClassParamRowInst
    arenas.class_parameters).length = l.class_parameters.val
  subnets : (viewOf inst.coreconvertAsRefSelf_SubnetParametersSliceSubnetParamRowInst
    arenas.subnet_parameters).length = l.subnet_parameters.val

/-- What `fits` says of a row of its table of tables. -/
def lengthRefusal (t : server.builder.Table × Usize × Usize) :
    Option (core.result.Result Unit server.builder.BuildError) :=
  if t.2.1.val = t.2.2.val then none else some (.Err (.TableLength t.1 t.2.1 t.2.2))

theorem fits_loop_scans (tables : Array (server.builder.Table × Usize × Usize) 11#usize) :
    Scans tables.val.length (fun i hi => ok (lengthRefusal tables.val[i.val])) (.Ok ())
      (server.builder.fits_loop tables 0#usize) :=
  scans (by simp; scalar_tac) (server.builder.fits_loop tables)
    (fun i z hi hz => by
      obtain ⟨⟨table, length, needed⟩, row⟩ : ∃ t, tables.val[i.val] = t := ⟨_, rfl⟩
      rw [server.builder.fits_loop]
      simp only [lift, bind_ok]
      rw [ite_eq_left ((len_lt tables.to_slice i).2 (by simpa using hi)),
        DhcpEncode.array_idx tables i (by simpa using hi), bind_ok]
      simp only [row, uncurry_apply_pair, lengthRefusal]
      by_cases same : length.val = needed.val <;> simp [same, hz])
    (fun i hi => by
      rw [server.builder.fits_loop]
      simp only [lift, bind_ok]
      rw [ite_eq_right (by rw [len_lt]; simpa using hi)])

/-- `fits` takes the tables that are all as long as they have to be. -/
theorem fits_loop_true {tables : Array (server.builder.Table × Usize × Usize) 11#usize} :
    server.builder.fits_loop tables 0#usize = ok (.Ok ()) ↔
      ∀ k (hk : k < tables.val.length), tables.val[k].2.1.val = tables.val[k].2.2.val := by
  constructor
  · intro run k hk
    have row := (fits_loop_scans tables).passed run
      (fun i hi => by simp only [lengthRefusal]; split <;> simp)
      (Usize.ofNat k (by simp at hk; scalar_tac)) (by simpa using hk)
    simpa [lengthRefusal] using row
  · intro same
    exact (fits_loop_scans tables).passes fun i hi => by
      rw [lengthRefusal, ite_eq_left (same i.val hi)]

/-- The effect lemma of `builder::fits`, for tables it takes. -/
theorem fits_ok {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {l : server.builder.Layout} {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
    (run : server.builder.fits inst l arenas = ok (.Ok ())) : Fits inst l arenas := by
  unfold server.builder.fits at run
  obtain ⟨s0, view0, run⟩ := bind_ok_iff.1 run
  obtain ⟨s1, view1, run⟩ := bind_ok_iff.1 run
  obtain ⟨s2, view2, run⟩ := bind_ok_iff.1 run
  obtain ⟨s3, view3, run⟩ := bind_ok_iff.1 run
  obtain ⟨s4, view4, run⟩ := bind_ok_iff.1 run
  obtain ⟨s5, view5, run⟩ := bind_ok_iff.1 run
  obtain ⟨s6, view6, run⟩ := bind_ok_iff.1 run
  obtain ⟨s7, view7, run⟩ := bind_ok_iff.1 run
  obtain ⟨s8, view8, run⟩ := bind_ok_iff.1 run
  obtain ⟨s9, view9, run⟩ := bind_ok_iff.1 run
  obtain ⟨s10, view10, run⟩ := bind_ok_iff.1 run
  have same := fits_loop_true.1 run
  have at_ {X T : Type} {r : core.convert.AsRef X (Slice T)} {x : X} {s : Slice T} {n : Usize}
      (view : r.as_ref x = ok s) (same : s.len.val = n.val) : (viewOf r x).length = n.val := by
    rw [DhcpServerSound.viewOf_of _ _ _ view, ← same, Slice.len_val]
  exact {
    declined := at_ view2 (same 2 (by simp))
    places := at_ view3 (same 3 (by simp))
    joined := at_ view4 (same 4 (by simp))
    pools := at_ view5 (same 5 (by simp))
    values := at_ view6 (same 6 (by simp))
    parameters := at_ view7 (same 7 (by simp))
    clients := at_ view8 (same 8 (by simp))
    classes := at_ view9 (same 9 (by simp))
    subnets := at_ view10 (same 10 (by simp)) }

/-- The state that `build_in` starts with: no row, and `heads` addresses. -/
abbrev started (b : server.builder.Builder A) (now : U64)
    (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su) (heads : Usize) :
    server.State M B O D Pl J Po Va Pa Cl Cs Su :=
  { now_ms := now, bindings_len := 0#usize, offers_len := 0#usize, declined_len := 0#usize
    declined_outside_max := b.limits.declined, heads := heads, bindings := arenas.bindings
    offers := arenas.offers, declined := arenas.declined, places := arenas.places
    joined := arenas.joined }

/-- What `build_in` made: the server `s` on the configuration `config`, whose state is `started`
with the stored rows and the free lists. -/
structure Built (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (b : server.builder.Builder A) (now : U64)
    (arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (l : server.builder.Layout) (heads : Usize) : Prop where
  time : now.val ≤ 2 ^ 62
  layout : LayoutOf b l
  fits : Fits inst l arenas
  view : server.Kept.view inst s.kept = ok config
  rows : KeptRows b.settings config
  rules : RulesOf b.settings config.rules
  sound : SoundRun config
  first_head : l.declined.val = heads.val + b.limits.declined.val
  restored : ∃ now_s rows declined, Restored inst (started b now arenas heads) s.state config
    b.settings.bindings b.settings.declined now_s rows declined

/-- A table opened for writing, and read back as it was written at its length. -/
theorem opens {X T : Type} {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (laws : Machines.Storage.SliceLawful r m) (x : X) :
    ∃ s back, m.as_mut x = ok (s, back) ∧ viewOf r x = s.val ∧
      ∀ z, z.val.length = s.val.length → r.as_ref (back z) = ok z := by
  obtain ⟨s, back, view, table, held⟩ := laws x
  exact ⟨s, back, table, DhcpServerSound.viewOf_of _ _ _ view, held⟩

private theorem written {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (laws : Machines.Storage.SliceLawful r m) {x : X}
    {s : Slice T} {back : Slice T → X} (table : m.as_mut x = ok (s, back)) :
    viewOf r x = s.val ∧ ∀ z, z.val.length = s.val.length → r.as_ref (back z) = ok z := by
  obtain ⟨_, _, table', is_⟩ := opens laws x
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (table.symm.trans table'))
  exact is_

/-- The length of a table opened for writing. -/
theorem table_size {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (laws : Machines.Storage.SliceLawful r m) {x : X}
    {s : Slice T} {back : Slice T → X} (table : m.as_mut x = ok (s, back)) {n k : Nat}
    (fits : (viewOf r x).length = n) (is_ : n = k) : s.val.length = k := by
  rw [← (written laws table).1, fits, is_]

/-- What the server reads of the settings that `keep` wrote to its six tables. -/
theorem keep_view {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (laws : MemoryLaws inst)
    {b : server.builder.Builder A} {l : server.builder.Layout}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su} (layout : LayoutOf b l)
    (fits : Fits inst l arenas) {s0 z0 back0 s1 z1 back1 s2 z2 back2 s3 z3 back3 s4 z4 back4 s5 z5
      back5}
    (mut0 : inst.coreconvertAsMutSelf_PoolsSlicePoolRowInst.as_mut arenas.pools = ok (s0, back0))
    (mut1 : inst.coreconvertAsMutSelf_ValuesSliceU8Inst.as_mut arenas.values = ok (s1, back1))
    (mut2 : inst.coreconvertAsMutSelf_ParametersSliceParamRowInst.as_mut arenas.parameters =
      ok (s2, back2))
    (mut3 : inst.coreconvertAsMutSelf_ClientParametersSliceClientParamRowInst.as_mut
      arenas.client_parameters = ok (s3, back3))
    (mut4 : inst.coreconvertAsMutSelf_ClassParametersSliceClassParamRowInst.as_mut
      arenas.class_parameters = ok (s4, back4))
    (mut5 : inst.coreconvertAsMutSelf_SubnetParametersSliceSubnetParamRowInst.as_mut
      arenas.subnet_parameters = ok (s5, back5))
    (keep : server.setup.Settings.keep b.settings s0 s1 s2 s3 s4 s5 =
      ok (.Ok (), z0, z1, z2, z3, z4, z5)) (rules : server.config.Rules) :
    server.Kept.view inst ⟨back0 z0, back1 z1, back2 z2, back3 z3, back4 z4, back5 z5, rules⟩ =
        ok ⟨z0, z1, z2, z3, z4, z5, rules⟩ ∧
      KeptRows b.settings ⟨z0, z1, z2, z3, z4, z5, rules⟩ ∧ z1.val.length = l.values.val := by
  have size0 := table_size laws.pools mut0 fits.pools layout.pools
  have size2 := table_size laws.parameters mut2 fits.parameters layout.parameters
  have size3 := table_size laws.clients mut3 fits.clients layout.client_parameters
  have size4 := table_size laws.classes mut4 fits.classes layout.class_parameters
  have size5 := table_size laws.subnets mut5 fits.subnets layout.subnet_parameters
  obtain ⟨values_, rows⟩ := keep_ok size0 size2 size3 size4 size5 keep rules
  refine ⟨?_, rows, values_.trans (table_size laws.values mut1 fits.values rfl)⟩
  unfold server.Kept.view
  rw [(written laws.pools mut0).2 _ (rows.pools.length_eq.symm.trans size0.symm),
    (written laws.values mut1).2 _ values_,
    (written laws.parameters mut2).2 _ (rows.explicit.length_eq.symm.trans size2.symm),
    (written laws.clients mut3).2 _ (rows.clients.length_eq.symm.trans size3.symm),
    (written laws.classes mut4).2 _ (rows.classes.length_eq.symm.trans size4.symm),
    (written laws.subnets mut5).2 _ (rows.subnets.length_eq.symm.trans size5.symm)]
  simp only [bind_ok]

/-- The effect lemma of `Builder::build_in`, for a server it made. -/
theorem build_in_ok {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (laws : MemoryLaws inst)
    {b : server.builder.Builder A} {now : fictionet_core.Time}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.Server M B O D Pl J Po Va Pa Cl Cs Su}
    (run : server.builder.Builder.build_in inst b now arenas = ok (.Ok s)) :
    ∃ ms : U64, ms.val = now.micros.val / 1000 ∧
      ∃ config l heads, Built inst b ms arenas s config l heads := by
  unfold server.builder.Builder.build_in at run
  obtain ⟨l, layout, run⟩ := try_ok run
  obtain ⟨rules, rules_, run⟩ := try_ok run
  obtain ⟨_, fits, run⟩ := try_ok run
  dsimp only at run
  obtain ⟨⟨s0, back0⟩, mut0, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s1, back1⟩, mut1, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s2, back2⟩, mut2, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s3, back3⟩, mut3, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s4, back4⟩, mut4, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨s5, back5⟩, mut5, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨r, z0, z1, z2, z3, z4, z5⟩, keep, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  simp only [Library.result_branch_ok, bind_ok, uncurry_apply_pair] at run
  obtain ⟨config, view, run⟩ := bind_ok_iff.1 run
  obtain ⟨_, sound, run⟩ := try_ok run
  obtain ⟨ms, read, value⟩ := Machines.as_millis_spec now
  rw [read, bind_ok] at run
  obtain ⟨heads, heads_, run⟩ := bind_ok_iff.1 run
  obtain ⟨⟨r, state⟩, restore, run⟩ := bind_ok_iff.1 run
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at run
  | Ok u =>
  obtain rfl := by simpa [Library.result_branch_ok] using run
  have layout := layout_ok layout
  have fits := fits_ok fits
  obtain ⟨view', rows, -⟩ :=
    keep_view laws layout fits mut0 mut1 mut2 mut3 mut4 mut5 keep rules
  cases ok_inj (view.symm.trans view')
  exact ⟨ms, value, _, l, heads, {
    layout, fits, view, rows
    time := by have := now.micros.hBounds; scalar_tac
    rules := rules_ok rules_
    sound := (sound_true _).1 sound
    first_head := DhcpEffect.sub_val heads_
    restored := restore_ok laws.toLaws restore }⟩

end DhcpServerBuild
