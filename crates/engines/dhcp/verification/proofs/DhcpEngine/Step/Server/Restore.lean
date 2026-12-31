import DhcpEngine.Effect.Server.Select.ConfigParam
import DhcpEngine.Effect.Server.State.BuildIn
import DhcpEngine.Effect.Server.Table.BindingFor
import DhcpEngine.Effect.Server.Table.BindingSound
import DhcpEngine.Effect.Server.Table.BindingsSound
import DhcpEngine.Effect.Server.Table.DeclinedRow
import DhcpEngine.Effect.Server.Table.DeclinedSound
import DhcpEngine.Effect.Server.Table.ParamsSound
import DhcpEngine.Lemmas.Server.CfgSound
import DhcpEngine.Lemmas.Server.Places.Inv
import DhcpEngine.Lemmas.Server.Vendor

/-! # The builder's server meets the invariant

`Builder::build_in` (`crates/engines/dhcp/src/server/builder.rs`) keeps the settings, checks them
(`config::sound`) and copies the rows a program stored, which `table::bindings_sound` and
`table::declined_sound` check: binding rows that the server writes, at most one per client of a
pool, and declined rows at most one per address. `built_inv`: the state it makes satisfies `Inv`.
Binding rows have distinct scoped keys: on the same pool their identities differ (`is_client_eq`),
and on different pools their subnets differ, since the pools do not overlap
(`sound_networkOf_inj`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerSound DhcpServerBuild DhcpServerSetup
open DhcpServerEffect (Scans refusal_none refusal_some usize_of)
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerRestore

variable {A M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-! ## Restored binding rows -/

/-- What `params_sound` checks: at most `PARAMS_MAX` entries, each inside
the parameter octets and of a configuration code. -/
theorem params_sound_ok (p : server.Params) (h : server.table.params_sound p = ok true) :
    p.count.val ≤ 154 ∧
      (∀ e ∈ p.entries.val.take p.count.val, e.start.val + e.length.val ≤ 308) ∧
      ∀ e ∈ p.entries.val.take p.count.val, Dhcp.isConfigParam (oct e.code) = true := by
  obtain ⟨hc, hrow⟩ := (DhcpServerEffect.params_sound_true p).1 h
  have hall : ∀ e ∈ p.entries.val.take p.count.val,
      e.start.val + e.length.val ≤ 308 ∧ Dhcp.isConfigParam (oct e.code) = true := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    simp only [List.length_take] at hk
    simp only [List.getElem_take]
    have r := hrow k (by omega)
    have hb := r.code
    rw [DhcpServerRecorded.config_param_spec, ok.injEq] at hb
    exact ⟨r.inside, hb⟩
  exact ⟨hc, fun e he => (hall e he).1, fun e he => (hall e he).2⟩

/-- A stored row that `binding_sound` passes is one the server writes. -/
theorem binding_sound_ok {config : server.config.Config} {b : server.Binding} {now : U64}
    (h : server.table.binding_sound config b now = ok (.Ok ())) : RowOk config now.val b := by
  have r := DhcpServerEffect.binding_sound_passes h
  obtain ⟨hps, hven⟩ := DhcpServerVendor.stored_sound_ok _ _ r.stored
  obtain ⟨hcount, hentries, hcodes⟩ := params_sound_ok b.params hps
  exact
    { pool := r.pool
      key := r.key
      hardware := r.hw_len
      count := hcount
      entries := hentries
      codes := hcodes
      expiry := fun t ht => by
        by_cases hlt : now.val < t.val
        · have := r.expiry t ht hlt
          omega
        · omega
      vendor := fun hsev => hven hsev ⟨hcount, hentries⟩ }

/-- `bindings_sound`: the stored rows are rows the server writes, and no two are of one client. -/
theorem bindings_sound_ok {config : server.config.Config} {rows : Slice server.Binding} {now : U64}
    (h : server.table.bindings_sound config rows now = ok (.Ok ())) :
    ∀ k (hk : k < rows.val.length), RowOk config now.val rows.val[k] ∧
      ∀ j (hj : j < k), server.table.is_client rows.val[j] rows.val[k].pool rows.val[k].key =
        ok false := by
  intro k hk
  obtain ⟨u, rfl⟩ := usize_of rows k hk
  have row := DhcpServerEffect.restored_passes hk (refusal_none.1
    ((DhcpServerEffect.bindings_sound_scans config rows now).passed h (fun i hi h => by
      obtain ⟨_, -, h⟩ := refusal_some.1 h
      cases h) u hk))
  refine ⟨binding_sound_ok row.sound, ?_⟩
  cases (DhcpServerEffect.binding_for_effect rows u _ _ (by omega) none).1 row.first with
  | none miss => exact fun j hj => miss j hj (by omega) (Nat.zero_le _)

/-! ## Restored declined rows -/

/-- `declined_sound`: no stored row is marked after the clock, and no two are of one address. -/
theorem declined_sound_ok {rows : Slice server.Declined} {now : U64}
    (h : server.table.declined_sound rows now = ok (.Ok ())) :
    ∀ k (hk : k < rows.val.length), rows.val[k].at_s.val ≤ now.val ∧
      ∀ j (hj : j < k), rows.val[j].address ≠ rows.val[k].address := by
  intro k hk
  obtain ⟨u, rfl⟩ := usize_of rows k hk
  have row := DhcpServerEffect.declinedRefusal_none
    ((DhcpServerEffect.declined_sound_scans rows now).passed h (fun i hi h => by
      unfold DhcpServerEffect.declinedRefusal at h
      split at h
      · simp at h
      obtain ⟨_ | _, -, h⟩ := DhcpServerEffect.bind_ok_iff.1 h <;> simp at h) u hk)
  refine ⟨val_le_of_not_lt row.1, fun j hj => ?_⟩
  have := ((DhcpServerEffect.declined_row_effect rows u _ (by omega) none).1 row.2).take_none
    (by omega) j hj (Nat.zero_le _)
  exact fun same => absurd this (by simp [DhcpServerEffect.declinedAt, same])

/-! ## The state built -/

/-- `build_in` changes the state it starts with by the stored rows and the free lists alone. -/
theorem built_state {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (laws : Laws inst)
    {b : server.builder.Builder A} {now : U64}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {l : server.builder.Layout} {heads : Usize}
    (built : Built inst b now arenas s config l heads) {now_s : U64} {rows : B} {declined : D}
    (restored : Restored inst (started b now arenas heads) s.state config b.settings.bindings
      b.settings.declined now_s rows declined) :
    (∃ places, s.state = { started b now arenas heads with
      bindings_len := b.settings.bindings.len, declined_len := b.settings.declined.len
      bindings := rows, declined, places }) ∧
      PlacesGeom inst s.state config ∧ PlacesCounts inst s.state config := by
  have sound := cfgOk_of built.rows built.rules built.sound
  have count := poolCount_kept built.rows
  have sum := DhcpServerPlacesInv.poolSum_eq_poolCount config sound
  have first := built.first_head
  rw [built.layout.declined, Nat.add_right_cancel_iff] at first
  have pools := built.rows.pools.length_eq
  exact DhcpServerPlacesInv.build_places_inv inst laws _ _ config
    (by rw [restored.bindings_length, Slice.len_val]; exact restored.bindings_room)
    (by rw [restored.declined_length, Slice.len_val]; exact restored.declined_room)
    (by dsimp only; omega)
    (by
      have := built.fits.places
      rw [built.layout.places] at this
      simp only [placesOf]
      omega)
    restored.built

/-- The state of a server that `build_in` made meets the invariant. -/
theorem built_inv {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su} (laws : Laws inst)
    {b : server.builder.Builder A} {now : U64}
    {arenas : server.Arenas M B O D Pl J Po Va Pa Cl Cs Su}
    {s : server.Server M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    {l : server.builder.Layout} {heads : Usize}
    (built : Built inst b now arenas s config l heads) :
    Inv inst config s.state ∧ offersOf inst s.state = [] := by
  have sound := cfgOk_of built.rows built.rules built.sound
  have count := poolCount_kept built.rows
  obtain ⟨now_s, rows, declined, restored⟩ := built.restored
  have bindings_ok := bindings_sound_ok restored.bindings_sound
  have declined_ok := declined_sound_ok restored.declined_sound
  have second : now_s.val = now.val / 1000 := by
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
    cases DhcpServerEffect.ok_inj (restored.second.symm.trans run)
    simpa using value
  obtain ⟨⟨places, same⟩, geom, counts⟩ := built_state laws built restored
  have rows_ : rowsOf inst s.state = b.settings.bindings.val := by
    rw [same, rowsOf]
    simpa using restored.bindings_rows
  have declined_ : declinedOf inst s.state = b.settings.declined.val := by
    rw [same, declinedOf]
    simpa using restored.declined_rows
  have offers_ : offersOf inst s.state = [] := by rw [same]; simp [offersOf]
  have now_ : nowOf s.state = now_s.val := by rw [same, second]; rfl
  refine ⟨?_, offers_⟩
  exact
    { sound
      now := by rw [same]; exact built.time
      blen := by
        rw [same]; dsimp only
        rw [restored.bindings_length, Slice.len_val]; exact restored.bindings_room
      olen := by rw [same]; simp
      dlen := by
        rw [same]; dsimp only
        rw [restored.declined_length, Slice.len_val]; exact restored.declined_room
      rows := fun x hx => by
        rw [rows_] at hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        rw [now_]
        exact (bindings_ok k hk).1
      offers := by rw [offers_]; exact fun _ h => nomatch h
      keys := by
        rw [rows_, List.pairwise_iff_getElem]
        intro i j hi hj hij heq
        obtain ⟨rowj, other⟩ := bindings_ok j hj
        have rowi := (bindings_ok i hi).1
        have hcl := other i hij
        rw [DhcpServerEffect.is_client_eq _ _ _ rowi.key rowj.key, Result.ok.injEq,
          decide_eq_false_iff_not] at hcl
        simp only [scopedOf, Dhcp.ClientKey.scoped.injEq] at heq
        obtain ⟨hnet, hkey⟩ := heq
        refine hcl ⟨sound_networkOf_inj config sound _ _ rowi.pool rowj.pool ?_, hkey⟩
        simp only [networkOf, List.getElem?_eq_getElem rowi.pool,
          List.getElem?_eq_getElem rowj.pool, Option.map_some, Option.getD_some] at hnet ⊢
        rw [hnet]
      offerAddrs := by rw [offers_]; exact .nil
      declAddrs := by
        rw [declined_, List.pairwise_iff_getElem]
        exact fun i j hi hj hij => (declined_ok j hj).2 i hij
      declTimes := fun d hd => by
        rw [declined_] at hd
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
        rw [now_]
        exact (declined_ok k hk).1
      joined := by
        rw [same]; dsimp only
        rw [built.fits.joined, built.layout.joined]
      outsideMax := by
        rw [same]; dsimp only
        rw [restored.declined_length, built.fits.declined, built.layout.declined, count,
          Nat.add_comm]
      outsideRows := by
        rw [declined_, same]
        exact restored.outside_room
      placesGeom := geom
      placesCounts := counts }

end DhcpServerRestore
