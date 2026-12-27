import DhcpEngine.Lemmas.Server.Sound
import DhcpEngine.Effect.Server.Table.IsClient
import DhcpEngine.Effect.Server.Table.BindingsSound
import DhcpEngine.Effect.Server.Table.BindingSound
import DhcpEngine.Effect.Server.Table.ParamsSound
import DhcpEngine.Effect.Server.Table.FirstOfClient
import DhcpEngine.Effect.Server.Table.DeclinedSound
import DhcpEngine.Effect.Server.Table.DeclinedRow
import DhcpEngine.Lemmas.Server.Run
import DhcpEngine.Lemmas.Server.Grant.Dest
import DhcpEngine.Lemmas.Server.Vendor
import DhcpEngine.Lemmas.Server.Count
import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Effect.Server.Request.JoinedBytes
import DhcpEngine.Effect.Server.Top.New
import DhcpEngine.Lemmas.Server.Places.Inv

/-! # `Server::new` establishes the invariant

`Server::new` (`crates/engines/dhcp/src/server.rs`) takes a configuration
`config::sound` accepts, a clock no later than `LIMIT`, and the rows a
caller restores after a restart, which `table::bindings_sound` and
`table::declined_sound` check: binding rows the server writes, at most one
per client of a pool, and declined rows at most one per address.
`new_contract`: the server it returns satisfies `Inv`. Distinct binding
rows have distinct scoped keys: on the same pool their identities differ
(`same_key_eq`), and on different pools their subnets differ, since a
sound configuration's pools do not overlap (`sound_networkOf_inj`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerSound

namespace DhcpServerRestore

variable {M B O D Pl J : Type}

/-! ## Clients -/

/-- `is_client` on keys of at most 255 octets: the same pool row and the
same identity. -/
theorem is_client_eq (b : server.Binding) (pool : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b pool key = ok (decide (b.pool = pool ∧ keyOf b.key = keyOf key)) :=
  DhcpServerEffect.is_client_eq b pool key hb hk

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

/-- A restored row `binding_sound` passed is one the server writes. -/
theorem binding_sound_ok (config : server.config.Config) (b : server.Binding) (now : U64)
    (h : server.table.binding_sound config b now = ok true) : RowOk config now.val b := by
  have r := (DhcpServerEffect.binding_sound_true config b now).1 h
  have hexp : ∀ t, b.expires_s = some t → t.val < now.val + 4294967295 := by
    intro t ht
    by_cases hlt : now.val < t.val
    · have := r.expiry t ht hlt
      omega
    · omega
  obtain ⟨hps, hven⟩ := DhcpServerVendor.stored_sound_ok _ _ r.stored
  obtain ⟨hcount, hentries, hcodes⟩ := params_sound_ok b.params hps
  exact
    { pool := r.pool
      key := r.key
      hardware := r.hw_len
      count := hcount
      entries := hentries
      codes := hcodes
      expiry := hexp
      vendor := fun hsev => hven hsev ⟨hcount, hentries⟩ }

theorem usize_exists (k : Nat) (len : Usize) (h : k < len.val) : ∃ u : Usize, u.val = k :=
  ⟨UScalar.ofNatCore k (by have := len.hmax; omega), UScalar.ofNatCore_val_eq _⟩

/-- When `first_of_client` passes row `k`, no row before it is of the
same client. -/
theorem first_of_client_ok (rows : Slice server.Binding) (k : Usize)
    (hk : k.val < rows.val.length) (h : server.table.first_of_client rows k = ok true) :
    ∀ j (hj : j < k.val), server.table.is_client (rows.val[j]'(by omega))
      (rows.val[k.val]'hk).pool (rows.val[k.val]'hk).key = ok false := by
  have ho := (DhcpServerEffect.first_of_client_true rows k hk).1 h
  rw [DhcpServerEffect.binding_for_effect rows k _ _ (by omega)] at ho
  cases ho with
  | none miss => exact fun j hj => miss j hj (by omega) (Nat.zero_le _)

theorem bindings_sound_len (config : server.config.Config) (rows : Slice server.Binding)
    (len : Usize) (now : U64) (h : server.table.bindings_sound config rows len now = ok true) :
    len.val ≤ rows.val.length := by
  obtain ⟨hl, -⟩ := (DhcpServerEffect.bindings_sound_true config rows len now).1 h
  exact hl

/-- `bindings_sound`: the restored rows are rows the server writes, and no
two are of the same client. -/
theorem bindings_sound_ok (config : server.config.Config) (rows : Slice server.Binding)
    (len : Usize) (now : U64) (h : server.table.bindings_sound config rows len now = ok true)
    (hlen : len.val ≤ rows.val.length) :
    ∀ k (hk : k < len.val), RowOk config now.val (rows.val[k]'(by omega)) ∧
      ∀ j (hj : j < k), server.table.is_client (rows.val[j]'(by omega))
        (rows.val[k]'(by omega)).pool (rows.val[k]'(by omega)).key = ok false := by
  obtain ⟨_, hall⟩ := (DhcpServerEffect.bindings_sound_true config rows len now).1 h
  intro k hk
  obtain ⟨u, rfl⟩ := usize_exists k len hk
  have row := hall u hk
  exact ⟨binding_sound_ok config _ now row.sound, first_of_client_ok rows u (by omega) row.first⟩

/-! ## Restored declined rows -/

theorem declined_sound_len (rows : Slice server.Declined) (len : Usize) (now : U64)
    (h : server.table.declined_sound rows len now = ok true) : len.val ≤ rows.val.length := by
  obtain ⟨hl, -⟩ := (DhcpServerEffect.declined_sound_true rows len now).1 h
  exact hl

/-- `declined_sound`: no restored declined row is marked after the clock. -/
theorem declined_sound_times (rows : Slice server.Declined) (len : Usize) (now : U64)
    (h : server.table.declined_sound rows len now = ok true) (hlen : len.val ≤ rows.val.length) :
    ∀ k (hk : k < len.val), (rows.val[k]'(by omega)).at_s.val ≤ now.val := by
  obtain ⟨_, hall⟩ := (DhcpServerEffect.declined_sound_true rows len now).1 h
  intro k hk
  obtain ⟨u, rfl⟩ := usize_exists k len hk
  exact val_le_of_not_lt (hall u hk).marked

/-- `declined_sound`: no two restored declined rows of one address. -/
theorem declined_sound_ok (rows : Slice server.Declined) (len : Usize) (now : U64)
    (h : server.table.declined_sound rows len now = ok true) (hlen : len.val ≤ rows.val.length) :
    ∀ j k (hj : j < k) (hk : k < len.val),
      (rows.val[j]'(by omega)).address ≠ (rows.val[k]'(by omega)).address := by
  obtain ⟨_, hall⟩ := (DhcpServerEffect.declined_sound_true rows len now).1 h
  intro j k hj hk
  obtain ⟨u, rfl⟩ := usize_exists k len hk
  have ho := (DhcpServerEffect.declined_row_effect rows u _ (by omega) none).1 (hall u hk).alone
  have := ho.take_none (by omega) j hj (Nat.zero_le _)
  simpa [DhcpServerEffect.declinedAt] using this

/-! ## The constructor -/

theorem new_contract (inst : server.Memory M B O D Pl J) : NewContract inst := by
  intro laws config arenas now restored s0 h
  cases (DhcpEffect.Server.new_effect inst config arenas now restored _).mp h with
  | @made sj sd spl inside i3 lists need z sb outside built
      hgt hb hsj hjl hsd hin hlt hi3 hlists hspl hneed hpl hz hsb hb1 hb2 hout hgt2 hbuilt =>
    ?_
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  have hnow : now.val ≤ 2 ^ 62 := by have := val_le_of_not_lt hgt; omega
  -- the joined-value arena
  have hjb : server.request.JOINED_BYTES.val = 196521 := DhcpServerEffect.JOINED_BYTES_val
  have hjlen : 196521 ≤ sj.val.length := by
    have := val_le_of_not_lt hjl
    rw [hjb] at this
    simpa using this
  -- helper for casting a slice length from `Usize` to `U64`
  have hcastLen : ∀ {α : Type} (sl : Slice α),
      (UScalar.cast .U64 (Slice.len sl) : U64).val = sl.val.length := by
    intro α sl
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have hp : sl.val.length ≤ Usize.max := sl.property
    have hm : Usize.max + 1 = 2 ^ System.Platform.numBits := Usize.cMax_bound'.2
    have h64 : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    simp only [Slice.len, UScalarTy.numBits, Usize.ofNatCore, UScalar.val]
    omega
  -- the declined arena: a row per pool address and the rows outside
  have hrowsv : (UScalar.cast .U64 (Slice.len sd) : U64).val = sd.val.length := hcastLen sd
  have hplv : (UScalar.cast .U64 (Slice.len spl) : U64).val = spl.val.length := hcastLen spl
  have hpoolsv : (UScalar.cast .U64 (Slice.len config.pools) : U64).val = config.pools.val.length :=
    hcastLen config.pools
  obtain ⟨inside', hin', hinv⟩ := DhcpServerEffect.pool_addresses_spec config.pools
  have e := DhcpServerEffect.ok_inj (hin.symm.trans hin')
  subst e
  have hle : inside.val ≤ sd.val.length := by
    have := val_le_of_not_lt hlt; rw [hrowsv] at this; exact this
  obtain ⟨i3', hi3', hi3v⟩ := Library.ok_of_spec
    (U64.sub_spec (x := UScalar.cast .U64 (Slice.len sd)) (y := inside) (by rw [hrowsv]; exact hle))
  have e := DhcpServerEffect.ok_inj (hi3.symm.trans hi3')
  subst e
  have hi3v' : i3.val = sd.val.length - inside.val := by rw [hi3v.1, hrowsv]
  have hmaxv : (UScalar.cast .Usize i3 : Usize).val = sd.val.length - poolCount config.pools.val := by
    rw [UScalar.cast_val_eq, hi3v', hinv]
    apply Nat.mod_eq_of_lt
    have := sd.property
    simp [UScalarTy.numBits] at *
    scalar_tac
  have hheadsv : (UScalar.cast .Usize inside : Usize).val = poolCount config.pools.val := by
    rw [UScalar.cast_val_eq, hinv]
    apply Nat.mod_eq_of_lt
    have := sd.property
    simp [UScalarTy.numBits] at *
    scalar_tac
  have hlistsv : lists.val = 2 * config.pools.val.length := by
    have he := UScalar.mul_equiv 2#u64 (UScalar.cast .U64 (Slice.len config.pools))
    have hlists' : (2#u64).mul (UScalar.cast .U64 (Slice.len config.pools)) = ok lists := hlists
    rw [hlists'] at he
    simp only [Result.match.ok] at he
    have := he.2.1
    rw [hpoolsv] at this
    simpa using this
  have hneedv : need.val = inside.val + lists.val := by
    have he := UScalar.add_equiv inside lists
    rw [hneed] at he
    simp only [Result.match.ok] at he
    exact he.2.1
  have hspl_ge : (UScalar.cast .Usize inside : Usize).val + 2 * config.pools.val.length ≤
      spl.val.length := by
    have := val_le_of_not_lt hpl
    rw [hplv, hneedv, hlistsv, hinv] at this
    omega
  have hsumEq : poolSum config.pools.val = poolCount config.pools.val :=
    DhcpServerPlacesInv.poolSum_eq_poolCount config hb
  obtain ⟨z', hz', hzv⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
  have e := DhcpServerEffect.ok_inj (hz.symm.trans hz')
  subst e
  have hdlen0 := declined_sound_len sd restored.declined z hb2
  obtain ⟨outside', hout', houtv⟩ :=
    DhcpServerCount.outside_rows_spec sd restored.declined config.pools hdlen0
  have e := DhcpServerEffect.ok_inj (hout.symm.trans hout')
  subst e
  have houtle : outside.val ≤ (UScalar.cast .Usize i3 : Usize).val := val_le_of_not_lt hgt2
  have hvb := viewOf_of _ _ _ hsb
  have hvd := viewOf_of _ _ _ hsd
  have hvp := viewOf_of _ _ _ hspl
  have hblen := bindings_sound_len config sb restored.bindings z hb1
  have hrows := bindings_sound_ok config sb restored.bindings z hb1 hblen
  have hdlen := declined_sound_len sd restored.declined z hb2
  have hdecl := declined_sound_ok sd restored.declined z hb2 hdlen
  have htimes := declined_sound_times sd restored.declined z hb2 hdlen
  have hz' : z.val = now.val / 1000 := by simpa using hzv
  set sInit : server.Server M B O D Pl J := {
    now_ms := now
    bindings_len := restored.bindings
    offers_len := 0#usize
    declined_len := restored.declined
    declined_outside_max := UScalar.cast .Usize i3
    heads := UScalar.cast .Usize inside
    config := config
    arenas := arenas }
  obtain ⟨⟨p', rfl⟩, hgeom, hcounts⟩ := DhcpServerPlacesInv.build_places_inv inst laws sInit s0
    (by simp only [sInit, hvb]; exact hblen)
    (by simp only [sInit, hvd]; exact hdlen)
    (by simp only [sInit, hsumEq, hheadsv]; exact le_refl _)
    (by simp only [sInit, placesOf, hvp]; exact hspl_ge)
    hbuilt
  refine
    { cfg := rfl
      sound := hb
      now := hnow
      blen := ?_
      olen := ?_
      dlen := ?_
      rows := ?_
      offers := ?_
      keys := ?_
      offerAddrs := ?_
      declAddrs := ?_
      declTimes := ?_
      joined := by rw [viewOf_of _ _ _ hsj]; exact hjlen
      outsideMax := by rw [hvd, hmaxv]; omega
      outsideRows := by
        simp only [sInit, declinedOf, hvd]
        rw [← houtv]
        exact houtle
      placesGeom := hgeom
      placesCounts := hcounts }
  · simp only [sInit, hvb]; exact hblen
  · simp [sInit]
  · simp only [sInit, hvd]; exact hdlen
  · intro b hbm
    simp only [sInit, rowsOf, hvb] at hbm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hbm
    simp only [List.length_take] at hk
    simp only [sInit, List.getElem_take, nowOf, ← hz']
    exact (hrows k (by omega)).1
  · intro o ho
    simp [sInit, offersOf] at ho
  · simp only [sInit, rowsOf, hvb]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    simp only [List.length_take] at hi hj
    simp only [List.getElem_take] at heq
    have hri := (hrows i (by omega)).1
    have hrj := (hrows j (by omega)).1
    have hcl := (hrows j (by omega)).2 i hij
    rw [is_client_eq _ _ _ hri.key hrj.key] at hcl
    simp only [Result.ok.injEq, decide_eq_false_iff_not] at hcl
    apply hcl
    simp only [scopedOf, Dhcp.ClientKey.scoped.injEq] at heq
    obtain ⟨hnet, hkey⟩ := heq
    refine ⟨?_, hkey⟩
    have hni : networkOf config.pools.val (sb.val[i]'(by omega)).pool =
        some (ip (config.pools.val[(sb.val[i]'(by omega)).pool.val]'hri.pool).network) := by
      simp [networkOf, List.getElem?_eq_getElem hri.pool]
    have hnj : networkOf config.pools.val (sb.val[j]'(by omega)).pool =
        some (ip (config.pools.val[(sb.val[j]'(by omega)).pool.val]'hrj.pool).network) := by
      simp [networkOf, List.getElem?_eq_getElem hrj.pool]
    rw [hni, hnj] at hnet
    simp only [Option.getD_some] at hnet
    exact sound_networkOf_inj config hb _ _ hri.pool hrj.pool (by rw [hni, hnj, hnet])
  · simp [sInit, offersOf]
  · simp only [sInit, declinedOf, hvd]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_take] at hi hj
    simp only [List.getElem_take]
    exact hdecl i j hij (by omega)
  · intro d hd
    simp only [sInit, declinedOf, hvd] at hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
    simp only [List.length_take] at hk
    simp only [sInit, List.getElem_take, nowOf, ← hz']
    exact htimes k (by omega)

/-- `Server::new` holds no offer. -/
theorem new_offers (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (arenas : server.Arenas M B O D Pl J) (now : U64) (restored : server.Restored)
    (s0 : server.Server M B O D Pl J)
    (h : server.Server.new inst config arenas now restored = ok (some s0)) :
    offersOf inst s0 = [] := by
  cases (DhcpEffect.Server.new_effect inst config arenas now restored _).mp h with
  | made _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbuilt =>
    obtain ⟨_, rfl⟩ := DhcpServerUpkeep.build_places_frame inst _ _ hbuilt
    simp [offersOf]

end DhcpServerRestore
