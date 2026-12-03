import DhcpEngineServerKey
import DhcpEngineServerRun
import DhcpEngineServerGrantDest
import DhcpEngineServerVendor
import DhcpEngineServerCount
import DhcpEngineServerPlacesFrameBuild

/-! # `Server::new` establishes the invariant

`Server::new` (`engines/dhcp/src/server.rs`) takes a configuration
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
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerSound DhcpServerKey

namespace DhcpServerRestore

/-! ## Clients -/

/-- `is_client` on keys of at most 255 octets: the same pool row and the
same identity. -/
theorem is_client_eq (b : server.Binding) (pool : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b pool key = ok (decide (b.pool = pool ∧ keyOf b.key = keyOf key)) := by
  unfold server.table.is_client
  by_cases hp : b.pool = pool
  · subst hp
    simp [same_key_eq _ _ hb hk]
  · have hne : (b.pool != pool) = true := by simpa using hp
    simp only [hne, ↓reduceIte, hp, false_and, decide_false]

/-- When `binding_for` finds no row from `i` on, none of them is the client's. -/
theorem binding_for_loop_none (rows : Slice server.Binding) (len pool : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (n : Nat) (i : Usize), len.val - i.val = n →
      server.table.binding_for_loop rows len pool key i = ok none →
      ∀ k (hk : k < len.val), i.val ≤ k →
        server.table.is_client (rows.val[k]'(by omega)) pool key = ok false := by
  intro n
  induction n with
  | zero =>
    intro i hn _ k hk hik
    omega
  | succ m ih =>
    intro i hn h k hk hik
    have hi : i.val < len.val := by omega
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    have hmax : rows.val.length ≤ Usize.max := rows.property
    rw [server.table.binding_for_loop] at h
    simp only [hlt, ↓reduceIte, index_ok rows i (by omega), bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [hi1, bind_ok] at h
      rcases Nat.lt_or_eq_of_le hik with hlt' | heq
      · exact ih i1 (by omega) h k hk (by omega)
      · subst heq
        exact hb

/-! ## Restored binding rows -/

theorem key_bytes_max : server.KEY_BYTES_MAX = 255#usize := by
  unfold server.KEY_BYTES_MAX; rfl

theorem params_max : server.PARAMS_MAX = 154#usize := by
  unfold server.PARAMS_MAX; rfl

theorem param_bytes_max : server.PARAM_BYTES_MAX = 308#usize := by
  unfold server.PARAM_BYTES_MAX; rfl

theorem remaining_s : server.table.REMAINING_S = 4294967295#u64 := by
  unfold server.table.REMAINING_S; rfl

theorem cast_usize_val {ty : UScalarTy} (x : UScalar ty) (hx : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := DhcpEngineValues.usize_big32
  simp only [UScalarTy.numBits] at *
  omega

theorem stored_len (a : Array server.Stored 154#usize) : a.val.length = 154 := by simp

/-- Every entry `params_sound` passed lies in the parameter octets and has a
configuration code (`select::config_param`). -/
theorem params_sound_loop_ok (cnt : Usize) (a : Array server.Stored 154#usize)
    (o : Array U8 308#usize) (hc : cnt.val ≤ 154) :
    ∀ (n : Nat) (i : Usize), cnt.val - i.val = n →
      server.table.params_sound_loop cnt a o i = ok true →
      ∀ k (hk : k < cnt.val), i.val ≤ k →
        (a.val[k]'(by rw [stored_len a]; omega)).start.val +
          (a.val[k]'(by rw [stored_len a]; omega)).length.val ≤ 308 ∧
        Dhcp.isConfigParam (oct (a.val[k]'(by rw [stored_len a]; omega)).code) = true := by
  have halen : a.val.length = 154 := stored_len a
  intro n
  induction n with
  | zero =>
    intro i hn _ k hk hik
    omega
  | succ m ih =>
    intro i hn h k hk hik
    have hi : i.val < cnt.val := by omega
    have hlt : i < cnt := (UScalar.lt_equiv _ _).2 hi
    rw [server.table.params_sound_loop] at h
    have hidx : Array.index_usize a i = ok (a.val[i.val]'(by omega)) := by
      simp [Array.index_usize, List.getElem?_eq_getElem (show i.val < a.val.length by omega)]
    simp only [hlt, ↓reduceIte, hidx, lift, bind_ok] at h
    set e := a.val[i.val]'(by omega) with he
    have hs16 : e.start.val < 2 ^ 16 := by scalar_tac
    have hl8 : e.length.val < 2 ^ 8 := by scalar_tac
    have hcs := cast_usize_val e.start (by omega)
    have hcl := cast_usize_val e.length (by omega)
    obtain ⟨en, hen, henv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize e.start) (y := UScalar.cast .Usize e.length)
        (by have := DhcpEngineValues.usize_big32; scalar_tac))
    rw [hen, bind_ok, param_bytes_max] at h
    split_ifs at h with hgt
    · simp at h
    have hend : en.val ≤ 308 := by
      have := val_le_of_not_lt hgt; simpa using this
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      cases b1 with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize).val = 1 := rfl
        rw [hi3, bind_ok] at h
        rcases Nat.lt_or_eq_of_le hik with hlt' | heq
        · exact ih i3 (by omega) h k hk (by omega)
        · subst heq
          rw [henv, hcs, hcl] at hend
          rw [DhcpServerRecorded.config_param_spec, ok.injEq] at hb
          exact ⟨hend, hb⟩

/-- What `params_sound` checks: at most `PARAMS_MAX` entries, each inside
the parameter octets and of a configuration code. -/
theorem params_sound_ok (p : server.Params) (h : server.table.params_sound p = ok true) :
    p.count.val ≤ 154 ∧
      (∀ e ∈ p.entries.val.take p.count.val, e.start.val + e.length.val ≤ 308) ∧
      ∀ e ∈ p.entries.val.take p.count.val, Dhcp.isConfigParam (oct e.code) = true := by
  unfold server.table.params_sound at h
  rw [params_max] at h
  split_ifs at h with hgt
  · simp at h
  have hc : p.count.val ≤ 154 := by
    have := val_le_of_not_lt hgt; simpa using this
  have hall : ∀ e ∈ p.entries.val.take p.count.val,
      e.start.val + e.length.val ≤ 308 ∧ Dhcp.isConfigParam (oct e.code) = true := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    simp only [List.length_take] at hk
    simp only [List.getElem_take]
    exact params_sound_loop_ok p.count p.entries p.octets hc _ 0#usize rfl h k (by omega)
      (by simp)
  exact ⟨hc, fun e he => (hall e he).1, fun e he => (hall e he).2⟩

/-- A restored row `binding_sound` passed is one the server writes. -/
theorem binding_sound_ok (config : server.config.Config) (b : server.Binding) (now : U64)
    (h : server.table.binding_sound config b now = ok true) : RowOk config now.val b := by
  unfold server.table.binding_sound at h
  dsimp only at h
  rw [key_bytes_max] at h
  have hplen : (Slice.len config.pools).val = config.pools.val.length := by simp [Slice.len]
  split_ifs at h with h1 h2 hhw
  · simp at h
  · simp at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    simp at h
  have hpool : b.pool.val < config.pools.val.length := by
    have := val_lt_of_not_le h1; omega
  have hkey : b.key.length.val ≤ 255 := by
    have := val_le_of_not_lt h2; simpa using this
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  split_ifs at h with h3
  · simp at h
  rw [index_ok config.pools b.pool hpool, bind_ok, on_pool_eq, bind_ok] at h
  split_ifs at h with h4
  swap
  · simp at h
  have hexp : (∀ t, b.expires_s = some t → t.val < now.val + 4294967295) ∧
      server.table.stored_sound config.vendor_items b.params = ok true := by
    cases hx : b.expires_s with
    | none =>
      rw [hx] at h
      exact ⟨fun _ ht => absurd ht (by simp), h⟩
    | some t =>
      rw [hx] at h
      simp only at h
      split_ifs at h with h5
      · obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := t) (y := now) (by have := (UScalar.lt_equiv _ _).1 h5; omega))
        rw [hz, Result.ok.injEq] at hi1
        subst hi1
        rw [remaining_s] at h
        split_ifs at h with h6
        · simp at h
        have : z.val < 4294967295 := by
          have := val_lt_of_not_le h6; simpa using this
        refine ⟨fun t' ht' => ?_, h⟩
        cases ht'
        omega
      · refine ⟨fun t' ht' => ?_, h⟩
        cases ht'
        have := val_le_of_not_lt h5
        omega
  obtain ⟨hps, hven⟩ := DhcpServerVendor.stored_sound_ok _ _ hexp.2
  obtain ⟨hcount, hentries, hcodes⟩ := params_sound_ok b.params hps
  exact
    { pool := hpool
      key := hkey
      count := hcount
      entries := hentries
      codes := hcodes
      expiry := hexp.1
      vendor := fun hsev => hven hsev ⟨hcount, hentries⟩ }

/-- What `bindings_sound` passed: every row from `i` on is one the server
writes, and no row before it is of the same client. -/
theorem bindings_sound_loop_ok (config : server.config.Config) (rows : Slice server.Binding)
    (len : Usize) (now : U64) (hlen : len.val ≤ rows.val.length) :
    ∀ (n : Nat) (i : Usize), len.val - i.val = n →
      server.table.bindings_sound_loop config.pools config.values config.explicit
        config.clients config.classes config.subnets config.recognized config.host
        config.default_lease config.maximum_lease config.lease_requests config.offer_hold_ms
        config.decline_probation_s config.unicast config.boot_server config.server_name
        config.boot_file config.client_id_bytes_max config.vendor_items
        config.hardware_clients_max rows len now i = ok true →
      ∀ k : Usize, (hk : k.val < len.val) → i.val ≤ k.val →
        server.table.binding_sound config (rows.val[k.val]'(by omega)) now = ok true ∧
          server.table.first_of_client rows k = ok true := by
  intro n
  induction n with
  | zero =>
    intro i hn _ k hk hik
    omega
  | succ m ih =>
    intro i hn h k hk hik
    have hi : i.val < len.val := by omega
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    have hmax : rows.val.length ≤ Usize.max := rows.property
    rw [server.table.bindings_sound_loop] at h
    simp only [hlt, ↓reduceIte, index_ok rows i (by omega), bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    cases b with
    | false => simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      cases b1 with
      | false => simp at h
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
        cases b3 with
        | false => simp at h
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec
            (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
          have h1 : (1#usize).val = 1 := rfl
          rw [hi4, bind_ok] at h
          rcases Nat.lt_or_eq_of_le hik with hlt' | heq
          · exact ih i4 (by omega) h k hk (by omega)
          · have hki : k = i := UScalar.eq_of_val_eq heq.symm
            subst hki
            exact ⟨hb, hb1⟩

theorem usize_exists (k : Nat) (len : Usize) (h : k < len.val) : ∃ u : Usize, u.val = k :=
  ⟨UScalar.ofNatCore k (by have := len.hmax; omega), UScalar.ofNatCore_val_eq _⟩

/-- When `first_of_client` passes row `k`, no row before it is of the
same client. -/
theorem first_of_client_ok (rows : Slice server.Binding) (k : Usize)
    (hk : k.val < rows.val.length) (h : server.table.first_of_client rows k = ok true) :
    ∀ j (hj : j < k.val), server.table.is_client (rows.val[j]'(by omega))
      (rows.val[k.val]'hk).pool (rows.val[k.val]'hk).key = ok false := by
  unfold server.table.first_of_client at h
  rw [index_ok rows k hk, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | some _ => simp at h
  | none =>
    intro j hj
    exact binding_for_loop_none rows k _ _ (by omega) _ 0#usize rfl ho j hj (by simp)

theorem bindings_sound_len (config : server.config.Config) (rows : Slice server.Binding)
    (len : Usize) (now : U64) (h : server.table.bindings_sound config rows len now = ok true) :
    len.val ≤ rows.val.length := by
  unfold server.table.bindings_sound at h
  dsimp only at h
  split_ifs at h with hgt
  · simp at h
  · have := val_le_of_not_lt hgt; simpa [Slice.len] using this

/-- `bindings_sound`: the restored rows are rows the server writes, and no
two are of the same client. -/
theorem bindings_sound_ok (config : server.config.Config) (rows : Slice server.Binding)
    (len : Usize) (now : U64) (h : server.table.bindings_sound config rows len now = ok true)
    (hlen : len.val ≤ rows.val.length) :
    ∀ k (hk : k < len.val), RowOk config now.val (rows.val[k]'(by omega)) ∧
      ∀ j (hj : j < k), server.table.is_client (rows.val[j]'(by omega))
        (rows.val[k]'(by omega)).pool (rows.val[k]'(by omega)).key = ok false := by
  unfold server.table.bindings_sound at h
  dsimp only at h
  split_ifs at h with hgt
  · simp at h
  intro k hk
  obtain ⟨u, rfl⟩ := usize_exists k len hk
  obtain ⟨hbs, hfirst⟩ :=
    bindings_sound_loop_ok config rows len now hlen _ 0#usize rfl h u hk (by simp)
  exact ⟨binding_sound_ok config _ now hbs, first_of_client_ok rows u (by omega) hfirst⟩

/-! ## Restored declined rows -/

theorem declined_row_loop_none (rows : Slice server.Declined) (len : Usize) (addr : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (n : Nat) (i : Usize), len.val - i.val = n →
      server.table.declined_row_loop rows len addr i = ok none →
      ∀ k (hk : k < len.val), i.val ≤ k → (rows.val[k]'(by omega)).address ≠ addr := by
  intro n
  induction n with
  | zero =>
    intro i hn _ k hk hik
    omega
  | succ m ih =>
    intro i hn h k hk hik
    have hi : i.val < len.val := by omega
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    have hmax : rows.val.length ≤ Usize.max := rows.property
    rw [server.table.declined_row_loop] at h
    simp only [hlt, ↓reduceIte, index_ok rows i (by omega), bind_ok] at h
    split_ifs at h with heq
    · simp at h
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [hi1, bind_ok] at h
      rcases Nat.lt_or_eq_of_le hik with hlt' | hik'
      · exact ih i1 (by omega) h k hk (by omega)
      · subst hik'
        exact heq

theorem declined_sound_loop_ok (rows : Slice server.Declined) (len : Usize) (now : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (n : Nat) (i : Usize), len.val - i.val = n →
      server.table.declined_sound_loop rows len now i = ok true →
      ∀ k : Usize, (hk : k.val < len.val) → i.val ≤ k.val →
        server.table.declined_row_loop rows k (rows.val[k.val]'(by omega)).address 0#usize =
          ok none := by
  intro n
  induction n with
  | zero =>
    intro i hn _ k hk hik
    omega
  | succ m ih =>
    intro i hn h k hk hik
    have hi : i.val < len.val := by omega
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    have hmax : rows.val.length ≤ Usize.max := rows.property
    rw [server.table.declined_sound_loop] at h
    simp only [hlt, ↓reduceIte, index_ok rows i (by omega), bind_ok] at h
    split_ifs at h with hgt
    · simp at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | some _ => simp at h
    | none =>
      dsimp only at h
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [hi1, bind_ok] at h
      rcases Nat.lt_or_eq_of_le hik with hlt' | hik'
      · exact ih i1 (by omega) h k hk (by omega)
      · have hki : k = i := UScalar.eq_of_val_eq hik'.symm
        subst hki
        exact ho

theorem declined_sound_len (rows : Slice server.Declined) (len : Usize) (now : U64)
    (h : server.table.declined_sound rows len now = ok true) : len.val ≤ rows.val.length := by
  unfold server.table.declined_sound at h
  dsimp only at h
  split_ifs at h with hgt
  · simp at h
  · have := val_le_of_not_lt hgt; simpa [Slice.len] using this

theorem declined_sound_loop_times (rows : Slice server.Declined) (len : Usize) (now : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∀ (n : Nat) (i : Usize), len.val - i.val = n →
      server.table.declined_sound_loop rows len now i = ok true →
      ∀ k (hk : k < len.val), i.val ≤ k → (rows.val[k]'(by omega)).at_s.val ≤ now.val := by
  intro n
  induction n with
  | zero =>
    intro i hn _ k hk hik
    omega
  | succ m ih =>
    intro i hn h k hk hik
    have hi : i.val < len.val := by omega
    have hlt : i < len := (UScalar.lt_equiv _ _).2 hi
    have hmax : rows.val.length ≤ Usize.max := rows.property
    rw [server.table.declined_sound_loop] at h
    simp only [hlt, ↓reduceIte, index_ok rows i (by omega), bind_ok] at h
    split_ifs at h with hgt
    · simp at h
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    cases o with
    | some _ => simp at h
    | none =>
      dsimp only at h
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize).val = 1 := rfl
      rw [hi1, bind_ok] at h
      rcases Nat.lt_or_eq_of_le hik with hlt' | hik'
      · exact ih i1 (by omega) h k hk (by omega)
      · subst hik'
        exact val_le_of_not_lt hgt

/-- `declined_sound`: no restored declined row is marked after the clock. -/
theorem declined_sound_times (rows : Slice server.Declined) (len : Usize) (now : U64)
    (h : server.table.declined_sound rows len now = ok true) (hlen : len.val ≤ rows.val.length) :
    ∀ k (hk : k < len.val), (rows.val[k]'(by omega)).at_s.val ≤ now.val := by
  unfold server.table.declined_sound at h
  dsimp only at h
  split_ifs at h with hgt
  · simp at h
  intro k hk
  exact declined_sound_loop_times rows len now hlen _ 0#usize rfl h k hk (by simp)

/-- `declined_sound`: no two restored declined rows of one address. -/
theorem declined_sound_ok (rows : Slice server.Declined) (len : Usize) (now : U64)
    (h : server.table.declined_sound rows len now = ok true) (hlen : len.val ≤ rows.val.length) :
    ∀ j k (hj : j < k) (hk : k < len.val),
      (rows.val[j]'(by omega)).address ≠ (rows.val[k]'(by omega)).address := by
  unfold server.table.declined_sound at h
  dsimp only at h
  split_ifs at h with hgt
  · simp at h
  intro j k hj hk
  obtain ⟨u, rfl⟩ := usize_exists k len hk
  have ho := declined_sound_loop_ok rows len now hlen _ 0#usize rfl h u hk (by simp)
  exact declined_row_loop_none rows u _ (by omega) _ 0#usize rfl ho j hj (by simp)

/-! ## The constructor -/

theorem new_contract {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) : NewContract inst := by
  intro _laws config arenas now restored s0 h
  unfold server.Server.new at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  have hl : (4611686018427387904#u64).val = 2 ^ 62 := DhcpEngineClient.limit_val
  split_ifs at h with hgt
  · simp at h
  have hnow : now.val ≤ 2 ^ 62 := by have := val_le_of_not_lt hgt; omega
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  cases b with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  -- the joined-value arena
  obtain ⟨sj, hsj, h⟩ := bind_ok_inv h
  have hjb : server.request.JOINED_BYTES.val = 196521 := by
    unfold server.request.JOINED_BYTES; rfl
  split_ifs at h with hjl
  · simp at h
  have hjlen : 196521 ≤ sj.val.length := by
    have := val_le_of_not_lt hjl
    rw [hjb] at this
    simpa using this
  -- the declined arena: a row per pool address and the rows outside
  obtain ⟨sd, hsd, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  have hrowsv : (UScalar.cast .U64 (Slice.len sd) : U64).val = sd.val.length := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have hp : sd.val.length ≤ Usize.max := sd.property
    have hm : Usize.max + 1 = 2 ^ System.Platform.numBits := Usize.cMax_bound'.2
    have h64 : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    simp only [Slice.len, UScalarTy.numBits, Usize.ofNatCore, UScalar.val]
    omega
  obtain ⟨inside, hin, hinv⟩ := DhcpServerCount.pool_addresses_spec config.pools
  rw [hin, bind_ok] at h
  split_ifs at h with hlt
  · simp at h
  have hle : inside.val ≤ sd.val.length := by
    have := val_le_of_not_lt hlt; rw [hrowsv] at this; exact this
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
    (U64.sub_spec (x := UScalar.cast .U64 (Slice.len sd)) (y := inside) (by rw [hrowsv]; exact hle))
  rw [hi3, bind_ok] at h
  have hi3v' : i3.val = sd.val.length - inside.val := by rw [hi3v.1, hrowsv]
  have hmaxv : (UScalar.cast .Usize i3 : Usize).val = sd.val.length - poolCount config.pools.val := by
    rw [UScalar.cast_val_eq, hi3v', hinv]
    apply Nat.mod_eq_of_lt
    have := sd.property
    simp [UScalarTy.numBits] at *
    scalar_tac
  -- the places arena: a head per pool address and two lists per pool
  obtain ⟨lists, -, h⟩ := bind_ok_inv h
  obtain ⟨sp, -, h⟩ := bind_ok_inv h
  obtain ⟨i8, -, h⟩ := bind_ok_inv h
  split_ifs at h with hpl
  · simp at h
  obtain ⟨ns, hns, h⟩ := bind_ok_inv h
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.div_spec now (y := 1000#u64) (by simp))
  rw [hz, Result.ok.injEq] at hns
  subst hns
  obtain ⟨sb, hsb, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  cases b1 with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨b2, hb2, h⟩ := bind_ok_inv h
  cases b2 with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  have hdlen0 := declined_sound_len sd restored.declined z hb2
  obtain ⟨outside, hout, houtv⟩ :=
    DhcpServerCount.outside_rows_spec sd restored.declined config.pools hdlen0
  rw [hout, bind_ok] at h
  split_ifs at h with hgt2
  · simp at h
  obtain ⟨built, hbuilt, h⟩ := bind_ok_inv h
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  apply DhcpServerPlacesFrame.inv_places (DhcpServerPlacesFrameBuild.build_places_frame inst _ _ hbuilt)
  have houtle : outside.val ≤ (UScalar.cast .Usize i3 : Usize).val := val_le_of_not_lt hgt2
  have hvb := viewOf_of _ _ _ hsb
  have hvd := viewOf_of _ _ _ hsd
  have hblen := bindings_sound_len config sb restored.bindings z hb1
  have hrows := bindings_sound_ok config sb restored.bindings z hb1 hblen
  have hdlen := declined_sound_len sd restored.declined z hb2
  have hdecl := declined_sound_ok sd restored.declined z hb2 hdlen
  have htimes := declined_sound_times sd restored.declined z hb2 hdlen
  have hz' : z.val = now.val / 1000 := by simpa using hzv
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
        simp only [declinedOf_def, hvd]
        rw [← houtv]
        exact houtle }
  · simp only [hvb]; exact hblen
  · simp
  · simp only [hvd]; exact hdlen
  · intro b hbm
    simp only [rowsOf_def, hvb] at hbm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hbm
    simp only [List.length_take] at hk
    simp only [List.getElem_take, nowOf, ← hz']
    exact (hrows k (by omega)).1
  · intro o ho
    simp [offersOf_def] at ho
  · simp only [rowsOf_def, hvb]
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
  · simp [offersOf_def]
  · simp only [declinedOf_def, hvd]
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_take] at hi hj
    simp only [List.getElem_take]
    exact hdecl i j hij (by omega)
  · intro d hd
    simp only [declinedOf_def, hvd] at hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
    simp only [List.length_take] at hk
    simp only [List.getElem_take, nowOf, ← hz']
    exact htimes k (by omega)

/-- `Server::new` holds no offer. -/
theorem new_offers {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (arenas : server.Arenas M B O D Pl J) (now : U64) (restored : server.Restored)
    (s0 : server.Server M B O D Pl J)
    (h : server.Server.new inst config arenas now restored = ok (some s0)) :
    offersOf inst s0 = [] := by
  unfold server.Server.new at h
  rw [DhcpEngineClient.limit_eq, bind_ok] at h
  split_ifs at h with hgt
  · simp at h
  obtain ⟨b, -, h⟩ := bind_ok_inv h
  cases b with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨sj, -, h⟩ := bind_ok_inv h
  split_ifs at h with hjl
  · simp at h
  obtain ⟨sd, -, h⟩ := bind_ok_inv h
  obtain ⟨rows, -, h⟩ := bind_ok_inv h
  obtain ⟨inside, -, h⟩ := bind_ok_inv h
  split_ifs at h with hlt
  · simp at h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨omax, -, h⟩ := bind_ok_inv h
  obtain ⟨heads, -, h⟩ := bind_ok_inv h
  obtain ⟨i5, -, h⟩ := bind_ok_inv h
  obtain ⟨lists, -, h⟩ := bind_ok_inv h
  obtain ⟨sp, -, h⟩ := bind_ok_inv h
  obtain ⟨i7, -, h⟩ := bind_ok_inv h
  obtain ⟨i8, -, h⟩ := bind_ok_inv h
  split_ifs at h with hpl
  · simp at h
  obtain ⟨ns, -, h⟩ := bind_ok_inv h
  obtain ⟨sb, -, h⟩ := bind_ok_inv h
  obtain ⟨b1, -, h⟩ := bind_ok_inv h
  cases b1 with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨b2, -, h⟩ := bind_ok_inv h
  cases b2 with
  | false => simp at h
  | true =>
  simp only [↓reduceIte] at h
  obtain ⟨outside, -, h⟩ := bind_ok_inv h
  split_ifs at h with hgt2
  · simp at h
  obtain ⟨built, hbuilt, h⟩ := bind_ok_inv h
  simp only [Result.ok.injEq, Option.some.injEq] at h
  subst h
  rw [DhcpServerPlacesFrame.offersOf_places
    (DhcpServerPlacesFrameBuild.build_places_frame inst _ _ hbuilt)]
  simp [offersOf_def]

end DhcpServerRestore
