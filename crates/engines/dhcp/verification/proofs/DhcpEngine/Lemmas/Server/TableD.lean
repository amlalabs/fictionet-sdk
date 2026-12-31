import DhcpEngine.Lemmas.Server.PoolsD
import DhcpEngine.Effect.Server.Receive.Tables
import DhcpEngine.Effect.Server.Receive.MayGive
import DhcpEngine.Effect.Server.Receive.ServerMayGive
import DhcpEngine.Effect.Server.Table.IsClient
import DhcpEngine.Effect.Server.Table.Active
import DhcpEngine.Effect.Server.Table.BindingFor
import DhcpEngine.Effect.Server.Table.DeclinedRow
import DhcpEngine.Effect.Server.Table.BoundElsewhere

/-! # The server's tables as the spec's database

The searches of `crates/engines/dhcp/src/server/table.rs` the receive path makes,
each against the view `dbOf` gives the spec:

* `same_key` is `ClientKey` equality of the keys' readings (`keyOf`);
* `active` is the spec's current binding test (not released, expiry not
  come);
* `binding_for` finds the row `dbOf`'s `binding` reads: the first row of the
  scoped key (on a sound configuration no two pools share a subnet number,
  so the pool row and the subnet name the same rows);
* `declined_row` and `bound_elsewhere` failing to find a row is the spec's
  `mayGive` (`may_give`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerPoolsD
open DhcpAddress (num)
open DhcpServerReplyCfg (CfgOk)

namespace DhcpServerTableD

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-! ## Slices -/

/-- The slice an arena shows is its `viewOf`. -/
theorem as_ref_view {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (hl : Machines.Storage.SliceLawful r m) (x : X) :
    ∃ s, core.convert.AsRef.as_ref r x = ok s ∧ viewOf r x = s.val := by
  obtain ⟨s, back, hs, ⟨_, _⟩⟩ := hl x
  exact ⟨s, hs, by simp [viewOf, hs]⟩

/-- The first `n` rows of a slice. -/
theorem index_to {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s
      { «end» := n } = ok s1 ∧ s1.val = s.val.take n.val := by
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst]
  obtain ⟨s1, h1, h1v, _⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s
      (by scalar_tac))
  exact ⟨s1, h1, by simpa using h1v⟩

/-! ## Keys -/

theorem oct_inj {x y : U8} (h : oct x = oct y) : x = y :=
  (UScalar.eq_equiv_bv_eq x y).mpr (congrArg UInt8.toBitVec h)

theorem octs_inj {a b : List U8} (h : octs a = octs b) : a = b :=
  (List.map_injective_iff.mpr (fun _ _ => oct_inj)) h

theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) :=
  DhcpServerEffect.same_octets_eq a b

/-- The first `n` octets of a key's octets. -/
theorem key_octets (k : server.Key) (h : k.length.val ≤ 255) :
    ∃ s1, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } =
      ok s1 ∧ s1.val = k.octets.val.take k.length.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  have hlen : k.octets.to_slice.val.length = 255 := by
    have := k.octets.property
    simp [Array.to_slice]
  obtain ⟨s1, h1, h1v⟩ := index_to k.octets.to_slice k.length (by omega)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at h1
  exact ⟨s1, h1, by rw [h1v]; simp [Array.to_slice]⟩

theorem getElem_mem_take {α : Type} (l : List α) (n i : Nat) (hi : i < n)
    (hl : i < l.length) : l[i] ∈ l.take n :=
  List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

theorem take_eq_iff (a b : List U8) (la lb : Nat) (ha : la ≤ a.length) (hb : lb ≤ b.length) :
    octs (a.take la) = octs (b.take lb) ↔ la = lb ∧ a.take la = b.take lb := by
  constructor
  · intro h
    have h' := octs_inj h
    refine ⟨?_, h'⟩
    have := congrArg List.length h'
    simp only [List.length_take] at this
    omega
  · rintro ⟨_, h⟩
    rw [h]

/-- `same_key`: the two keys' readings are one `ClientKey`. -/
theorem same_key_spec (a b : server.Key) (ha : a.length.val ≤ 255) (hb : b.length.val ≤ 255) :
    server.table.same_key a b = ok (decide (keyOf a = keyOf b)) :=
  DhcpServerEffect.same_key_eq a b ha hb

/-! ## Binding rows -/

/-- `ServerDb.active` of a row: live, its expiry not come at `now`. -/
def activeB (b : server.Binding) (now : Nat) : Bool :=
  match b.state with
  | .Live =>
    match b.expires_s with
    | none => true
    | some t => decide (now < t.val)
  | .Released => false

theorem active_spec (b : server.Binding) (n : U64) :
    server.table.active b n = ok (activeB b n.val) := by
  rw [DhcpServerEffect.active_eq]
  cases hst : b.state <;> cases hex : b.expires_s <;>
    simp [DhcpServerEffect.activeAt, activeB, hst, hex]

/-- A row is active as the spec reads it. -/
theorem activeB_iff (b : server.Binding) (now : Nat) :
    activeB b now = true ↔
      ((bindingOf b).released = false ∧ Dhcp.ltT (some now) (bindingOf b).expiry = true) := by
  unfold activeB bindingOf
  cases b.state <;> cases b.expires_s <;> simp [Dhcp.ltT]

/-- Whether row `b` is the binding of `key` on pool row `p`. -/
def clientB (p : Usize) (key : server.Key) (b : server.Binding) : Bool :=
  decide (b.pool = p) && decide (keyOf b.key = keyOf key)

theorem is_client_spec (b : server.Binding) (p : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b p key = ok (clientB p key b) :=
  (DhcpServerEffect.is_client_eq b p key hb hk).trans (by unfold clientB; rw [Bool.decide_and])

/-- The binding of `key` on pool row `p` reads as the spec's scoped key. -/
theorem clientB_scoped {pools : List server.config.PoolRow} {p : Usize} {key : server.Key}
    {b : server.Binding} (h : clientB p key b = true) :
    scopedOf pools b.pool b.key = scopedOf pools p key := by
  simp only [clientB, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [scopedOf, h.1, h.2]

/-- On a sound configuration, a row on a pool reads as the scoped key of
pool row `p` only when it is the binding of `key` on `p`. -/
theorem scoped_clientB {c : server.config.Config} (hs : CfgOk c)
    {p : Usize} {key : server.Key} (hp : p.val < c.pools.val.length) {b : server.Binding}
    (hb : b.pool.val < c.pools.val.length) :
    (scopedOf c.pools.val b.pool b.key == scopedOf c.pools.val p key) = clientB p key b := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  constructor
  · intro h
    simp only [scopedOf, Dhcp.ClientKey.scoped.injEq] at h
    have := networkOf_inj hs b.pool p hb hp h.1
    simp [clientB, this, h.2]
  · exact clientB_scoped

/-- `binding_for` finds the first binding row of `key` on pool row `p`. -/
theorem binding_for_spec (rows : Slice server.Binding) (len : Usize) (p : Usize)
    (key : server.Key) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.table.binding_for rows len p key = ok r ∧
      (r.bind fun j => rows.val[j.val]?) = (rows.val.take len.val).find? (clientB p key) ∧
      ∀ j, r = some j → j.val < len.val := by
  obtain ⟨r, hr, hf⟩ := DhcpServerEffect.binding_for_first rows len p key hlen hrows hk
  have hc : clientB p key = DhcpServerEffect.isClientOf p key := by
    funext b
    unfold clientB DhcpServerEffect.isClientOf
    rw [Bool.decide_and]
  refine ⟨r, hr, ?_, fun j hj => ?_⟩
  · rw [hc, ← hf.find]
    cases r with
    | none => rfl
    | some k =>
      have hkl := hf.lt
      rw [List.length_take] at hkl
      simp [List.getElem?_take, show k.val < len.val by omega]
  · subst hj
    have hkl := hf.lt
    rw [List.length_take] at hkl
    omega

/-! ## The declined rows and other clients' leases -/

/-- `declined_row` finds no row: no declined row holds `a`. -/
theorem declined_row_spec (rows : Slice server.Declined) (len : Usize) (a : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.declined_row rows len a = ok r ∧
      (r = none → ∀ d ∈ rows.val.take len.val, num d.address ≠ a) := by
  obtain ⟨r, hr, hf⟩ := DhcpServerEffect.declined_row_ok rows len a hlen
  refine ⟨r, hr, fun hn d hd => ?_⟩
  subst hn
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  cases hf with
  | none miss => simpa [DhcpServerEffect.declinedAt] using miss j hj (Nat.zero_le _)

/-- Whether row `b` is a live lease of `a` to a client other than `key` on
pool row `p`. -/
def boundToOther (p : Usize) (key : server.Key) (a : U32) (now : Nat) (b : server.Binding) :
    Bool :=
  activeB b now && decide (num b.address = a) && !clientB p key b

theorem bound_to_other_spec (b : server.Binding) (p : Usize) (key : server.Key) (a : U32)
    (n : U64) (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.bound_to_other b p key a n = ok (boundToOther p key a n.val b) := by
  rw [DhcpServerEffect.bound_to_other_eq b p key a n hb hk]
  have ha : DhcpServerEffect.activeAt b n.val = activeB b n.val :=
    DhcpServerEffect.ok_inj ((DhcpServerEffect.active_eq b n).symm.trans (active_spec b n))
  have hc : DhcpServerEffect.isClientOf p key b = clientB p key b :=
    DhcpServerEffect.ok_inj ((DhcpServerEffect.is_client_eq b p key hb hk).symm.trans
      (is_client_spec b p key hb hk))
  simp only [DhcpServerEffect.boundToOtherOf, boundToOther, ha, hc]

/-- `bound_elsewhere` finds no row: none of the first `len` rows is a live
lease of `a` to another client. -/
theorem bound_elsewhere_spec (rows : Slice server.Binding) (len : Usize) (p : Usize)
    (key : server.Key) (a : U32) (n : U64) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ v, server.table.bound_elsewhere rows len p key a n = ok v ∧
      (v = false → ∀ b ∈ rows.val.take len.val, boundToOther p key a n.val b = false) := by
  refine ⟨_, DhcpServerEffect.bound_elsewhere_eq rows len p key a n hlen hrows hk,
    fun hv b hb => ?_⟩
  have hno := List.any_eq_false.1 hv b hb
  have hbk := hrows b hb
  have he := DhcpServerEffect.ok_inj ((DhcpServerEffect.bound_to_other_eq b p key a n hbk
      hk).symm.trans
    (bound_to_other_spec b p key a n hbk hk))
  rw [he] at hno
  simpa using hno

/-! ## The tables of a server -/

/-- Result of `Server::tables`: the slice views of rows in use and the clock. -/
structure TablesResult (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) where
  tables : server.receive.Tables
  result : server.receive.State.tables inst s = ok tables
  bindings : tables.bindings.val = rowsOf inst s
  offers : tables.offers.val = offersOf inst s
  declined : tables.declined.val = declinedOf inst s
  now_ms : tables.now_ms = s.now_ms

/-- `tables`: the rows in use and the clock. -/
theorem tables_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (laws : Laws inst) (inv : Inv inst config s) :
    Nonempty (TablesResult inst s) := by
  obtain ⟨sb, hsb, hvb⟩ := as_ref_view laws.bindings s.bindings
  obtain ⟨so, hso, hvo⟩ := as_ref_view laws.offers s.offers
  obtain ⟨sd, hsd, hvd⟩ := as_ref_view laws.declined s.declined
  obtain ⟨tb, htb, htbv⟩ := index_to sb s.bindings_len (by rw [← hvb]; exact inv.blen)
  obtain ⟨tof, hto, htov⟩ := index_to so s.offers_len (by rw [← hvo]; exact inv.olen)
  obtain ⟨td, htd, htdv⟩ := index_to sd s.declined_len (by rw [← hvd]; exact inv.dlen)
  -- the tables the code builds
  obtain ⟨tbl, hres, htf⟩ : ∃ tbl : server.receive.Tables,
      server.receive.State.tables inst s = ok tbl ∧
        (tbl.bindings = tb ∧ tbl.offers = tof ∧ tbl.declined = td ∧ tbl.now_ms = s.now_ms) := by
    exact ⟨_, DhcpServerRecv.tables_eq inst s hsb htb hso hto hsd htd, rfl, rfl, rfl, rfl⟩
  obtain ⟨hfb, hfo, hfd, hfn⟩ := htf
  exact ⟨{
    tables := tbl
    result := hres
    bindings := by simp [hfb, rowsOf, htbv, hvb]
    offers := by simp [hfo, offersOf, htov, hvo]
    declined := by simp [hfd, declinedOf, htdv, hvd]
    now_ms := hfn
  }⟩

/-- `may_give` on a table accepts `a`: no declined row holds it, and every
row holding a live lease of it is the binding of `key` on pool row `p`. -/
theorem may_give_tables_spec (t : server.receive.Tables) (p : Usize) (key : server.Key)
    (hk : key.length.val ≤ 255) (hrk : ∀ b ∈ t.bindings.val, b.key.length.val ≤ 255)
    (a : U32) :
    ∃ v, server.receive.may_give t p key a = ok v ∧
      (v = true → (∀ d ∈ t.declined.val, num d.address ≠ a) ∧
        ∀ b ∈ t.bindings.val, boundToOther p key a (t.now_ms.val / 1000) b = false) := by
  obtain ⟨r, hr, hrv⟩ := declined_row_spec t.declined (Slice.len t.declined) a
    (by rw [Slice.len_val])
  have eff := DhcpServerRecv.may_give_effect t p key a
  cases r with
  | some j => exact ⟨false, (eff _).2 (.declined hr), by simp⟩
  | none =>
    have hnd : ∀ d ∈ t.declined.val, num d.address ≠ a := by
      have := hrv rfl
      rw [Slice.len_val, List.take_length] at this
      exact this
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec t.now_ms (y := 1000#u64) (by simp)
    have hrk' : ∀ b ∈ t.bindings.val.take (Slice.len t.bindings).val,
        b.key.length.val ≤ 255 := by
      intro b hb
      rw [Slice.len_val, List.take_length] at hb
      exact hrk b hb
    obtain ⟨v, hv, hvv⟩ := bound_elsewhere_spec t.bindings (Slice.len t.bindings) p key a q
      (by rw [Slice.len_val]) hrk' hk
    refine ⟨!v, (eff _).2 (.open_ hr hq hv), fun hnv => ⟨hnd, fun b hb => ?_⟩⟩
    have := hvv (by simpa using hnv) b (by simpa using hb)
    rw [hqv] at this
    exact this

/-- `Server::may_give` accepts `a`: no declined row holds it, and every
row holding a live lease of it is the binding of `key` on pool row `p`. -/
theorem may_give_spec (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (laws : Laws inst)
    (inv : Inv inst config s) (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255)
    (a : U32) :
    ∃ v, server.receive.State.may_give inst s p key a = ok v ∧
      (v = true → (∀ d ∈ declinedOf inst s, num d.address ≠ a) ∧
        ∀ b ∈ rowsOf inst s, boundToOther p key a (nowOf s) b = false) := by
  obtain ⟨rt⟩ := tables_spec inst config s laws inv
  obtain ⟨v, hv, hvv⟩ := may_give_tables_spec rt.tables p key hk
    (fun b hb => (inv.rows b (by rw [← rt.bindings]; exact hb)).key) a
  refine ⟨v, by rw [DhcpServerRecv.server_may_give_eq inst s p key a rt.tables rt.result, hv],
    fun h => ?_⟩
  obtain ⟨h1, h2⟩ := hvv h
  rw [rt.declined] at h1
  rw [rt.bindings, rt.now_ms] at h2
  exact ⟨h1, h2⟩

/-! ## The spec's database -/

/-- The spec's binding of the scoped key of `key` on pool row `p` is the
first row `binding_for` finds. -/
theorem dbOf_binding (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
        (inv : Inv inst config s)
    (p : Usize) (key : server.Key) (hp : p.val < config.pools.val.length) :
    (dbOf inst s config).binding (scopedOf config.pools.val p key) =
      ((rowsOf inst s).find? (clientB p key)).map bindingOf := by
  unfold rowsOf
  simp only [dbOf]
  congr 1
  apply List.find?_congr
  intro b hb
  exact scoped_clientB inv.sound hp (inv.rows b hb).pool

/-- A current binding the spec reads is a row of the server's, active, of
that scoped key. -/
theorem dbOf_active (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (k : Dhcp.ClientKey) (bb : Dhcp.Binding) (now : Nat)
    (h : (dbOf inst s config).active now k = some bb) :
    ∃ b ∈ rowsOf inst s, bb = bindingOf b ∧ scopedOf config.pools.val b.pool b.key = k ∧
      activeB b now = true := by
  unfold Dhcp.ServerDb.active at h
  cases hb : (dbOf inst s config).binding k with
  | none => simp [hb] at h
  | some b0 =>
    rw [hb] at h
    simp only at h
    split at h
    · rename_i hc
      obtain rfl : b0 = bb := by simpa using h
      simp only [dbOf, Option.map_eq_some_iff] at hb
      obtain ⟨b, hf, rfl⟩ := hb
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      refine ⟨b, hm, rfl, ⟨hp, ?_⟩⟩
      rw [activeB_iff]
      simpa using hc
    · simp at h

/-- `mayGive` from what `Server::may_give` checked. -/
theorem mayGive_of (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (p : Usize) (key : server.Key) (a : U32)
    (hd : ∀ d ∈ declinedOf inst s, num d.address ≠ a)
    (hb : ∀ b ∈ rowsOf inst s, boundToOther p key a (nowOf s) b = false) :
    (dbOf inst s config).mayGive (nowOf s) (scopedOf config.pools.val p key) (ip a) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hdm, hda⟩
    exact hd d hdm (ip_inj hda)
  · intro k' hk' bb hbb hba
    obtain ⟨b, hbm, rfl, ⟨hsk, hact⟩⟩ := dbOf_active inst config s k' bb (nowOf s) hbb
    have hb' := hb b hbm
    have hba' : num b.address = a := ip_inj hba
    simp only [boundToOther, hact, hba', decide_true, Bool.true_and, Bool.not_eq_false'] at hb'
    exact hk' (hsk ▸ clientB_scoped hb')

end DhcpServerTableD
