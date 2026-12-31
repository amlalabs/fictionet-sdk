import DhcpEngine.Lemmas.Server.Pools
import DhcpEngine.Inv.Server.Frame
import DhcpEngine.Effect.Server.Table.IsClient
import DhcpEngine.Effect.Server.Table.BindingFor
import DhcpEngine.Effect.Server.Table.DeclinedRow
import DhcpEngine.Effect.Server.Table.MarkDeclined

/-! # The server's tables as the spec's database

Facts about the translated tables (`crates/engines/dhcp/src/server/table.rs`) that
every method of the server reads and writes its state through:

* `same_key` and `is_client` are equality of `keyOf`, `binding_for` is the
  first row of a client, `declined_row` the first row of an address;
* `DhcpServerView.dbOf` read from the tables (`dbFrom`): the binding of a
  pool's client is the row `binding_for` finds (`binding_for_db`);
* a row's state written back (`bindingIn_set`, `rowsOf_write`) and
  `mark_declined` (`mark_declined_spec`, `marked_*`) as changes of that
  database, and the invariant after them (`inv_update`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv
open DhcpAddress (num)
open DhcpServerReplyCfg (CfgOk)

namespace DhcpServerTable

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-! ## Client identities -/

theorem key_octets_length (k : server.Key) (h : k.length.val ≤ 255) :
    (k.octets.val.take k.length.val).length = k.length.val := by
  have hl : k.octets.val.length = 255 := k.octets.property
  rw [List.length_take]
  omega

theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) :=
  DhcpServerEffect.same_octets_eq a b

theorem key_prefix (k : server.Key) (h : k.length.val ≤ 255) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) k.octets { «end» := k.length } = ok s ∧
      s.val = k.octets.val.take k.length.val := by
  have hl := k.octets.property
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index
  have hle : k.length.val ≤ (Array.to_slice k.octets).length := by
    simp [Array.to_slice, Slice.length]; simp at hl; omega
  simp only [hle, ↓reduceIte, Result.ok.injEq, exists_eq_left']
  simp [Array.to_slice, List.slice]

/-- `same_key` is equality of the spec's client identities. -/
theorem same_key_spec (a b : server.Key) (ha : a.length.val ≤ 255) (hb : b.length.val ≤ 255) :
    server.table.same_key a b = ok (decide (keyOf a = keyOf b)) :=
  DhcpServerEffect.same_key_eq a b ha hb

theorem is_client_spec (b : server.Binding) (p : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b p key = ok (decide (b.pool = p ∧ keyOf b.key = keyOf key)) :=
  DhcpServerEffect.is_client_eq b p key hb hk

/-! ## `binding_for` and `declined_row` -/

/-- `binding_for` is the first of the first `len` rows that is the binding
of `key` on pool row `p`. -/
theorem binding_for_spec (rows : Slice server.Binding) (len p : Usize) (key : server.Key)
    (hlen : len.val ≤ rows.val.length)
    (hkeys : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ o, server.table.binding_for rows len p key = ok o ∧
      FirstFrom rows.val len.val 0 (fun b => b.pool = p ∧ keyOf b.key = keyOf key) o := by
  obtain ⟨o, ho, hf⟩ := DhcpServerEffect.binding_for_first rows len p key hlen hkeys hk
  exact ⟨o, ho, firstFrom_of_firstAt (fun _ => rfl) hlen hf⟩

/-- `declined_row` is the first of the first `len` rows of `address`. -/
theorem declined_row_spec (rows : Slice server.Declined) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ o, server.table.declined_row rows len address = ok o ∧
      FirstFrom rows.val len.val 0 (fun d => num d.address = address) o := by
  obtain ⟨o, ho, hf⟩ := DhcpServerEffect.declined_row_ok rows len address hlen
  exact ⟨o, ho, firstFrom_of_firstAt (fun _ => rfl) hlen hf⟩

/-! ## The database from the tables -/

/-- The binding of client key `k` among binding rows `rows`. -/
def bindingIn (pools : List server.config.PoolRow) (rows : List server.Binding) (k : Dhcp.ClientKey)
    :
    Option Dhcp.Binding :=
  (rows.find? (fun b => scopedOf pools b.pool b.key == k)).map bindingOf

/-- Whether declined rows `decl` hold address `a`. -/
def unavailableIn (decl : List server.Declined) (a : Dhcp.IPv4) : Prop :=
  ∃ d ∈ decl, ip (num d.address) = a

/-- When declined rows `decl` declined address `a`. -/
def declinedAtIn (decl : List server.Declined) (a : Dhcp.IPv4) : Option Nat :=
  (decl.find? (fun d => ip (num d.address) == a)).map (fun d => d.at_s.val)

theorem dbOf_binding (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) :
    (dbOf inst s config).binding = bindingIn config.pools.val (rowsOf inst s) := rfl

theorem dbOf_unavailable (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) :
    (dbOf inst s config).unavailable = unavailableIn (declinedOf inst s) := rfl

theorem dbOf_declinedAt (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) :
    (dbOf inst s config).declinedAt = declinedAtIn (declinedOf inst s) := rfl

/-- The scoped key of a row on a pool of the configuration. -/
theorem scopedOf_row {pools : List server.config.PoolRow} {pool : Usize} (k : server.Key)
    (h : pool.val < pools.length) :
    scopedOf pools pool k = .scoped (ip pools[pool.val].network) (keyOf k) := by
  simp [scopedOf, networkOf, List.getElem?_eq_getElem h]

/-- On a sound configuration, a row on a pool is the client `key` of pool
row `p` exactly when it has `p` and `key`. -/
theorem scopedOf_eq_iff {c : server.config.Config} (hs : CfgOk c)
    {b : server.Binding} (hb : b.pool.val < c.pools.val.length) {p : Usize}
    (hp : p.val < c.pools.val.length) (key : server.Key) :
    scopedOf c.pools.val b.pool b.key = .scoped (ip c.pools.val[p.val].network) (keyOf key) ↔
      (b.pool = p ∧ keyOf b.key = keyOf key) := by
  rw [scopedOf_row _ hb, Dhcp.ClientKey.scoped.injEq, ip_inj]
  constructor
  · rintro ⟨hn, hk⟩
    exact ⟨UScalar.eq_of_val_eq (hs.network_inj hb hp hn), hk⟩
  · rintro ⟨hn, hk⟩
    subst hn
    exact ⟨rfl, hk⟩

/-- The binding of a client of pool row `p` is the row `binding_for`
finds. -/
theorem binding_for_db {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {config : server.config.Config} {s : server.State M B O D Pl J Po Va Pa Cl Cs Su}
        (hinv : Inv inst config s)
    {sb : Slice server.Binding}
    (hsb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.bindings = ok sb)
    {p : Usize} (hp : p.val < config.pools.val.length) (key : server.Key)
    (hk : key.length.val ≤ 255) :
    ∃ o, server.table.binding_for sb s.bindings_len p key = ok o ∧
      match o with
      | none => (dbOf inst s config).binding
          (.scoped (ip config.pools.val[p.val].network) (keyOf key)) = none
      | some j => ∃ hj : j.val < (rowsOf inst s).length,
          scopedOf config.pools.val (rowsOf inst s)[j.val].pool (rowsOf inst s)[j.val].key =
            .scoped (ip config.pools.val[p.val].network) (keyOf key) ∧
          (∀ x ∈ (rowsOf inst s).take j.val, scopedOf config.pools.val x.pool x.key ≠
            .scoped (ip config.pools.val[p.val].network) (keyOf key)) ∧
          (dbOf inst s config).binding (.scoped (ip config.pools.val[p.val].network) (keyOf key)) =
            some (bindingOf (rowsOf inst s)[j.val]) := by
  have hview := viewOf_ok hsb
  have hrows : rowsOf inst s = sb.val.take s.bindings_len.val := by
    simp only [rowsOf, hview]
  have hlen : s.bindings_len.val ≤ sb.val.length := by
    have := hinv.blen; rwa [hview] at this
  have hkeys : ∀ b ∈ sb.val.take s.bindings_len.val, b.key.length.val ≤ 255 := by
    intro b hb; rw [← hrows] at hb; exact (hinv.rows b hb).key
  obtain ⟨o, ho, hf⟩ := binding_for_spec sb s.bindings_len p key hlen hkeys hk
  refine ⟨o, ho, ?_⟩
  -- the spec's search and the Rust search agree on every row in use
  have hcongr : bindingIn config.pools.val (rowsOf inst s)
      (.scoped (ip config.pools.val[p.val].network) (keyOf key)) =
      ((sb.val.take s.bindings_len.val).find?
        (fun b => decide (b.pool = p ∧ keyOf b.key = keyOf key))).map bindingOf := by
    unfold bindingIn
    rw [hrows, find?_congr_mem]
    intro b hb
    have hbp := (hinv.rows b (hrows ▸ hb)).pool
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact scopedOf_eq_iff hinv.sound hbp hp key
  have hdb : (dbOf inst s config).binding (.scoped (ip config.pools.val[p.val].network) (keyOf key))
      =
      ((sb.val.take s.bindings_len.val).find?
        (fun b => decide (b.pool = p ∧ keyOf b.key = keyOf key))).map bindingOf := by
    rw [dbOf_binding, hcongr]
  rw [hdb, find?_of_firstFrom hf hlen]
  cases o with
  | none => rfl
  | some j =>
    have hbefore := FirstFrom.before hf
    obtain ⟨-, hjn, hjl, ⟨hjP, -⟩⟩ := hf
    have hjr : j.val < (rowsOf inst s).length := by rw [hrows]; simp; omega
    have hget : (rowsOf inst s)[j.val] = sb.val[j.val] := by simp [hrows]
    have hbp := (hinv.rows _ (List.getElem_mem hjr)).pool
    refine ⟨hjr, ?_, ?_, ?_⟩
    · rw [scopedOf_eq_iff hinv.sound hbp hp key, hget]; exact hjP
    · intro x hx hxe
      have hxr : x ∈ rowsOf inst s := List.mem_of_mem_take hx
      have hxp := (hinv.rows x hxr).pool
      rw [scopedOf_eq_iff hinv.sound hxp hp key] at hxe
      rw [hrows, List.take_take, Nat.min_eq_left (Nat.le_of_lt hjn)] at hx
      exact hbefore x hx hxe
    · simp [hget, List.getElem?_eq_getElem hjl]

/-- The held offer of address `a` among offer rows `offers`. -/
def offeredIn (pools : List server.config.PoolRow) (offers : List server.Offer) (a : Dhcp.IPv4) :
    Option Dhcp.ClientKey :=
  (offers.find? (fun o => ip (num o.address) == a)).map (fun o => scopedOf pools o.pool o.key)

/-- The database the tables in use are. -/
def dbFrom (pools : List server.config.PoolRow) (rows : List server.Binding)
    (offers : List server.Offer) (decl : List server.Declined) : Dhcp.ServerDb where
  binding := bindingIn pools rows
  unavailable := unavailableIn decl
  offered := offeredIn pools offers
  declinedAt := declinedAtIn decl

theorem dbOf_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) :
    dbOf inst s config = dbFrom config.pools.val (rowsOf inst s) (offersOf inst s)
        (declinedOf inst s) :=
  rfl

/-- Two states with the same configuration and tables are one database. -/
theorem dbOf_congr {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} {config : server.config.Config}
    (hb : rowsOf inst s' = rowsOf inst s)
    (ho : offersOf inst s' = offersOf inst s) (hd : declinedOf inst s' = declinedOf inst s) :
    dbOf inst s' config = dbOf inst s config := by
  rw [dbOf_eq, dbOf_eq, hb, ho, hd]

/-! ## A row's state written back -/

/-- The binding of every key after row `j`, the first row of its client,
is replaced by `v` of the same client. -/
theorem bindingIn_set {pools : List server.config.PoolRow} {rows : List server.Binding} {j : Nat}
    (hj : j < rows.length) {v : server.Binding}
    (hv : scopedOf pools v.pool v.key = scopedOf pools rows[j].pool rows[j].key)
    (hfirst : ∀ x ∈ rows.take j,
      scopedOf pools x.pool x.key ≠ scopedOf pools rows[j].pool rows[j].key)
    (k : Dhcp.ClientKey) :
    bindingIn pools (rows.set j v) k =
      if k = scopedOf pools rows[j].pool rows[j].key then some (bindingOf v)
      else bindingIn pools rows k := by
  unfold bindingIn
  rw [find?_set hj (by simp only [hv])]
  by_cases hk : k = scopedOf pools rows[j].pool rows[j].key
  · subst hk
    rw [ite_eq_left ⟨beq_self_eq_true _, fun x hx => beq_eq_false_iff_ne.mpr (hfirst x hx)⟩,
      ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (fun h => hk (beq_iff_eq.mp h.1).symm), ite_eq_right hk]

/-- A released row is the spec's binding marked released. -/
theorem bindingOf_released (b : server.Binding) :
    bindingOf { b with state := .Released } = { bindingOf b with released := true } := rfl

/-- The rows in use after row `j` of the arena is written back. -/
theorem rowsOf_write {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} {sb : Slice server.Binding}
    {back : Slice server.Binding → B}
    (hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings = sb.val)
    (hback : ∀ t : Slice server.Binding, t.val.length = sb.val.length →
      viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back t) = t.val)
    (j : Usize) (v : server.Binding)
    (h' : s'.bindings = back (sb.set j v)) (hl : s'.bindings_len = s.bindings_len) :
    rowsOf inst s' = (rowsOf inst s).set j.val v ∧
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.bindings).length =
        (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length := by
  have hw : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.bindings =
      sb.val.set j.val v := by
    rw [h', hback _ (by simp)]
    simp
  refine ⟨?_, ?_⟩
  · unfold rowsOf
    rw [hw, hl, hview, List.take_set]
  · rw [hw, hview, List.length_set]

/-! ## `mark_declined` -/

/-- A declined row of address `a` marked at `t`. -/
structure DeclinedIs (d : server.Declined) (a : U32) (t : U64) : Prop where
  address : num d.address = a
  at_s : d.at_s = t

/-- The declined rows `new` are `old` with address `a` marked at `t`: the
first row of `a` restamped, or a new last row. -/
def Marked (old new : List server.Declined) (a : U32) (t : U64) : Prop :=
  (∃ i, ∃ h : i < old.length, num old[i].address = a ∧ (∀ x ∈ old.take i, num x.address ≠ a) ∧
     new = old.set i { old[i] with at_s := t }) ∨
  ((∀ x ∈ old, num x.address ≠ a) ∧ ∃ e, DeclinedIs e a t ∧ new = old ++ [e])

theorem mark_declined_spec (rows : Slice server.Declined) (len : Usize) (a : U32) (t : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ o rows', server.table.mark_declined rows len a t = ok (o, rows') ∧
      rows'.val.length = rows.val.length ∧
      match o with
      | none => rows' = rows ∧ rows.val.length ≤ len.val ∧
          ∀ x ∈ rows.val.take len.val, num x.address ≠ a
      | some n => n.val ≤ rows.val.length ∧
          Marked (rows.val.take len.val) (rows'.val.take n.val) a t := by
  obtain ⟨o, ho, hf⟩ := declined_row_spec rows len a hlen
  cases o with
  | none =>
    have hnone : ∀ x ∈ rows.val.take len.val, num x.address ≠ a := by
      intro x hx hxa
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take] at hjx
      simp only [List.length_take] at hj
      exact hf j (by omega) (Nat.zero_le _) (by omega) (hjx ▸ hxa)
    by_cases hl : len.val < rows.val.length
    · obtain ⟨n, -, hnv⟩ := usize_succ len (by scalar_tac)
      let e : server.Declined := DhcpBuild.declined (DhcpAddress.addr a) t
      have hrun := DhcpServerEffect.MarkDeclinedRun.append ho hl n hnv (rows.set len e)
        (by rw [Slice.set_val_eq])
      refine ⟨some n, rows.set len e, (DhcpServerEffect.mark_declined_effect rows len a t _).2 hrun,
        ⟨by rw [Slice.set_val_eq]; simp, by omega, Or.inr
          ⟨hnone, e, ⟨DhcpAddress.num_addr a, rfl⟩, ?_⟩⟩⟩
      rw [Slice.set_val_eq, hnv, List.take_succ_eq_append_getElem (by simp; omega),
        List.take_set_of_le (Nat.le_refl _)]
      simp
    · have hrun := DhcpServerEffect.MarkDeclinedRun.full (now := t) ho (by omega)
      exact ⟨none, rows, (DhcpServerEffect.mark_declined_effect rows len a t _).2 hrun,
        ⟨rfl, rfl, by omega, hnone⟩⟩
  | some i =>
    obtain ⟨-, hin, hil, ⟨hiP, hib⟩⟩ := hf
    have hrun := DhcpServerEffect.MarkDeclinedRun.restamp (now := t) i ho hil
      (rows.set i { rows.val[i.val] with at_s := t }) (by rw [Slice.set_val_eq])
    refine ⟨some len, _, (DhcpServerEffect.mark_declined_effect rows len a t _).2 hrun,
      ⟨by rw [Slice.set_val_eq]; simp, hlen, Or.inl ?_⟩⟩
    have hit : i.val < (rows.val.take len.val).length := by simp; omega
    refine ⟨i.val, hit, by simpa using hiP, ⟨?_, ?_⟩⟩
    · intro x hx hxa
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hin)] at hx
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take] at hjx
      simp only [List.length_take] at hj
      exact hib j (by omega) (Nat.zero_le _) (by omega) (hjx ▸ hxa)
    · rw [Slice.set_val_eq, List.take_set]
      simp

theorem unavailableIn_iff (decl : List server.Declined) (x : Dhcp.IPv4) :
    unavailableIn decl x ↔ x ∈ decl.map (fun d => ip (num d.address)) := by
  simp [unavailableIn]

theorem marked_unavailable {old new : List server.Declined} {a : U32} {t : U64}
    (hm : Marked old new a t) (x : Dhcp.IPv4) :
    unavailableIn new x ↔ unavailableIn old x ∨ ip a = x := by
  rw [unavailableIn_iff, unavailableIn_iff]
  rcases hm with ⟨i, hi, hia, ⟨-, hn⟩⟩ | ⟨-, e, he, hn⟩
  · have hmap : new.map (fun d => ip (num d.address)) = old.map (fun d => ip (num d.address)) := by
      rw [hn, List.map_set]
      have : ip (num ({ old[i] with at_s := t } : server.Declined).address) =
          (old.map (fun d => ip (num d.address)))[i]'(by simpa using hi) := by simp
      rw [this, List.set_getElem_self]
    rw [hmap]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · rw [← h, ← hia]; exact List.mem_map_of_mem (List.getElem_mem hi)
  · rw [hn]; simp [eq_comm, he.address]

theorem marked_declinedAt {old new : List server.Declined} {a : U32} {t : U64}
    (hm : Marked old new a t) (x : Dhcp.IPv4) :
    declinedAtIn new x = if ip a = x then some t.val else declinedAtIn old x := by
  unfold declinedAtIn
  rcases hm with ⟨i, hi, hia, ⟨hib, hn⟩⟩ | ⟨hall, e, he, hn⟩
  · rw [hn, find?_set hi (by simp)]
    by_cases hx : ip a = x
    · have hc : (ip (num old[i].address) == x) = true ∧
          ∀ y ∈ old.take i, (ip (num y.address) == x) = false :=
        ⟨by rw [hia, hx]; exact beq_self_eq_true x, fun y hy => by
          rw [beq_eq_false_iff_ne, ne_eq, ← hx, ip_inj]; exact hib y hy⟩
      rw [ite_eq_left hc, ite_eq_left hx]
      rfl
    · rw [ite_eq_right (fun h => hx (by rw [← hia]; simpa using h.1)), ite_eq_right hx]
  · rw [hn, List.find?_append]
    by_cases hx : ip a = x
    · have hnone : old.find? (fun d => ip (num d.address) == x) = none := by
        rw [List.find?_eq_none]
        intro y hy
        simp only [beq_iff_eq, ← hx, ip_inj]
        exact hall y hy
      rw [hnone, ite_eq_left hx]
      simp [hx, he.address, he.at_s]
    · rw [ite_eq_right hx]
      simp [hx, he.address]

theorem marked_pairwise {old new : List server.Declined} {a : U32} {t : U64}
    (hm : Marked old new a t) (hp : old.Pairwise (fun x y => x.address ≠ y.address)) :
    new.Pairwise (fun x y => x.address ≠ y.address) := by
  rcases hm with ⟨i, hi, -, ⟨-, hn⟩⟩ | ⟨hall, e, he, hn⟩
  · have hmap : new.map (fun d => d.address) = old.map (fun d => d.address) := by
      rw [hn, List.map_set]
      have : ({ old[i] with at_s := t } : server.Declined).address =
          (old.map (fun d => d.address))[i]'(by simpa using hi) := by simp
      rw [this, List.set_getElem_self]
    have h1 : (old.map (fun d => d.address)).Pairwise (· ≠ ·) :=
      (List.pairwise_map (f := fun d : server.Declined => d.address) (R := (· ≠ ·))).mpr hp
    rw [← hmap] at h1
    exact (List.pairwise_map (f := fun d : server.Declined => d.address) (R := (· ≠ ·))).mp h1
  · rw [hn, List.pairwise_append]
    refine ⟨hp, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    rw [hy]
    exact fun h => hall x hx (h ▸ he.address)

/-- A mark at `t` keeps every row's mark at or before `n` when `t` is. -/
theorem marked_times {old new : List server.Declined} {a : U32} {t : U64} {n : Nat}
    (hm : Marked old new a t) (hp : ∀ x ∈ old, x.at_s.val ≤ n) (ht : t.val ≤ n) :
    ∀ x ∈ new, x.at_s.val ≤ n := by
  rcases hm with ⟨i, hi, -, ⟨-, hn⟩⟩ | ⟨-, e, he, hn⟩
  · rw [hn]
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact hp x hx
    · subst hx; exact ht
  · rw [hn]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hp x hx
    · simp only [List.mem_singleton] at hx
      rw [hx, he.at_s]; exact ht

/-! ## The invariant after a notice -/

/-- The invariant after a change that keeps the configuration, the clock and
the offers, keeps the binding rows or changes one row's state, and keeps
the declined rows or marks one address. -/
theorem inv_update {inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su}
    {config : server.config.Config}
    {s s' : server.State M B O D Pl J Po Va Pa Cl Cs Su} (hinv : Inv inst config s)
    (hnow : s'.now_ms = s.now_ms)
    (hrows : rowsOf inst s' = rowsOf inst s ∨ ∃ j, ∃ hj : j < (rowsOf inst s).length,
      ∃ st, rowsOf inst s' = (rowsOf inst s).set j { (rowsOf inst s)[j] with state := st })
    (hblen : s'.bindings_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s'.bindings).length)
    (hoffers : offersOf inst s' = offersOf inst s)
    (holen : s'.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s'.offers).length)
    (hdecl : declinedOf inst s' = declinedOf inst s ∨
      ∃ a t, t.val ≤ nowOf s ∧ Marked (declinedOf inst s) (declinedOf inst s') a t)
    (hdlen : s'.declined_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s'.declined).length)
    (hjoined : s'.joined = s.joined)
    (hmax : s'.declined_outside_max = s.declined_outside_max)
    (hheads : s'.heads = s.heads)
    (harena : (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s'.declined).length =
      (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length)
    (hout : (declinedOf inst s').countP (fun d => outside config.pools.val (ip (num d.address))) ≤
      s'.declined_outside_max.val)
    (hpg : PlacesGeom inst s' config) (hpc : PlacesCounts inst s' config) :
    Inv inst config s' := by
  have hn : nowOf s' = nowOf s := by simp [nowOf, hnow]
  have hkeys := hinv.keys
  refine DhcpServerInvFrame.inv_frame inst hinv
    [.bindingsLen, .offersLen, .declinedLen, .bindings, .offers, .declined,
      .places]
    (by
      intro p hp
      cases p with
      | nowMs => exact hnow
      | declinedOutsideMax => exact hmax
      | heads => exact hheads
      | joined => exact hjoined
      | _ => exact absurd (by decide) hp)
    ?_
  intro f hf
  cases f with
  | blen => exact hblen
  | olen => exact holen
  | dlen => exact hdlen
  | rows =>
    intro b hb
    rw [hn]
    rcases hrows with hr | ⟨j, hj, st, hr⟩
    · exact hinv.rows b (hr ▸ hb)
    · rw [hr] at hb
      rcases List.mem_or_eq_of_mem_set hb with hb | hb
      · exact hinv.rows b hb
      · have h0 := hinv.rows _ (List.getElem_mem hj)
        subst hb
        exact
          { pool := h0.pool
            key := h0.key
            hardware := h0.hardware
            count := h0.count
            entries := h0.entries
            codes := h0.codes
            expiry := h0.expiry
            vendor := h0.vendor }
  | offers =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hoffers]; exact hinv.offers
  | keys =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rcases hrows with hr | ⟨j, hj, st, hr⟩
    · rw [hr]; exact hkeys
    · rw [hr]
      have hmap : ((rowsOf inst s).set j { (rowsOf inst s)[j] with state := st }).map
            (fun b => scopedOf config.pools.val b.pool b.key) =
          (rowsOf inst s).map (fun b => scopedOf config.pools.val b.pool b.key) := by
        rw [List.map_set]
        have : scopedOf config.pools.val
              ({ (rowsOf inst s)[j] with state := st } : server.Binding).pool
              ({ (rowsOf inst s)[j] with state := st } : server.Binding).key =
            ((rowsOf inst s).map (fun b => scopedOf config.pools.val b.pool b.key))[j]'(by
              simpa using hj) := by simp
        rw [this, List.set_getElem_self]
      have h1 := (List.pairwise_map (f := fun b : server.Binding => scopedOf config.pools.val b.pool
          b.key)
        (R := (· ≠ ·))).mpr hkeys
      rw [← hmap] at h1
      exact (List.pairwise_map (f := fun b : server.Binding => scopedOf config.pools.val b.pool
          b.key)
        (R := (· ≠ ·))).mp h1
  | offerAddrs =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hoffers]; exact hinv.offerAddrs
  | declAddrs =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rcases hdecl with hd | ⟨a, t, -, hm⟩
    · rw [hd]; exact hinv.declAddrs
    · exact marked_pairwise hm hinv.declAddrs
  | declTimes =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hn]
    rcases hdecl with hd | ⟨a, t, ht, hm⟩
    · rw [hd]; exact hinv.declTimes
    · exact marked_times hm hinv.declTimes ht
  | outsideMax =>
    dsimp only [DhcpServerInvFrame.Fld.holds]
    rw [hmax, harena]; exact hinv.outsideMax
  | outsideRows => exact hout
  | placesGeom => exact hpg
  | placesCounts => exact hpc
  | _ => exact absurd hf (by decide)

end DhcpServerTable
