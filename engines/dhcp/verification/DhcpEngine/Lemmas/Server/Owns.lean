import DhcpEngine.Lemmas.Server.ClientRow
import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Effect.Server.Top.KeyBytesMax

/-! # Whether an address is the client's (`Server::owns`)

`Server::decline` (`engines/dhcp/src/server/notice.rs`) answers a
DHCPDECLINE only for an address the client holds. `owns_spec`: `owns` is
true exactly when the spec's `ServerDb.holds` the address for the client's
scoped key, that is, the client has a live binding of it
(`live_binding`, read through `client_row`) or the first offer on record of
it is to the client (`offered_to`, `table::offer_of`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTable DhcpServerNotice

namespace DhcpServerOwns

variable {M B O D J : Type}

/-- `offer_of` is the first of the first `len` offers of `address`. -/
theorem offer_of_spec (rows : Slice server.Offer) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ o, server.table.offer_of rows len address = ok o ∧
      FirstFrom rows.val len.val 0 (fun d => d.address = address) o := by
  have hloop : ∀ n (i : Usize), len.val - i.val = n → ∃ o,
      server.table.offer_of_loop rows len address i = ok o ∧
      FirstFrom rows.val len.val i.val (fun d => d.address = address) o := by
    intro n
    induction n with
    | zero =>
      intro i hn
      refine ⟨none, ?_, FirstFrom.stop (by omega)⟩
      rw [server.table.offer_of_loop]
      have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
      simp [hnlt]
    | succ n ih =>
      intro i hn
      have hil : i.val < len.val := by omega
      have hi : i.val < rows.val.length := by omega
      rw [server.table.offer_of_loop]
      have hlt : i < len := (UScalar.lt_equiv _ _).2 hil
      simp only [hlt, ↓reduceIte, index_ok rows i hi, bind_ok]
      by_cases hP : rows.val[i.val].address = address
      · simp only [hP, ↓reduceIte]
        exact ⟨some i, rfl, FirstFrom.here hil hi hP⟩
      · simp only [hP, ↓reduceIte]
        obtain ⟨i2, hi2, hi2v⟩ := usize_succ i (by scalar_tac)
        rw [hi2, bind_ok]
        obtain ⟨o, ho, hf⟩ := ih i2 (by omega)
        refine ⟨o, ho, FirstFrom.next (fun _ => hP) ?_⟩
        rwa [hi2v] at hf
  exact hloop _ 0#usize rfl

/-- No row on a pool whose key a key keeps has a client identifier longer
than a key keeps. -/
theorem scopedOf_ne_long (pools : List server.config.Pool) (pool : Usize) (k : server.Key)
    (hk : k.length.val ≤ 255) (net : Dhcp.IPv4) (y : Dhcp.Bytes) (hy : 255 < y.length) :
    scopedOf pools pool k ≠ .scoped net (.clientId y) := by
  simp only [scopedOf, keyOf]
  cases k.kind with
  | Hardware => simp
  | ClientId =>
    simp only [ne_eq, Dhcp.ClientKey.scoped.injEq, Dhcp.ClientKey.clientId.injEq, not_and]
    intro _ he
    have := congrArg List.length he
    simp [octs] at this
    omega

/-- On a sound configuration, an offer row on a pool is the client `key` of
pool row `p` exactly when it has `p` and `key`. -/
theorem scopedOf_offer_iff {c : server.config.Config} (hs : server.config.sound c = ok true)
    {o : server.Offer} (ho : o.pool.val < c.pools.val.length) {p : Usize}
    (hp : p.val < c.pools.val.length) (key : server.Key) :
    scopedOf c.pools.val o.pool o.key = .scoped (ip c.pools.val[p.val].network) (keyOf key) ↔
      (o.pool = p ∧ keyOf o.key = keyOf key) := by
  rw [scopedOf_row _ ho, Dhcp.ClientKey.scoped.injEq, ip_inj]
  constructor
  · rintro ⟨hn, hk⟩
    exact ⟨UScalar.eq_of_val_eq (network_inj hs ho hp hn), hk⟩
  · rintro ⟨hn, hk⟩
    subst hn
    exact ⟨rfl, hk⟩

/-- `offered_to` is `ServerDb.offered` of the address being the client's
scoped key. -/
theorem offered_to_spec {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (laws : Laws inst)
    (hinv : Inv inst config s) {r : server.request.Request} {m : Dhcp.Message}
    (req : ReqOf r m (joinedOf inst s)) (hkf : KeyFacts r m (joinedOf inst s)) (iface a : U32) :
    ∃ b, server.notice.Server.offered_to inst s r iface a = ok b ∧
      (b = true ↔ (dbOf inst s).offered (ip a) = some ((specCfg config).key m (ip iface))) := by
  obtain ⟨x, hx, hxn⟩ := net_of_spec req iface
  obtain ⟨o, ho, hpo⟩ := pool_of_spec config.pools x
  obtain ⟨so, back, hso, ⟨-, hvo, -⟩⟩ := lawful_view laws.offers s.arenas.offers
  have hoffs : offersOf inst s = so.val.take s.offers_len.val := by simp only [offersOf, hvo]
  have hlen : s.offers_len.val ≤ so.val.length := by
    have := hinv.olen; rwa [hvo] at this
  obtain ⟨o1, ho1, hf⟩ := offer_of_spec so s.offers_len a hlen
  have hfd : (offersOf inst s).find? (fun o => ip o.address == ip a) =
      o1.bind (fun p => so.val[p.val]?) := by
    rw [hoffs, ← find?_of_firstFrom hf hlen]
    exact find?_congr_mem (fun x _ => by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ip_inj])
  have hoff : (dbOf inst s).offered (ip a) =
      (o1.bind (fun p => so.val[p.val]?)).map
        (fun o => scopedOf config.pools.val o.pool o.key) := by
    have h0 : (dbOf inst s).offered (ip a) =
        ((offersOf inst s).find? (fun o => ip o.address == ip a)).map
          (fun o => scopedOf s.config.pools.val o.pool o.key) := rfl
    rw [h0, hinv.cfg, hfd]
  have hmemo : ∀ o', o1.bind (fun p => so.val[p.val]?) = some o' → o' ∈ offersOf inst s := by
    intro o' h
    exact List.mem_of_find?_eq_some (by rw [hfd]; exact h)
  unfold server.notice.Server.offered_to
  rw [hinv.cfg, hx, bind_ok, ho, bind_ok, hoff, key_scoped, ← hxn]
  cases o with
  | none =>
    refine ⟨false, rfl, ?_⟩
    rw [subnetOf_of_poolAt_none hpo]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    obtain ⟨o', hfo, hscope⟩ := Option.map_eq_some_iff.mp h
    have hbp := (hinv.offers o' (hmemo o' hfo)).pool
    rw [scopedOf_row _ hbp] at hscope
    simp only [Dhcp.ClientKey.scoped.injEq] at hscope
    exact network_off_pools hinv.sound hpo o'.pool.val hbp hscope.1
  | some p =>
    obtain ⟨hp, hpp⟩ := hpo
    rw [subnetOf_of_poolAt hpp]
    have hkmax : server.KEY_BYTES_MAX = 255#usize := DhcpServerEffect.KEY_BYTES_MAX_eq
    rw [hkmax]
    by_cases hlong : r.client_id.length > 255#usize
    · have hl : 255 < r.client_id.length.val := hlong
      simp only [hlong, ↓reduceIte]
      refine ⟨false, rfl, ?_⟩
      have hpres : r.client_id.present = true := by
        cases hpc : r.client_id.present
        · have := req.clientIdAbsent hpc; omega
        · rfl
      have hkey : m.key = .clientId (octs (valueOf (joinedOf inst s) r.client_id)) := by
        simp [Dhcp.Message.key, req.clientId, octetsOf, hpres]
      have hy : 255 < (octs (valueOf (joinedOf inst s) r.client_id)).length := by
        have := req.clientIdIn
        simp [octs, valueOf]
        omega
      simp only [Bool.false_eq_true, false_iff]
      intro h
      obtain ⟨o', hfo, hscope⟩ := Option.map_eq_some_iff.mp h
      rw [hkey] at hscope
      exact scopedOf_ne_long _ _ _ (hinv.offers o' (hmemo o' hfo)).key _ _ hy hscope
    · simp only [hlong, ↓reduceIte]
      obtain ⟨jsl, back2, hjsl, ⟨-, -⟩⟩ := laws.joined s.arenas.joined
      have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
      obtain ⟨k, hk, hkm, hkl⟩ :=
        hkf jsl hjv (by have : ¬ 255 < r.client_id.length.val := hlong; omega)
      rw [hjsl, bind_ok, hk, bind_ok, hso, bind_ok, ho1, bind_ok, ← hkm]
      cases o1 with
      | none =>
        refine ⟨false, rfl, ?_⟩
        simp
      | some i =>
        obtain ⟨-, hin, hil, ⟨-, -⟩⟩ := hf
        have hmem : so.val[i.val] ∈ offersOf inst s := hmemo _ (by simp [List.getElem?_eq_getElem hil])
        have hok := (hinv.offers _ hmem).key
        have hbp := (hinv.offers _ hmem).pool
        dsimp only
        rw [index_ok so i hil, bind_ok, same_key_spec _ _ hok hkl, bind_ok]
        refine ⟨_, rfl, ?_⟩
        simp only [Option.bind_some, List.getElem?_eq_getElem hil, Option.map_some,
          Option.some.injEq]
        rw [scopedOf_offer_iff hinv.sound hbp hp k]
        simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- `owns` is `ServerDb.holds` of the address for the client's scoped key. -/
theorem owns_spec {inst : server.Memory M B O D J}
    {config : server.config.Config} {s : server.Server M B O D J} (laws : Laws inst)
    (hinv : Inv inst config s) {r : server.request.Request} {m : Dhcp.Message}
    (req : ReqOf r m (joinedOf inst s)) (hkf : KeyFacts r m (joinedOf inst s)) (iface a : U32) :
    ∃ b, server.notice.Server.owns inst s r iface a = ok b ∧
      (b = true ↔
        (dbOf inst s).holds (nowOf s) ((specCfg config).key m (ip iface)) (ip a)) := by
  obtain ⟨row, hrow, hrs⟩ := client_row_spec laws hinv req hkf iface
  obtain ⟨ob, hob, hobs⟩ := offered_to_spec laws hinv req hkf iface a
  unfold server.notice.Server.owns Dhcp.ServerDb.holds
  rw [hrow, bind_ok]
  cases row with
  | none =>
    have hlb : server.acknowledge.Server.live_binding inst s none a = ok none := rfl
    rw [hlb, bind_ok]
    dsimp only
    rw [hob]
    refine ⟨ob, rfl, ?_⟩
    have hna : ¬ ∃ b, (dbOf inst s).active (nowOf s) ((specCfg config).key m (ip iface)) = some b ∧
        b.addr = ip a := by
      rintro ⟨b, hb, -⟩
      simp [Dhcp.ServerDb.active, hrs] at hb
    rw [hobs]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd h hna
      · exact h
  | some j =>
    obtain ⟨hj, hsc, hfirst, hdb⟩ := hrs
    obtain ⟨bv⟩ := bindings_view laws hinv
    have hsb := bv.as_ref
    have hrows := bv.rows
    have hjs : j.val < bv.slice.val.length := by rw [hrows] at hj; simp at hj; omega
    have hget : (rowsOf inst s)[j.val] = bv.slice.val[j.val] := by simp [hrows]
    rw [hget] at hdb
    obtain ⟨ns, hns, hnsv⟩ := now_s_spec inst s
    have hlb : server.acknowledge.Server.live_binding inst s (some j) a =
        ok (if DhcpServerTableD.activeB bv.slice.val[j.val] (nowOf s) = true ∧
            bv.slice.val[j.val].address = a then some bv.slice.val[j.val] else none) := by
      unfold server.acknowledge.Server.live_binding
      dsimp only
      rw [row_eq s hsb j hjs, bind_ok, hns, bind_ok, DhcpServerTableD.active_spec, bind_ok, hnsv]
      by_cases hact : DhcpServerTableD.activeB bv.slice.val[j.val] (nowOf s) = true ∧
          bv.slice.val[j.val].address = a
      · simp [hact]
      · simp only [hact, ↓reduceIte]
        rw [Classical.not_and_iff_not_or_not] at hact
        rcases hact with h | h
        · simp [h]
        · simp [h]
    have hdbact : (dbOf inst s).active (nowOf s) ((specCfg config).key m (ip iface)) =
        if DhcpServerTableD.activeB bv.slice.val[j.val] (nowOf s) = true then
          some (bindingOf bv.slice.val[j.val]) else none := by
      unfold Dhcp.ServerDb.active
      rw [hdb]
      dsimp only
      refine if_congr ?_ rfl rfl
      rw [DhcpServerTableD.activeB_iff]
      simp
    have key : (∃ b, (dbOf inst s).active (nowOf s) ((specCfg config).key m (ip iface)) = some b ∧
        b.addr = ip a) ↔ (DhcpServerTableD.activeB bv.slice.val[j.val] (nowOf s) = true ∧
          bv.slice.val[j.val].address = a) := by
      rw [hdbact]
      by_cases hA : DhcpServerTableD.activeB bv.slice.val[j.val] (nowOf s) = true
      · simp [hA, bindingOf, ip_inj]
      · simp [hA]
    rw [hlb, bind_ok]
    by_cases hact : DhcpServerTableD.activeB bv.slice.val[j.val] (nowOf s) = true ∧
        bv.slice.val[j.val].address = a
    · refine ⟨true, ?_, ?_⟩
      · simp [hact]
      · simp only [true_iff]
        exact Or.inl (key.mpr hact)
    · refine ⟨ob, ?_, ?_⟩
      · simp [hact, hob]
      · rw [hobs]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (key.mp h) hact
          · exact h

end DhcpServerOwns
