import DhcpEngineServerDiscover
import DhcpEngineServerTotalGrant

/-! # A DHCPDISCOVER never panics

`discover_total`: from every invariant state, on every request `read`
accepts, `Server::discover` returns. Its parts: `offered_elsewhere_total`,
`available_total`, `free_address_total`, `offer_address_total` and
`hold_total`; the reply is `grant_total`'s. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerDiscover DhcpServerTotalGrant

namespace DhcpServerTotalDiscover

variable {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)

theorem held_for_other_total (o : server.Offer) (now : U64) (p : Usize) (key : server.Key)
    (a : U32) (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ b, server.table.held_for_other o now p key a = ok b := by
  unfold server.table.held_for_other
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  rw [same_key_spec o.key key ho hk, bind_ok]
  exact ⟨_, rfl⟩

theorem offered_elsewhere_loop_total (rows : Slice server.Offer) (len : Usize) (now : U64)
    (p : Usize) (key : server.Key) (a : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∀ (n : Nat) (i : Usize), len.val - i.val = n →
      ∃ b, server.table.offered_elsewhere_loop rows len now p key a i = ok b := by
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [server.table.offered_elsewhere_loop]
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro i hn
    rw [server.table.offered_elsewhere_loop]
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hil : i.val < rows.val.length := by omega
    simp only [hlt, ↓reduceIte, DhcpEncode.slice_idx rows i hil, bind_ok]
    have hmem : rows.val[i.val] ∈ rows.val.take len.val :=
      List.mem_iff_getElem.2 ⟨i.val, by simp; omega, by simp⟩
    obtain ⟨b, hb⟩ := held_for_other_total _ now p key a (hrows _ hmem) hk
    rw [hb, bind_ok]
    split
    · exact ⟨_, rfl⟩
    · have hmax : rows.val.length ≤ Usize.max := rows.property
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1, bind_ok]
      exact ih i1 (by simp at hi1v; omega)

/-- What the tables of an invariant state give the scans: every key fits. -/
structure TablesOk (t : server.receive.Tables) : Prop where
  bindings : ∀ b ∈ t.bindings.val, b.key.length.val ≤ 255
  offers : ∀ o ∈ t.offers.val, o.key.length.val ≤ 255

theorem tables_ok (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (inv : Inv inst config s) :
    ∃ t, server.receive.Server.tables inst s = ok t ∧ TablesOk t := by
  obtain ⟨t, ht, htb, hto, -, -⟩ := tables_spec inst config s laws inv
  refine ⟨t, ht, ⟨fun b hb => (inv.rows b (by rw [← htb]; exact hb)).key,
    fun o ho => (inv.offers o (by rw [← hto]; exact ho)).key⟩⟩

theorem available_tables_total (t : server.receive.Tables) (ht : TablesOk t) (p : Usize)
    (key : server.Key) (hk : key.length.val ≤ 255) (a : U32) :
    ∃ b, server.receive.available t p key a = ok b := by
  unfold server.receive.available
  obtain ⟨v, hv, -⟩ := may_give_tables_spec t p key hk ht.bindings a
  rw [hv, bind_ok]
  split
  · obtain ⟨b, hb⟩ := offered_elsewhere_loop_total t.offers (Slice.len t.offers) t.now_ms p key a
      (by simp) (by simpa using ht.offers) hk _ 0#usize rfl
    simp only [server.table.offered_elsewhere, hb, bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem available_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (inv : Inv inst config s) (p : Usize) (key : server.Key)
    (hk : key.length.val ≤ 255) (a : U32) :
    ∃ b, server.receive.Server.available inst s p key a = ok b := by
  obtain ⟨t, ht, hto⟩ := tables_ok inst laws config s inv
  obtain ⟨b, hb⟩ := available_tables_total t hto p key hk a
  exact ⟨b, by rw [server.receive.Server.available, ht, bind_ok, hb]⟩

theorem on_record_loop_total (s : Slice server.Binding) (a : U32) :
    ∀ (n : Nat) (i : Usize), s.val.length - i.val = n →
      ∃ b, server.receive.on_record_loop s a i = ok b := by
  intro n
  induction n with
  | zero =>
    intro i hn
    rw [server.receive.on_record_loop]
    have hnlt : ¬ (i < Slice.len s) := fun h => by
      have := (UScalar.lt_equiv _ _).1 h
      simp [Slice.len] at this
      omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro i hn
    rw [server.receive.on_record_loop]
    have hil : i.val < s.val.length := by omega
    have hlt : i < Slice.len s := (UScalar.lt_equiv _ _).2 (by simp [Slice.len]; omega)
    simp only [hlt, ↓reduceIte, DhcpEncode.slice_idx s i hil, bind_ok]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by have := s.property; scalar_tac))
      rw [hi1, bind_ok]
      exact ih i1 (by simp at hi1v; omega)

theorem takes_total (t : server.receive.Tables) (ht : TablesOk t) (p : Usize)
    (key : server.Key) (hk : key.length.val ≤ 255) (a : U32) (reuse : server.receive.Reuse) :
    ∃ b, server.receive.takes t p key a reuse = ok b := by
  unfold server.receive.takes
  obtain ⟨b, hb⟩ := available_tables_total t ht p key hk a
  rw [hb, bind_ok]
  split
  · cases reuse with
    | Never =>
      obtain ⟨c, hc⟩ := on_record_loop_total t.bindings a _ 0#usize rfl
      simp only [server.receive.on_record, hc, bind_ok]
      exact ⟨_, rfl⟩
    | Allowed => exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem first_free_loop_total (t : server.receive.Tables) (ht : TablesOk t) (last : U32)
    (p : Usize) (key : server.Key) (hk : key.length.val ≤ 255) (reuse : server.receive.Reuse) :
    ∀ (n : Nat) (a : U32), last.val - a.val = n →
      ∃ r, server.receive.first_free_loop t.bindings t.offers t.declined t.now_ms last p key
        reuse a = ok r := by
  intro n
  induction n with
  | zero =>
    intro a hn
    rw [server.receive.first_free_loop]
    have hnlt : ¬ (a < last) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    obtain ⟨b, hb⟩ := takes_total t ht p key hk last reuse
    rw [hb, bind_ok]
    split <;> exact ⟨_, rfl⟩
  | succ k ih =>
    intro a hn
    rw [server.receive.first_free_loop]
    have hlt : a < last := (UScalar.lt_equiv _ _).2 (by omega)
    simp only [hlt, ↓reduceIte]
    obtain ⟨b, hb⟩ := takes_total t ht p key hk a reuse
    rw [hb, bind_ok]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨a1, ha1, ha1v⟩ := Library.ok_of_spec
        (U32.add_spec (x := a) (y := 1#u32) (by have := last.hBounds; scalar_tac))
      rw [ha1, bind_ok]
      exact ih a1 (by simp at ha1v; omega)

theorem free_address_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255) :
    ∃ r, server.receive.Server.free_address inst s p key = ok r := by
  obtain ⟨t, ht, hto⟩ := tables_ok inst laws config s inv
  rw [server.receive.Server.free_address, ht, bind_ok, DhcpEncode.slice_idx _ _ hp, bind_ok]
  unfold server.receive.free_address server.receive.first_free
  obtain ⟨r1, hr1⟩ := first_free_loop_total t hto (s.config.pools.val[p.val]'hp).last p key hk
    .Never _ (s.config.pools.val[p.val]'hp).first rfl
  rw [hr1, bind_ok]
  cases r1 with
  | none =>
    obtain ⟨r2, hr2⟩ := first_free_loop_total t hto (s.config.pools.val[p.val]'hp).last p key hk
      .Allowed _ (s.config.pools.val[p.val]'hp).first rfl
    exact ⟨r2, hr2⟩
  | some _ => exact ⟨_, rfl⟩

theorem slot_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (inv : Inv inst config s) (row : Option Usize) :
    ∃ x, server.acknowledge.Server.slot inst s row = ok x := by
  unfold server.acknowledge.Server.slot
  cases row with
  | some j => exact ⟨_, rfl⟩
  | none =>
    obtain ⟨sb, back, href, -, -⟩ := laws.bindings s.arenas.bindings
    simp only [href, bind_ok]
    split
    · exact ⟨_, rfl⟩
    · rename_i hge
      obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
      rw [htt, bind_ok]
      obtain ⟨r, hr, -⟩ := DhcpServerTableR.inactive_row_spec sb s.bindings_len t (by
        have := inv.blen; simpa [viewOf, href] using this)
      exact ⟨_, hr⟩

theorem offer_address_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (row : Option Usize) (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (asked : Option U32) :
    ∃ r, server.receive.Server.offer_address inst s p key row asked = ok r := by
  obtain ⟨fa, hfa⟩ := free_address_total inst laws config s inv p hp key hk
  have hav := available_total inst laws config s inv p key hk
  unfold server.receive.Server.offer_address
  rw [DhcpEncode.slice_idx _ _ hp, bind_ok]
  cases row with
  | none =>
    simp only
    (cases asked with
        | none => exact ⟨_, hfa⟩
        | some a =>
          obtain ⟨b1, hb1⟩ := hav a
          simp only [in_range_spec, bind_ok, hb1]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, hfa⟩)
  | some j =>
    obtain ⟨b, hb, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
    obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
    simp only [hb, bind_ok, htt, active_spec]
    split
    · obtain ⟨g, hg, -⟩ := may_give_spec inst config s laws inv p key hk b.address
      simp only [on_pool_spec, bind_ok, hg]
      split
      · exact ⟨_, rfl⟩
      · (cases asked with
        | none => exact ⟨_, hfa⟩
        | some a =>
          obtain ⟨b1, hb1⟩ := hav a
          simp only [in_range_spec, bind_ok, hb1]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, hfa⟩)
    · obtain ⟨g, hg⟩ := hav b.address
      simp only [in_range_spec, bind_ok, hg]
      split
      · exact ⟨_, rfl⟩
      · (cases asked with
        | none => exact ⟨_, hfa⟩
        | some a =>
          obtain ⟨b1, hb1⟩ := hav a
          simp only [in_range_spec, bind_ok, hb1]
          split
          · exact ⟨_, rfl⟩
          · exact ⟨_, hfa⟩)

theorem hold_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D Pl J) (inv : Inv inst config s) (offer : server.Offer)
    (hk : offer.key.length.val ≤ 255) :
    ∃ r, server.receive.Server.hold inst s offer = ok r := by
  unfold server.receive.Server.hold
  obtain ⟨so, back, href, hmut, -⟩ := laws.offers s.arenas.offers
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  have hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255 := by
    intro o ho
    apply (inv.offers o _).key
    simp only [offersOf, hview]
    exact ho
  obtain ⟨res, rows', ht, -⟩ := DhcpServerOfferD.hold_table_spec so s.offers_len offer
    (by rw [← hview]; exact inv.olen) hrows hk
  cases res <;> simp [hmut, ht]

/-- DHCPDISCOVER returns from every invariant state. -/
theorem discover_total (config : server.config.Config) (s : server.Server M B O D Pl J)
    (r : server.request.Request) (m : Dhcp.Message) (iface : U32) (out : Slice U8)
    (hpre : Premises inst config s r m out) :
    ∃ x, server.receive.Server.discover inst s r iface out = ok x := by
  obtain ⟨laws, inv, hreq, hroom, hkf, hrf⟩ := hpre
  have hcfg := inv.cfg
  unfold server.receive.Server.discover
  obtain ⟨net, hnet⟩ : ∃ n, server.receive.net_of r iface = ok n := by
    unfold server.receive.net_of; ok_tac
  obtain ⟨po, hpo, hpov, hpol⟩ := pool_of_spec s.config.pools net
  rw [hnet, bind_ok, hpo, bind_ok]
  cases po with
  | none => exact ⟨_, rfl⟩
  | some p =>
    have hp := hpol p rfl
    simp only
    split
    · exact ⟨_, rfl⟩
    rename_i hlong
    obtain ⟨idn, hidn⟩ : ∃ b, server.request.Request.identified r = ok b := ⟨_, rfl⟩
    rw [hidn, bind_ok]
    cases idn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    simp only [↓reduceIte]
    have hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val := by
      have : ¬ s.config.client_id_bytes_max.val < r.client_id.length.val := hlong
      omega
    have hidle : r.client_id.length.val ≤ 255 :=
      le_trans hid (hcfg ▸ (DhcpServerSound.sound_settings _ inv.sound).clientIdMax)
    obtain ⟨jsl, jback, hjsl, -, -⟩ := laws.joined s.arenas.joined
    have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
    obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
    have hreqs := hrf jsl hjv
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hklen
    obtain ⟨o1, ho1⟩ : ∃ o1, server.request.Address.valid r.requested = ok o1 := by
      cases r.requested <;> simp [server.request.Address.valid]
    rw [hjsl, bind_ok, hkey, bind_ok, hrow, bind_ok]
    obtain ⟨sl, hsl⟩ := slot_total inst laws config s inv row
    rw [hsl, bind_ok]
    cases sl with
    | none => exact ⟨_, rfl⟩
    | some _ =>
    simp only
    rw [ho1, bind_ok]
    obtain ⟨o2, ho2⟩ := offer_address_total inst laws config s inv p hp key hklen row hrowl o1
    rw [ho2, bind_ok]
    cases o2 with
    | none => exact ⟨_, rfl⟩
    | some a =>
      simp only
      obtain ⟨v, hv, -⟩ := grantable_spec inst config s laws inv p key hklen hp row hrowl a
      rw [hv, bind_ok]
      cases v with
      | false => exact ⟨_, rfl⟩
      | true =>
        simp only [↓reduceIte]
        obtain ⟨lease, hlease, hleaseok, -⟩ :=
          offer_duration_spec inst config s laws inv r row hrowl
            (DhcpServerRequestA.req_lease_lt r m hreq)
        obtain ⟨prm, hprm, -, hprmc, hprme, -⟩ :=
          params_of_spec inst config s laws inv row hrowl
        rw [hlease, bind_ok, hprm, bind_ok]
        have hprem : Prem s.config p key r jsl m out :=
          ⟨by rw [hcfg]; exact inv.sound, hp, hjv ▸ hreq, hkeyOf, hklen, hreqs, hroom⟩
        obtain ⟨⟨o3, out1⟩, hgr⟩ := grant_total hprem prm hprmc hprme .Offer a lease
          hleaseok.ne_zero
        rw [hgr, bind_ok]
        cases o3 with
        | none => exact ⟨_, rfl⟩
        | some res3 =>
          obtain ⟨len, dest, params⟩ := res3
          have hset := DhcpServerSound.sound_settings config inv.sound
          obtain ⟨i, hi, -⟩ := Library.ok_of_spec
            (U64.add_spec (x := s.now_ms) (y := s.config.offer_hold_ms) (by
              have := inv.now; have := hset.offerHold; rw [hcfg]; scalar_tac))
          obtain ⟨⟨b1, s1⟩, hh⟩ := hold_total inst laws config s inv
            { pool := p, key := key, address := a, xid := r.header.xid, lease := lease,
              params := params, held_until_ms := i } hklen
          cases b1 <;> simp [hi, hh]

end DhcpServerTotalDiscover
