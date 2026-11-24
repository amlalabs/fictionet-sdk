import DhcpEngineServerRequest
import DhcpEngineServerAnswered
import DhcpEngineServerTotalDiscover
import DhcpEngineServerDrop
import DhcpEngineServerOutLen

/-! # A DHCPREQUEST never panics

`request_total`: from every invariant state, on every request `read`
accepts, `Server::request` returns. Its parts, one lemma each:
`forget_offer_total`, `authority_total`, `extendable_total`,
`may_acknowledge_total`, `owned_elsewhere_total`, `notion_wrong_total`, `should_nak_total`,
`policy_duration_total`, `new_lease_total`, `ack_lease_total`, `slot_total`, `commit_total` and `acknowledge_total`;
the replies are `grant_total`'s and `nak_total`'s; the offer a SELECTING
request answers is `DhcpServerAnswered.answered_spec`'s, and the test of its
parameters against the DHCPACK's `DhcpServerAnswered.conflicts_spec`'s, on
the parameters `grant` returns (`GrantContract`). -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerDiscover DhcpServerTotalGrant DhcpServerTotalDiscover

namespace DhcpServerTotalRequest

variable {M B O D J : Type} (inst : server.Memory M B O D J)

theorem drop_key_offers_loop_total (rows0 : List server.Offer) (len : Usize) (key : server.Key)
    (hk : key.length.val ≤ 255) (hlen : len.val ≤ rows0.length)
    (hrows : ∀ o ∈ rows0.take len.val, o.key.length.val ≤ 255) :
    ∀ (n : Nat) (rows : Slice server.Offer) (kept i : Usize), len.val - i.val = n →
      i.val ≤ len.val →
      DhcpServerDrop.Compacted (DhcpServerTableR.keepOffer key) rows0 rows.val kept.val i.val →
      ∃ r, server.table.drop_key_offers_loop rows len key kept i = ok r := by
  intro n
  induction n with
  | zero =>
    intro rows kept i hn hi hc
    rw [server.table.drop_key_offers_loop]
    have hnlt : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv _ _).1 h; omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro rows kept i hn hi hc
    have hlt : i < len := (UScalar.lt_equiv _ _).2 (by omega)
    have hio : i.val < rows0.length := by omega
    have hir : i.val < rows.val.length := by rw [hc.len]; exact hio
    have hget := hc.get hio
    have hidx : Slice.index_usize rows i = ok rows0[i.val] := by
      rw [← hget]; simp [Slice.index_usize, List.getElem?_eq_getElem hir]
    have hmax : rows.val.length ≤ Usize.max := rows.property
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize).val = 1 := rfl
    have hmem : rows0[i.val] ∈ rows0.take len.val :=
      List.mem_iff_getElem.2 ⟨i.val, by simp; omega, by simp⟩
    rw [server.table.drop_key_offers_loop]
    simp only [hlt, ↓reduceIte, hidx, bind_ok, same_key_spec _ key (hrows _ hmem) hk]
    split
    · rename_i hb
      rw [hi1, bind_ok]
      have hskip := hc.skip hio (by simp only [DhcpServerTableR.keepOffer, same_key_spec _ key (hrows _ hmem) hk, Result.match.ok]; simpa using hb)
      exact ih rows kept i1 (by omega) (by omega) (by rw [hi1v, h1]; exact hskip)
    · rename_i hb
      have hk' : kept.val < rows.val.length := by have := hc.le; omega
      obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Slice.update_spec rows kept rows0[i.val] hk')
      obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := kept) (y := 1#usize) (by have := hc.le; scalar_tac))
      rw [hs, bind_ok, hk1, bind_ok, hi1, bind_ok]
      have hkeep := hc.keep hio (by simp only [DhcpServerTableR.keepOffer, same_key_spec _ key (hrows _ hmem) hk, Result.match.ok]; simpa using hb)
      rw [← Slice.set_val_eq, ← hsv] at hkeep
      exact ih s k1 i1 (by omega) (by omega) (by rw [hk1v, hi1v, h1]; exact hkeep)

/-- `forget_offer` returns on a state whose held offers fit their arena and
hold keys of at most 255 octets. -/
theorem forget_offer_total (laws : Laws inst) (s : server.Server M B O D J)
    (holen : s.offers_len.val ≤
      (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255) (key : server.Key)
    (hk : key.length.val ≤ 255) :
    ∃ s', server.acknowledge.Server.forget_offer inst s key = ok s' := by
  unfold server.acknowledge.Server.forget_offer
  obtain ⟨so, back, href, hmut, -⟩ := laws.offers s.arenas.offers
  rw [hmut, DhcpServerDraft.bind_ok₂]
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
    simp [viewOf, href]
  obtain ⟨⟨kept, rows'⟩, h⟩ := drop_key_offers_loop_total so.val s.offers_len key hk
    (by rw [← hview]; exact holen) (by intro o ho; apply hkeys; simpa [offersOf, hview] using ho)
    _ so 0#usize 0#usize rfl (by simp) (DhcpServerDrop.Compacted.start _ _)
  simp only [server.table.drop_key_offers, h, DhcpServerDraft.bind_ok₂]
  exact ⟨_, rfl⟩

theorem authority_total (c : server.config.Config) (a : U32) :
    ∃ b, server.receive.authority c a = ok b := by
  unfold server.receive.authority
  obtain ⟨po, hpo, -, hpol⟩ := DhcpServerPoolsD.pool_of_spec c.pools a
  rw [hpo, bind_ok]
  cases po with
  | none => exact ⟨_, rfl⟩
  | some p =>
    simp only
    rw [DhcpEncode.slice_idx _ _ (hpol p rfl), bind_ok]
    ok_tac

theorem policy_duration_total (c : server.config.Config) (w : Option Duration) :
    ∃ d, server.receive.policy_duration c w = ok d := by
  unfold server.receive.policy_duration server.receive.zero_seconds dur_le
  ok_tac

theorem extendable_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (a : U32) :
    ∃ b, server.acknowledge.Server.extendable inst s p key a = ok b := by
  unfold server.acknowledge.Server.extendable
  rw [DhcpEncode.slice_idx _ _ hp, bind_ok]
  obtain ⟨b, hb⟩ := authority_total s.config a
  rw [hb, bind_ok, in_range_spec, bind_ok]
  split
  · exact ⟨_, rfl⟩
  obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
  rw [hrow, bind_ok]
  cases row with
  | none => exact ⟨_, rfl⟩
  | some j =>
    obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
    obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
    simp only [hbj, bind_ok, htt, active_spec]
    exact ⟨_, rfl⟩

theorem may_acknowledge_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (kind : server.receive.RequestKind) (xid : U32) :
    ∃ b, server.acknowledge.Server.may_acknowledge inst s p key kind xid = ok b := by
  have hav := available_total inst laws config s inv p key hk
  unfold server.acknowledge.Server.may_acknowledge
  rw [DhcpEncode.slice_idx _ _ hp, bind_ok]
  cases kind with
  | Selecting c a =>
    obtain ⟨v, hv⟩ := hav a
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
    obtain ⟨kv, hkv, -⟩ := DhcpServerRequestB.live_binding_spec inst laws s
      (by rw [inv.cfg]; exact inv) row hrowl a
    simp only [hv, bind_ok]
    split
    · rw [hrow, bind_ok, hkv, bind_ok]
      cases kv with
      | some _ => exact ⟨_, rfl⟩
      | none =>
        simp only [in_range_spec, bind_ok]
        split
        · obtain ⟨res, hres, -⟩ := DhcpServerAnswered.answered_spec inst config laws s inv p key hk
            (.Selecting c a) xid
          rw [hres, bind_ok]
          cases res <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | Rebooting a =>
    simp only [on_pool_spec, bind_ok]
    split
    · obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
      rw [hrow, bind_ok]
      cases row with
      | none => exact ⟨_, rfl⟩
      | some j =>
        obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
        obtain ⟨v, hv⟩ := hav a
        simp only [hbj, bind_ok, hv]
        exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | Extending a =>
    simp only [on_pool_spec, bind_ok]
    split
    · obtain ⟨e, he⟩ := extendable_total inst laws config s inv p hp key hk a
      rw [he, bind_ok]
      split
      · exact hav a
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem owned_elsewhere_total (c : server.config.Config) (b : server.Binding) (n : U64) :
    ∃ x, server.acknowledge.owned_elsewhere c b n = ok x := by
  unfold server.acknowledge.owned_elsewhere
  obtain ⟨a, ha⟩ := authority_total c b.address
  simp only [active_spec, ha, bind_ok]
  cases b.state <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

theorem notion_wrong_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (j : Usize) (hj : j.val < s.bindings_len.val) (a : U32) :
    ∃ b, server.acknowledge.Server.notion_wrong inst s p key j a = ok b := by
  unfold server.acknowledge.Server.notion_wrong
  obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j hj
  obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
  obtain ⟨o, ho⟩ := owned_elsewhere_total s.config bj t
  rw [hbj, bind_ok, htt, bind_ok, ho, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · rw [DhcpEncode.slice_idx _ _ hp, bind_ok, active_spec, bind_ok, in_range_spec, bind_ok]
      obtain ⟨v, hv⟩ := available_total inst laws config s inv p key hk a
      rw [hv, bind_ok]
      exact ⟨_, rfl⟩

theorem should_nak_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (p : Usize)
    (hp : p.val < s.config.pools.val.length) (key : server.Key) (hk : key.length.val ≤ 255)
    (kind : server.receive.RequestKind) :
    ∃ b, server.acknowledge.Server.should_nak inst s p key kind = ok b := by
  unfold server.acknowledge.Server.should_nak
  rw [DhcpEncode.slice_idx _ _ hp, bind_ok]
  obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst config s laws inv p key hk
  obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
  cases kind with
  | Selecting c a => exact ⟨_, rfl⟩
  | Rebooting a =>
    simp only [on_pool_spec, bind_ok]
    split
    · rw [hrow, bind_ok]
      cases row with
      | none => exact ⟨_, rfl⟩
      | some j =>
        obtain ⟨x, hx⟩ := notion_wrong_total inst laws config s inv p hp key hk j (hrowl j rfl) a
        simp only [hx, bind_ok]
        exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  | Extending a =>
    simp only
    split
    · simp only [on_pool_spec, bind_ok]
      split
      · rw [hrow, bind_ok]
        cases row with
        | none => exact ⟨_, rfl⟩
        | some j =>
          obtain ⟨bj, hbj, -⟩ := row_spec inst config s laws inv j (hrowl j rfl)
          simp only [hbj, bind_ok]
          exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem remaining_total (t : U64) (e : Option U64) :
    ∃ d, server.receive.remaining t e = ok d := by
  unfold server.receive.remaining
  cases e with
  | none => exact ⟨_, rfl⟩
  | some x =>
    simp only [lift]
    by_cases hgt : x > t
    · obtain ⟨z, hz, -⟩ := Library.ok_of_spec (U64.sub_spec (x := x) (y := t)
        (by have := (UScalar.lt_equiv _ _).1 hgt; omega))
      simp only [hgt, ↓reduceIte, hz, bind_ok]
      exact ⟨_, rfl⟩
    · simp only [hgt, ↓reduceIte, bind_ok]
      exact ⟨_, rfl⟩

theorem new_lease_total (s : server.Server M B O D J) (inv : Inv inst s.config s)
    (r : server.request.Request) (offer : Option server.Offer) (auth : Bool) :
    ∃ x, server.acknowledge.Server.new_lease inst s r offer auth = ok x := by
  unfold server.acknowledge.Server.new_lease
  obtain ⟨t, htt, htv⟩ := DhcpServerRequestA.now_s_spec inst s
  have htb : t.val ≤ 2 ^ 62 := by rw [htv]; exact DhcpServerRequestB.now_bound inst s inv
  cases offer with
  | some o =>
    obtain ⟨e, he, -⟩ := DhcpServerRequestA.deadline_s_spec t o.lease htb
    simp only [htt, bind_ok, he]
    exact ⟨_, rfl⟩
  | none =>
    cases auth with
    | false => exact ⟨_, rfl⟩
    | true =>
      obtain ⟨d, hd⟩ := policy_duration_total s.config r.lease
      obtain ⟨e, he, -⟩ := DhcpServerRequestA.deadline_s_spec t d htb
      simp only [↓reduceIte, hd, bind_ok, htt, he]
      exact ⟨_, rfl⟩

theorem ack_lease_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (r : server.request.Request)
    (row : Option Usize) (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (offer : Option server.Offer) (a : U32) :
    ∃ x, server.acknowledge.Server.ack_lease inst s r row offer a = ok x := by
  have inv' : Inv inst s.config s := by rw [inv.cfg]; exact inv
  unfold server.acknowledge.Server.ack_lease
  obtain ⟨b, hb⟩ := authority_total s.config a
  obtain ⟨kb, hkb⟩ := DhcpServerRequestB.keeps_expiry_total r
  obtain ⟨kv, hkv, -⟩ := DhcpServerRequestB.live_binding_spec inst laws s inv' row hrowl a
  obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
  rw [hb, bind_ok, hkb, bind_ok]
  split
  · rw [hkv, bind_ok]
    cases kv with
    | none => exact new_lease_total inst s inv' r offer b
    | some b1 =>
      obtain ⟨d, hd⟩ := remaining_total t b1.expires_s
      simp only [htt, hd, bind_ok]
      exact ⟨_, rfl⟩
  · exact new_lease_total inst s inv' r offer b

theorem slot_total (laws : Laws inst) (config : server.config.Config)
    (s : server.Server M B O D J) (inv : Inv inst config s) (row : Option Usize) :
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

theorem commit_total (laws : Laws inst) (s : server.Server M B O D J) (sl : Usize)
    (hsl : sl.val < (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.arenas.bindings).length)
    (nb : server.Binding) :
    ∃ s', server.acknowledge.Server.commit inst s sl nb = ok s' := by
  unfold server.acknowledge.Server.commit
  obtain ⟨sb, back, href, hmut, -⟩ := laws.bindings s.arenas.bindings
  have hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings =
      sb.val := by simp [viewOf, href]
  rw [hview] at hsl
  rw [hmut, DhcpServerDraft.bind_ok₂]
  obtain ⟨⟨d, ib⟩, hidx, -, -⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec sb sl hsl)
  rw [hidx, DhcpServerDraft.bind_ok₂]
  split
  · rename_i heq
    have hmax : sb.val.length ≤ Usize.max := sb.property
    obtain ⟨i, hi, -⟩ := Library.ok_of_spec
      (Usize.add_spec (x := s.bindings_len) (y := 1#usize) (by subst heq; scalar_tac))
    rw [hi, bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Closes the goal of `acknowledge_total` for a result that carries its own buffer. -/
syntax "ack_done" : tactic
macro_rules
  | `(tactic| ack_done) =>
    `(tactic| first | exact ⟨_, rfl, fun _ => ⟨rfl, rfl⟩⟩ | exact ⟨_, rfl, fun h => nomatch h⟩)

theorem acknowledge_total (laws : Laws inst) (s : server.Server M B O D J)
    (inv : Inv inst s.config s) {p key r j m out} (h : Prem s.config p key r j m out)
    (hj : inst.coreconvertAsRefSelf_JoinedSliceU8Inst.as_ref s.arenas.joined = ok j)
    (rx : Dhcp.IPv4)
    (hpo : poolAt s.config.pools.val (Dhcp.netOf m rx) = s.config.pools.val[p.val]?)
    (hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val)
    (kind : server.receive.RequestKind)
    (hkind : server.receive.request_kind r = ok (some kind)) (hkr : r.kind = .Request) :
    ∃ x, server.acknowledge.Server.acknowledge inst s r p key kind out = ok x ∧
      (x.1 = none → x.2.1 = s ∧ x.2.2.val.length = out.val.length) := by
  unfold server.acknowledge.Server.acknowledge
  obtain ⟨ra, hra⟩ : ∃ o, server.request.Request.request_address r = ok o := by
    unfold server.request.Request.request_address server.request.Address.valid; ok_tac
  rw [hra, bind_ok]
  cases ra with
  | none => ack_done
  | some a =>
    simp only
    obtain ⟨row, hrow, -, hrowl⟩ := binding_of_spec inst s.config s laws inv p key h.keyLen
    rw [hrow, bind_ok]
    obtain ⟨v, hv, -⟩ := grantable_spec inst s.config s laws inv p key h.keyLen h.pool row hrowl a
    rw [hv, bind_ok]
    cases v with
    | false => ack_done
    | true =>
      simp only [↓reduceIte]
      obtain ⟨offer, hoffer, hofferv⟩ := DhcpServerAnswered.answered_spec inst s.config laws s inv
        p key h.keyLen kind r.header.xid
      rw [hoffer, bind_ok]
      have hks := DhcpServerRequestB.request_kind_spec r kind hkind
      have hoffok : ∀ o, offer = some o → OfferOk s.config o ∧ r.header.ciaddr = 0#u32 := by
        intro o ho
        obtain ⟨hmem, -, -, -, q, a', hq, -⟩ := hofferv o ho
        subst hq
        exact ⟨inv.offers o hmem, hks.2.2⟩
      obtain ⟨al, hal⟩ := ack_lease_total inst laws s.config s inv r row hrowl offer a
      rw [hal, bind_ok]
      cases al with
      | none => ack_done
      | some l =>
        obtain ⟨lease, exp⟩ := l
        have hlf := DhcpServerRequestB.ack_lease_spec inst laws s inv r m h.req row
          (fun j hj => by have := hrowl j hj; simpa using this) offer (fun o ho => (hoffok o ho).1) a
          lease exp hal
        simp only [uncurry_apply_pair]
        obtain ⟨sl, hsl⟩ := slot_total inst laws s.config s inv row
        rw [hsl, bind_ok]
        cases sl with
        | none => ack_done
        | some sl =>
          obtain ⟨hsj, hsn⟩ := DhcpServerRequestB.slot_spec inst laws s inv row sl hsl
          simp only
          obtain ⟨prm, hprm, -, hprmc, hprme, hprmk⟩ :=
            params_of_spec inst s.config s laws inv row hrowl
          rw [hprm, bind_ok, hj, bind_ok]
          obtain ⟨⟨o3, out1⟩, hgr⟩ := grant_total h prm hprmc hprme .Ack a lease
            (DhcpServerConfigR.LeaseOk.ne_zero hlf.fine)
          simp only [server.acknowledge.acked, hgr, bind_ok]
          cases o3 with
          | none =>
            exact ⟨_, rfl, fun _ => ⟨rfl, DhcpServerOutLen.grant_len h prm hprmc hprme .Ack a lease
              (DhcpServerConfigR.LeaseOk.ne_zero hlf.fine) _ hgr⟩⟩
          | some res =>
            obtain ⟨len, dest, recorded⟩ := res
            simp only [uncurry_apply_pair]
            have hblen := inv.blen
            have hslv : sl.val < (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
                s.arenas.bindings).length := by
              cases row with
              | some j =>
                rw [hsj j rfl]; have := hrowl j rfl; omega
              | none =>
                rcases hsn rfl with ⟨h1, h2⟩ | ⟨h1, -⟩
                · rw [h1]; exact h2
                · omega
            obtain ⟨s1, hs1⟩ := commit_total inst laws s sl hslv
              { pool := p, key := key, address := a, expires_s := exp,
                state := .Live, params := recorded }
            cases offer with
            | none =>
              simp only
              rw [hs1, bind_ok]
              obtain ⟨-, -, hol, -, hoa, -⟩ :=
                DhcpServerRequestB.commit_spec inst laws s sl _ s1 hs1
              have hoff : offersOf inst s1 = offersOf inst s := by
                unfold offersOf; rw [hoa, hol]
              obtain ⟨s2, hs2⟩ := forget_offer_total inst laws s1
                (by rw [hoa, hol]; exact inv.olen)
                (by rw [hoff]; intro o ho; exact (inv.offers o ho).key) key h.keyLen
              rw [hs2, bind_ok]
              ack_done
            | some ofr =>
              -- the parameters `grant` returns, through its contract
              let db : Dhcp.ServerDb := ⟨fun _ => some ⟨0, none, none, none, paramsOf prm, false⟩,
                fun _ => False, fun _ => none, fun _ => none⟩
              have hidle : r.client_id.length.val ≤ 255 :=
                le_trans hid (DhcpServerSound.sound_settings _ inv.sound).clientIdMax
              have hRP : ReplyPremises s.config p key r j m rx out :=
                ⟨h.sound, h.pool, hpo, h.req, hid, hidle, h.key, h.keyLen, h.requests, h.room⟩
              obtain ⟨-, -, -, -, -, hrc, hre, -, -, -, hglen⟩ := DhcpServerGrantReply.grant_contract
                s.config p key r j prm m rx db .Ack a lease out len dest recorded out1 hRP
                (fun _ => rfl) hprmc hprme hprmk (DhcpServerConfigR.LeaseOk.ne_zero hlf.fine)
                (DhcpServerConfigR.LeaseOk.ne_max hlf.fine)
                (Or.inr ⟨rfl, by rw [h.req.type, hkr]; rfl,
                  DhcpServerAckR.request_address_spec r m h.req _ hra a rfl⟩) hgr
              obtain ⟨hmem, -⟩ := hofferv ofr rfl
              have hok := inv.offers ofr hmem
              obtain ⟨cf, hcf, -⟩ := DhcpServerAnswered.conflicts_spec ofr.params recorded
                hok.count hok.entries hrc hre
              simp only
              rw [hcf, bind_ok]
              cases cf with
              | true =>
                simp only [↓reduceIte]
                obtain ⟨⟨o5, out2⟩, hn⟩ := nak_total inst s
                  { h with room := by rw [hglen]; exact h.room } hj
                rw [hn, DhcpServerDraft.bind_ok₂]
                ack_done
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hs1, bind_ok]
                ack_done

/-- DHCPREQUEST returns from every invariant state. -/
theorem request_total (config : server.config.Config) (s : server.Server M B O D J)
    (r : server.request.Request) (m : Dhcp.Message) (iface : U32) (out : Slice U8)
    (hpre : Premises inst config s r m out) (hkr : r.kind = .Request) :
    ∃ x, server.acknowledge.Server.request inst s r iface out = ok x := by
  obtain ⟨laws, inv, hreq, hroom, hkf, hrf⟩ := hpre
  have hcfg := inv.cfg
  subst hcfg
  unfold server.acknowledge.Server.request
  split
  · exact ⟨_, rfl⟩
  rename_i hlong
  have hid : r.client_id.length.val ≤ s.config.client_id_bytes_max.val := by
    have : ¬ s.config.client_id_bytes_max.val < r.client_id.length.val := hlong
    omega
  have hidle : r.client_id.length.val ≤ 255 :=
    le_trans hid (DhcpServerSound.sound_settings _ inv.sound).clientIdMax
  obtain ⟨jsl, jback, hjsl, -, -⟩ := laws.joined s.arenas.joined
  have hjv : jsl.val = joinedOf inst s := (joinedOf_of hjsl).symm
  obtain ⟨key, hkey, hkeyOf, hklen⟩ := hkf jsl hjv hidle
  have hreqs := hrf jsl hjv
  rw [hjsl, bind_ok, hkey, bind_ok]
  obtain ⟨net, hnet, hnetv⟩ := DhcpServerConfigR.net_of_spec r m iface (hjv ▸ hreq) hkr
  have rest : ∃ x, (do
      let i ← server.receive.net_of r iface
      let o ← server.config.pool_of s.config.pools i
      match o with
      | none => ok (server.Outcome.Silent, s, out)
      | some p =>
        let o1 ← server.receive.request_kind r
        match o1 with
        | none => ok (server.Outcome.Silent, s, out)
        | some k =>
          let b0 ← server.request.Request.identified r
          if b0 then
            let b ← server.acknowledge.Server.may_acknowledge inst s p key k r.header.xid
            if b then
              let (o2, self1, out1) ← server.acknowledge.Server.acknowledge inst s r p key k out
              match o2 with
              | none =>
                let b2 ← server.acknowledge.Server.should_nak inst self1 p key k
                if b2 then
                  let (outcome, out2) ← server.acknowledge.Server.nak inst self1 r p out1
                  ok (outcome, self1, out2)
                else ok (server.Outcome.Silent, self1, out1)
              | some outcome => ok (outcome, self1, out1)
            else
              let b1 ← server.acknowledge.Server.should_nak inst s p key k
              if b1 then
                let (outcome, out1) ← server.acknowledge.Server.nak inst s r p out
                ok (outcome, s, out1)
              else ok (server.Outcome.Silent, s, out)
          else ok (server.Outcome.Silent, s, out)) = ok x := by
    obtain ⟨po, hpo, hpov, hpol⟩ := DhcpServerPoolsD.pool_of_spec s.config.pools net
    rw [hnet, bind_ok, hpo, bind_ok]
    cases po with
    | none => exact ⟨_, rfl⟩
    | some p =>
      have hp := hpol p rfl
      have hpoolOf : poolAt s.config.pools.val (Dhcp.netOf m (ip iface)) =
          s.config.pools.val[p.val]? := by
        rw [← hnetv, ← hpov]
        rfl
      have hprem : Prem s.config p key r jsl m out :=
        ⟨inv.sound, hp, hjv ▸ hreq, hkeyOf, hklen, hreqs, hroom⟩
      obtain ⟨rk, hrk⟩ : ∃ o, server.receive.request_kind r = ok o := by
        unfold server.receive.request_kind; ok_tac
      simp only
      rw [hrk, bind_ok]
      cases rk with
      | none => exact ⟨_, rfl⟩
      | some k =>
        simp only
        obtain ⟨bi, hbi⟩ : ∃ b, server.request.Request.identified r = ok b := ⟨_, rfl⟩
        rw [hbi, bind_ok]
        cases bi with
        | false => exact ⟨_, rfl⟩
        | true =>
        simp only [↓reduceIte]
        obtain ⟨b, hb⟩ := may_acknowledge_total inst laws s.config s inv p hp key hklen k
          r.header.xid
        rw [hb, bind_ok]
        split
        · obtain ⟨⟨o2, s1, out1⟩, ha, hnone⟩ := acknowledge_total inst laws s inv hprem hjsl
            (ip iface) hpoolOf hid k hrk hkr
          rw [ha, bind_ok]
          cases o2 with
          | some _ => exact ⟨_, rfl⟩
          | none =>
            obtain ⟨hs1, hlen1⟩ := hnone rfl
            simp only at hs1 hlen1
            subst hs1
            obtain ⟨b2, hb2⟩ := should_nak_total inst laws s1.config s1 inv p hp key hklen k
            show ∃ x, (do
                let b2 ← server.acknowledge.Server.should_nak inst s1 p key k
                if b2 then
                  let (outcome, out2) ← server.acknowledge.Server.nak inst s1 r p out1
                  ok (outcome, s1, out2)
                else ok (server.Outcome.Silent, s1, out1) : Result _) = ok x
            rw [hb2, bind_ok]
            split
            · obtain ⟨⟨o, out2⟩, hn⟩ := nak_total inst s1
                { hprem with room := by rw [hlen1]; exact hroom } hjsl
              rw [hn, DhcpServerDraft.bind_ok₂]
              exact ⟨_, rfl⟩
            · exact ⟨_, rfl⟩
        · obtain ⟨b1, hb1⟩ := should_nak_total inst laws s.config s inv p hp key hklen k
          rw [hb1, bind_ok]
          split
          · obtain ⟨⟨o, out1⟩, hn⟩ := nak_total inst s hprem hjsl
            rw [hn, DhcpServerDraft.bind_ok₂]
            exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
  cases hsid : r.server_id with
  | Absent => simp only; exact rest
  | Invalid => exact ⟨_, rfl⟩
  | Valid chosen =>
    simp only
    obtain ⟨ob, hob, -⟩ := DhcpServerConfigR.own_address_spec s.config.pools chosen
    rw [hob, bind_ok]
    split
    · exact rest
    · obtain ⟨s1, hs1⟩ := forget_offer_total inst laws s inv.olen
        (fun o ho => (inv.offers o ho).key) key hklen
      rw [hs1, bind_ok]
      exact ⟨_, rfl⟩

end DhcpServerTotalRequest
