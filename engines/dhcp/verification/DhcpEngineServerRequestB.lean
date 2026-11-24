import DhcpEngineServerRequestA

/-! # The DHCPREQUEST path: the lease, the row, the commit

Spec lemmas for the methods `Server::acknowledge` calls after its tests
(`engines/dhcp/src/server/acknowledge.rs`): `ack_lease` (the lease and
the expiry the binding commits, `AckCommits`' lease clauses and the
renewal without authority), `slot` (the client's own row, an unused row,
or one whose lease is not live), `params_of`, `commit` (one row written)
and `forget_offer` (the client's held offers let go); the form of a
request (`request_kind_spec`); and what `may_acknowledge` and `should_nak`
need of an INIT-REBOOT client. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR
  DhcpServerConfigR DhcpServerRequestA

namespace DhcpServerRequestB

variable {M B O D J : Type} (inst : server.Memory M B O D J)

theorem now_bound (s : server.Server M B O D J) (hI : Inv inst s.config s) : nowOf s ≤ 2 ^ 62 := by
  have := hI.now
  unfold nowOf
  omega

theorem live_some (b : server.Binding) (now : Nat) (e : U64) (he : b.expires_s = some e)
    (hl : live b now = true) : now < e.val := by
  unfold live at hl
  rw [he] at hl
  cases hs : b.state <;> rw [hs] at hl
  · simpa using hl
  · cases hl

/-- What the lease and expiry of an acknowledgement meet. -/
structure LeaseFacts (s : server.Server M B O D J) (r : server.request.Request)
    (row : Option Usize) (lease : Duration) (exp : Option U64) : Prop where
  fine : LeaseOk lease
  unexpired : Dhcp.ltT (some (nowOf s)) (exp.map (·.val)) = true
  sent : Dhcp.durLe (durOf lease) (Dhcp.relTo (nowOf s) (exp.map (·.val))) = true
  fits : ∀ t, exp = some t → t.val < nowOf s + 4294967295
  keep : r.header.ciaddr ≠ 0#u32 → ¬ (specCfg s.config).authority (ip r.header.ciaddr) →
    ∃ j b, row = some j ∧ (viewB inst s)[j.val]? = some b ∧ live b (nowOf s) = true ∧
      b.address = r.header.ciaddr ∧ exp = b.expires_s

/-- A lease taken from now (`deadline_s`): what the acknowledgement's lease
and expiry meet, given that the renewal clause does not apply. -/
theorem fresh_facts (s : server.Server M B O D J) (r : server.request.Request)
    (row : Option Usize) (lease : Duration) (t : U64)
    (htv : t.val = nowOf s) (exp : Option U64)
    (hev : exp.map (·.val) = match lease with
      | .Seconds n => some (t.val + n.val)
      | .Infinity => none)
    (hlo : LeaseOk lease)
    (hkeep : r.header.ciaddr ≠ 0#u32 → ¬ (specCfg s.config).authority (ip r.header.ciaddr) →
      False) :
    LeaseFacts inst s r row lease exp := by
  cases lease with
  | Infinity =>
    simp only [Option.map_eq_none_iff] at hev
    subst hev
    exact ⟨hlo, rfl, rfl, fun _ h => (by cases h), fun hc ha => (hkeep hc ha).elim⟩
  | Seconds n =>
    have hn1 : 1 ≤ n.val := hlo.1
    have hn2 : n.val < 4294967295 := hlo.2
    rw [htv] at hev
    refine ⟨hlo, ?_, ?_, ?_, fun hc ha => (hkeep hc ha).elim⟩
    · rw [hev]
      simp only [Dhcp.ltT, decide_eq_true_eq]
      omega
    · rw [hev]
      simp only [durOf, Dhcp.relTo, Dhcp.durLe, decide_eq_true_eq]
      omega
    · intro t' ht'
      rw [ht'] at hev
      simp only [Option.map_some, Option.some.injEq] at hev
      omega

/-- A lease of at least a second that the wire carries as itself is one
the configuration may hold. -/
theorem leaseOk_of (d : Duration) (h0 : d ≠ .Seconds 0#u32)
    (hmax : d ≠ .Seconds 4294967295#u32) : LeaseOk d := by
  cases d with
  | Infinity => trivial
  | Seconds n =>
    have hb : n.val < 4294967296 := by have := n.hBounds; simpa using this
    have h0' : n.val ≠ 0 := fun he => h0 (by congr 1; exact UScalar.eq_of_val_eq (by rw [he]; rfl))
    have hm' : n.val ≠ 4294967295 := fun he => hmax (by
      congr 1; exact UScalar.eq_of_val_eq (by rw [he]; rfl))
    exact ⟨by omega, by omega⟩

theorem ack_lease_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (row : Option Usize) (hrow : ∀ j, row = some j → j.val < s.bindings_len.val)
    (offer : Option server.Offer)
    (hoff : ∀ o, offer = some o → OfferOk s.config o ∧ r.header.ciaddr = 0#u32)
    (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.Server.ack_lease inst s r row offer = ok (some (lease, exp))) :
    LeaseFacts inst s r row lease exp := by
  have hsf := sound_of inst s hI
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  cases offer with
  | some o =>
    obtain ⟨hok, hc0⟩ := hoff o rfl
    unfold server.acknowledge.Server.ack_lease at h
    simp only at h
    rw [ht, bind_ok] at h
    obtain ⟨e, he, hev⟩ := deadline_s_spec t o.lease (by rw [htv]; exact now_bound inst s hI)
    rw [he, bind_ok] at h
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact fresh_facts inst s r row _ t htv _ hev (leaseOk_of _ hok.leaseZero hok.leaseMax)
      (fun hc _ => hc hc0)
  | none =>
  obtain ⟨ab, hab, habiff⟩ := authority_spec s.config r.header.ciaddr
  unfold server.acknowledge.Server.ack_lease at h
  simp only at h
  rw [hab, bind_ok] at h
  by_cases hpol : r.header.ciaddr = 0#u32 ∨ ab = true
  · rw [ite_eq_right (by rcases hpol with hc | hc <;> simp [hc])] at h
    obtain ⟨d, hd, h⟩ := bind_eq_ok.1 h
    rw [ht, bind_ok] at h
    obtain ⟨e, he, hev⟩ := deadline_s_spec t d (by rw [htv]; exact now_bound inst s hI)
    rw [he, bind_ok] at h
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    have hlo := policy_duration_spec s.config r.lease hsf.default hsf.maximum
      (req_lease_lt r m hr) _ hd
    refine fresh_facts inst s r row _ t htv _ hev hlo ?_
    intro hc ha
    rcases hpol with hp | hp
    · exact hc hp
    · exact ha (habiff.1 hp)
  · have hc0 : r.header.ciaddr ≠ 0#u32 := fun h => hpol (Or.inl h)
    have hab0 : ab = false := by
      cases ab with
      | false => rfl
      | true => exact (hpol (Or.inr rfl)).elim
    subst hab0
    rw [ite_eq_left (by simp [hc0])] at h
    cases row with
    | none => simp at h
    | some j =>
      have hj := hrow j rfl
      have hjv : j.val < (viewB inst s).length := lt_of_lt_of_le hj hI.blen
      obtain ⟨b, hb⟩ : ∃ b, (viewB inst s)[j.val]? = some b :=
        ⟨_, List.getElem?_eq_getElem hjv⟩
      have hbrow : RowOk s.config (nowOf s) b := hI.rows b (mem_take_of _ _ _ _ hj hb)
      simp only at h
      rw [row_spec inst laws s j b hb, bind_ok, ht, bind_ok, active_spec, bind_ok] at h
      by_cases hc : (live b t.val && decide (b.address = r.header.ciaddr)) = true
      · rw [ite_eq_left hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hl, ha⟩ := hc
        rw [htv] at hl
        have hkeep : r.header.ciaddr ≠ 0#u32 →
            ¬ (specCfg s.config).authority (ip r.header.ciaddr) →
            ∃ j' b', some j = some j' ∧ (viewB inst s)[j'.val]? = some b' ∧
              live b' (nowOf s) = true ∧ b'.address = r.header.ciaddr ∧ exp = b'.expires_s := by
          intro _ _
          refine ⟨j, b, rfl, hb, hl, ha, ?_⟩
          cases hexp : b.expires_s with
          | none =>
            rw [hexp] at h
            simp [server.receive.remaining] at h
            exact h.2.symm
          | some e =>
            have hlt := live_some b _ e hexp hl
            have hfit := hbrow.expiry e hexp
            obtain ⟨c, hcr, _⟩ := remaining_spec t e (by rw [htv]; exact hlt) (by rw [htv]; exact hfit)
            rw [hexp, hcr, bind_ok] at h
            simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
            exact h.2.symm
        cases hexp : b.expires_s with
        | none =>
          rw [hexp] at h
          simp [server.receive.remaining] at h
          obtain ⟨h1, h2⟩ := h
          subst h1 h2
          exact ⟨trivial, rfl, rfl, fun _ h => (by cases h), hkeep⟩
        | some e =>
          have hlt := live_some b _ e hexp hl
          have hfit := hbrow.expiry e hexp
          obtain ⟨c, hcr, hcv⟩ := remaining_spec t e (by rw [htv]; exact hlt)
            (by rw [htv]; exact hfit)
          rw [hexp, hcr, bind_ok] at h
          simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1 h2
          rw [htv] at hcv
          refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, hkeep⟩
          · simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
            exact hlt
          · simp only [Option.map_some, durOf, Dhcp.relTo, Dhcp.durLe, decide_eq_true_eq]
            omega
          · intro t' ht'
            cases ht'
            exact hfit
      · rw [ite_eq_right hc] at h
        simp at h

/-! ## The row a binding takes -/

theorem slot_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (row : Option Usize) (sl : Usize)
    (h : server.acknowledge.Server.slot inst s row = ok (some sl)) :
    (∀ j, row = some j → sl = j) ∧
    (row = none → (sl.val = s.bindings_len.val ∧ s.bindings_len.val < (viewB inst s).length) ∨
      (sl.val < s.bindings_len.val ∧ ∃ b, (viewB inst s)[sl.val]? = some b ∧
        live b (nowOf s) = false)) := by
  unfold server.acknowledge.Server.slot at h
  cases row with
  | some j =>
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨fun j hj => (by cases hj; rfl), fun h => by cases h⟩
  | none =>
    refine ⟨fun j hj => (by cases hj), fun _ => ?_⟩
    obtain ⟨sb, hsb, hv⟩ := bindings_ref inst laws s
    simp only at h
    rw [hsb, bind_ok] at h
    by_cases hlt : s.bindings_len < Slice.len sb
    · rw [ite_eq_left hlt] at h
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      left
      refine ⟨rfl, ?_⟩
      have := (UScalar.lt_equiv _ _).1 hlt
      rw [len_eq, hv] at this
      exact this
    · rw [ite_eq_right hlt] at h
      obtain ⟨t, ht, htv⟩ := now_s_spec inst s
      rw [ht, bind_ok] at h
      obtain ⟨r, hr, hfound⟩ := inactive_row_spec sb s.bindings_len t (by rw [hv]; exact hI.blen)
      rw [hr] at h
      simp only [ok.injEq] at h
      subst h
      right
      obtain ⟨_, hsl, b, hb, hpb⟩ := hfound.hit sl rfl
      rw [hv] at hb
      refine ⟨hsl, b, hb, ?_⟩
      rw [← htv]
      simpa using hpb

theorem params_of_spec (laws : Laws inst) (s : server.Server M B O D J) (row : Option Usize)
    (hrow : ∀ j, row = some j → j.val < (viewB inst s).length) :
    ∃ prm, server.receive.Server.params_of inst s row = ok prm ∧
      (row = none → prm = server.Params.EMPTY) ∧
      (∀ j, row = some j → ∃ b, (viewB inst s)[j.val]? = some b ∧ prm = b.params) := by
  unfold server.receive.Server.params_of
  cases row with
  | none => exact ⟨_, rfl, fun _ => rfl, fun j h => by cases h⟩
  | some j =>
    have hj := hrow j rfl
    simp only
    rw [row_spec inst laws s j _ (List.getElem?_eq_getElem hj), bind_ok]
    refine ⟨_, rfl, fun h => (by cases h), fun j' hj' => ?_⟩
    cases hj'
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩

/-! ## Writing the tables -/

theorem commit_spec (laws : Laws inst) (s : server.Server M B O D J) (sl : Usize)
    (nb : server.Binding) (s1 : server.Server M B O D J)
    (h : server.acknowledge.Server.commit inst s sl nb = ok s1) :
    s1.now_ms = s.now_ms ∧ s1.config = s.config ∧ s1.offers_len = s.offers_len ∧
    s1.declined_len = s.declined_len ∧ s1.arenas.offers = s.arenas.offers ∧
    s1.arenas.declined = s.arenas.declined ∧
    s1.arenas.joined = s.arenas.joined ∧ s1.declined_outside_max = s.declined_outside_max ∧
    sl.val < (viewB inst s).length ∧ viewB inst s1 = (viewB inst s).set sl.val nb ∧
    s1.bindings_len.val =
      (if sl.val = s.bindings_len.val then s.bindings_len.val + 1 else s.bindings_len.val) := by
  obtain ⟨sb, back, href, hmut, hback⟩ := laws.bindings s.arenas.bindings
  have hv := view_of _ _ _ href
  unfold server.acknowledge.Server.commit at h
  rw [hmut, bind_ok] at h
  simp only at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
  unfold Slice.index_mut_usize at hx
  obtain ⟨y, hy, hx⟩ := bind_eq_ok.1 hx
  simp only [ok.injEq] at hx
  subst hx
  have h' : (if sl = s.bindings_len then
      (s.bindings_len + 1#usize) >>= (fun i => ok { s with
        arenas := { s.arenas with bindings := back (Slice.set sb sl nb) }, bindings_len := i })
      else ok { s with arenas := { s.arenas with bindings := back (Slice.set sb sl nb) } } :
      Result (server.Server M B O D J)) = ok s1 := h
  clear h
  have h := h'
  clear h'
  have hsl : sl.val < sb.val.length := by
    unfold Slice.index_usize at hy
    cases hg : sb[sl]? with
    | none =>
      rw [hg] at hy
      simp at hy
    | some _ =>
      rw [Slice.getElem?_Usize_eq] at hg
      exact (List.getElem?_eq_some_iff.1 hg).1
  have hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      (back (Slice.set sb sl nb)) = sb.val.set sl.val nb := by
    rw [view_of _ _ _ (hback _ (Slice.set_length sb sl nb)), Slice.set_val_eq]
  by_cases he : sl = s.bindings_len
  · rw [ite_eq_left he] at h
    obtain ⟨i, hi, hiv⟩ := succ_of s.bindings_len (Slice.len sb)
      ((UScalar.lt_equiv _ _).1 (by
        rw [← he]
        exact (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hsl)))
    simp only [hi, bind_tc_ok, ok.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [viewB, hv]; exact hsl, ?_, ?_⟩
    · show viewOf _ (back (Slice.set sb sl nb)) = _
      rw [hview]
      simp only [viewB, hv]
    · simp only [he, ↓reduceIte]
      exact hiv
  · rw [ite_eq_right he] at h
    simp only [ok.injEq] at h
    subst h
    have hne : sl.val ≠ s.bindings_len.val := fun h' => he ((UScalar.eq_equiv _ _).2 h')
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [viewB, hv]; exact hsl, ?_, ?_⟩
    · show viewOf _ (back (Slice.set sb sl nb)) = _
      rw [hview]
      simp only [viewB, hv]
    · simp [hne]

theorem forget_offer_spec (laws : Laws inst) (s : server.Server M B O D J)
    (holen0 : s.offers_len.val ≤ (viewO inst s).length) (key : server.Key) (s1 : server.Server M B O D J)
    (h : server.acknowledge.Server.forget_offer inst s key = ok s1) :
    s1.now_ms = s.now_ms ∧ s1.config = s.config ∧ s1.bindings_len = s.bindings_len ∧
    s1.declined_len = s.declined_len ∧ s1.arenas.bindings = s.arenas.bindings ∧
    s1.arenas.declined = s.arenas.declined ∧
    s1.arenas.joined = s.arenas.joined ∧ s1.declined_outside_max = s.declined_outside_max ∧
    s1.offers_len.val ≤ (viewO inst s1).length ∧
    offersOf inst s1 = (offersOf inst s).filter (keepOffer key) := by
  obtain ⟨so, back, href, hmut, hback⟩ := laws.offers s.arenas.offers
  have hv := view_of _ _ _ href
  unfold server.acknowledge.Server.forget_offer at h
  rw [hmut, bind_ok] at h
  simp only at h
  obtain ⟨⟨kept, so'⟩, hd, h⟩ := bind_eq_ok.1 h
  have h' : (ok { s with offers_len := kept, arenas := { s.arenas with offers := back so' } } :
      Result (server.Server M B O D J)) = ok s1 := h
  simp only [ok.injEq] at h'
  subst h'
  have hlen : s.offers_len.val ≤ so.val.length := by rw [← hv]; exact holen0
  obtain ⟨hl', hk, ht⟩ := drop_key_offers_spec so s.offers_len key hlen kept so' hd
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back so') = so'.val :=
    view_of _ _ _ (hback so' hl')
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show kept.val ≤ (viewOf _ (back so')).length
    rw [hview, hl']
    omega
  · show (viewOf _ (back so')).take kept.val = _
    rw [hview, ht, offersOf, hv]

/-! ## The form of a request -/

theorem request_kind_spec (r : server.request.Request) (k : server.receive.RequestKind)
    (h : server.receive.request_kind r = ok (some k)) :
    match k with
    | .Selecting c a => r.server_id = .Valid c ∧ r.requested = .Valid a ∧ r.header.ciaddr = 0#u32
    | .Rebooting a => r.server_id = .Absent ∧ r.requested = .Valid a ∧ r.header.ciaddr = 0#u32
    | .Extending a => r.server_id = .Absent ∧ r.requested = .Absent ∧
        r.header.ciaddr ≠ 0#u32 ∧ a = r.header.ciaddr := by
  unfold server.receive.request_kind at h
  cases hs : r.server_id <;> cases hq : r.requested <;> simp only [hs, hq] at h
  · by_cases hc : r.header.ciaddr = 0#u32
    · simp [hc] at h
    · simp only [bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte, ok.injEq,
        Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, hc, rfl⟩
  · simp at h
  · by_cases hc : r.header.ciaddr = 0#u32
    · simp only [hc, ↓reduceIte, ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, hc⟩
    · simp [hc] at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · by_cases hc : r.header.ciaddr = 0#u32
    · simp only [hc, ↓reduceIte, ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, hc⟩
    · simp [hc] at h

/-! ## INIT-REBOOT -/

theorem may_ack_reboot (s : server.Server M B O D J) (pool : Usize) (key : server.Key)
    (a : U32) (hp : pool.val < s.config.pools.val.length)
    (xid : U32)
    (h : server.acknowledge.Server.may_acknowledge inst s pool key (.Rebooting a) xid = ok true) :
    ∃ j, server.receive.Server.binding_of inst s pool key = ok (some j) := by
  unfold server.acknowledge.Server.may_acknowledge at h
  rw [index_of s.config.pools pool _ (List.getElem?_eq_getElem hp), bind_ok] at h
  simp only at h
  rw [on_pool_spec, bind_ok] at h
  split at h
  · obtain ⟨o, ho, h⟩ := bind_eq_ok.1 h
    cases o with
    | none => simp at h
    | some j => exact ⟨j, ho⟩
  · simp at h

theorem should_nak_reboot (s : server.Server M B O D J) (pool : Usize) (key : server.Key)
    (a : U32) (hp : pool.val < s.config.pools.val.length)
    (h : server.acknowledge.Server.should_nak inst s pool key (.Rebooting a) = ok true) :
    ¬ ((a &&& s.config.pools.val[pool.val].mask) = s.config.pools.val[pool.val].network) ∨
      ∃ j, server.receive.Server.binding_of inst s pool key = ok (some j) := by
  unfold server.acknowledge.Server.should_nak at h
  rw [index_of s.config.pools pool _ (List.getElem?_eq_getElem hp), bind_ok] at h
  simp only at h
  rw [on_pool_spec, bind_ok] at h
  by_cases hon : (a &&& s.config.pools.val[pool.val].mask) = s.config.pools.val[pool.val].network
  · rw [ite_eq_left (by simp [hon])] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.1 h
    cases o with
    | none => simp at h
    | some j => exact Or.inr ⟨j, ho⟩
  · exact Or.inl hon

end DhcpServerRequestB
