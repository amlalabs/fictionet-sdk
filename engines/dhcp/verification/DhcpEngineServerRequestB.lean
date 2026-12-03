import DhcpEngineServerRequestA
import DhcpEngineServerPlacesFrameRow

/-! # The DHCPREQUEST path: the lease, the row, the commit

Spec lemmas for the methods `Server::acknowledge` calls after its tests
(`engines/dhcp/src/server/acknowledge.rs`): `ack_lease` (the lease and
the expiry the binding commits, `AckCommits`' lease clauses and the
renewal without authority), `slot` (the client's own row, an unused row,
or one whose lease is not live), `params_of`, `commit` (one row written)
and `forget_offer` (the client's held offers let go); the form of a
request (`request_kind_spec`); and what `may_acknowledge` and `should_nak`
need of an INIT-REBOOT client. -/

set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerTableR
  DhcpServerConfigR DhcpServerRequestA DhcpServerPlacesFrame DhcpServerPlacesFrameRow

namespace DhcpServerRequestB

variable {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)

theorem now_bound (s : server.Server M B O D Pl J) (hI : Inv inst s.config s) : nowOf s ≤ 2 ^ 62 := by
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
structure LeaseCore (s : server.Server M B O D Pl J) (lease : Duration) (exp : Option U64) : Prop where
  fine : LeaseOk lease
  unexpired : Dhcp.ltT (some (nowOf s)) (exp.map (·.val)) = true
  sent : Dhcp.durLe (durOf lease) (Dhcp.relTo (nowOf s) (exp.map (·.val))) = true
  fits : ∀ t, exp = some t → t.val < nowOf s + 4294967295

/-- What the lease and expiry of an acknowledgement of `a` meet, with the
client's row `row` and the offer `offer` it answers: without authority for
`a`, the client's live lease of `a` keeps its expiry, and the lease is
that of a live lease of `a` the client holds or of the offer. -/
structure LeaseFacts (s : server.Server M B O D Pl J) (row : Option Usize) (a : U32)
    (offer : Option server.Offer) (lease : Duration) (exp : Option U64) : Prop
    extends LeaseCore s lease exp where
  keep : ¬ (specCfg s.config).authority (ip a) → ∀ j b, row = some j →
    (viewB inst s)[j.val]? = some b → live b (nowOf s) = true → b.address = a →
    exp = b.expires_s
  held : ¬ (specCfg s.config).authority (ip a) →
    (∃ j b, row = some j ∧ (viewB inst s)[j.val]? = some b ∧ live b (nowOf s) = true ∧
      b.address = a) ∨ ∃ o, offer = some o

/-- A lease taken from now (`deadline_s`): what the acknowledgement's lease
and expiry meet. -/
theorem fresh_core (s : server.Server M B O D Pl J) (lease : Duration) (t : U64)
    (htv : t.val = nowOf s) (exp : Option U64)
    (hev : exp.map (·.val) = match lease with
      | .Seconds n => some (t.val + n.val)
      | .Infinity => none)
    (hlo : LeaseOk lease) : LeaseCore s lease exp := by
  cases lease with
  | Infinity =>
    simp only [Option.map_eq_none_iff] at hev
    subst hev
    exact ⟨hlo, rfl, rfl, fun _ h => (by cases h)⟩
  | Seconds n =>
    have hn1 : 1 ≤ n.val := hlo.1
    have hn2 : n.val < 4294967295 := hlo.2
    rw [htv] at hev
    refine ⟨hlo, ?_, ?_, ?_⟩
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

/-- `live_binding`: the client's row when it is a live lease of `a`. -/
theorem live_binding_spec (laws : Laws inst) (s : server.Server M B O D Pl J)
    (hI : Inv inst s.config s) (row : Option Usize)
    (hrow : ∀ j, row = some j → j.val < s.bindings_len.val) (a : U32) :
    ∃ k, server.acknowledge.Server.live_binding inst s row a = ok k ∧
      (∀ b, k = some b → ∃ j, row = some j ∧ (viewB inst s)[j.val]? = some b ∧
        live b (nowOf s) = true ∧ b.address = a) ∧
      (∀ j b, row = some j → (viewB inst s)[j.val]? = some b → live b (nowOf s) = true →
        b.address = a → k = some b) := by
  unfold server.acknowledge.Server.live_binding
  cases row with
  | none =>
    refine ⟨none, rfl, ?_, ?_⟩
    · intro b hb
      cases hb
    · intro j b hj
      cases hj
  | some j =>
    have hjv : j.val < (viewB inst s).length := lt_of_lt_of_le (hrow j rfl) hI.blen
    obtain ⟨t, ht, htv⟩ := now_s_spec inst s
    simp only
    rw [row_spec inst laws s j _ (List.getElem?_eq_getElem hjv), bind_ok, ht, bind_ok,
      active_spec, bind_ok]
    by_cases hc : (live (viewB inst s)[j.val] t.val && decide ((viewB inst s)[j.val].address = a))
        = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨some _, rfl, fun b hb => ?_, fun j' b hj' hb _ _ => ?_⟩
      · cases hb
        exact ⟨j, rfl, List.getElem?_eq_getElem hjv, by rw [← htv]; exact hc.1, hc.2⟩
      · cases hj'
        rw [List.getElem?_eq_getElem hjv] at hb
        cases hb
        rfl
    · rw [ite_eq_right hc]
      refine ⟨none, rfl, ?_, fun j' b hj' hb hl ha => ?_⟩
      · intro b hb
        cases hb
      cases hj'
      rw [List.getElem?_eq_getElem hjv] at hb
      cases hb
      exact absurd (by simp [htv, hl, ha]) hc

/-- `keeps_expiry` returns. -/
theorem keeps_expiry_total (r : server.request.Request) :
    ∃ b, server.acknowledge.keeps_expiry r = ok b := by
  unfold server.acknowledge.keeps_expiry
  cases r.server_id <;> cases r.lease <;> simp

/-- The client's live lease of an address, kept to the second: the lease
`remaining` gives and its expiry. -/
theorem kept_core (s : server.Server M B O D Pl J) (hI : Inv inst s.config s) (j : Usize)
    (hj : j.val < s.bindings_len.val) (b : server.Binding)
    (hb : (viewB inst s)[j.val]? = some b) (hl : live b (nowOf s) = true) (t : U64)
    (htv : t.val = nowOf s) (lease : Duration)
    (hrem : server.receive.remaining t b.expires_s = ok lease) :
    LeaseCore s lease b.expires_s := by
  have hbrow : RowOk s.config (nowOf s) b := hI.rows b (mem_take_of _ _ _ _ hj hb)
  cases hexp : b.expires_s with
  | none =>
    rw [hexp] at hrem
    simp [server.receive.remaining] at hrem
    subst hrem
    exact ⟨trivial, rfl, rfl, fun _ h => (by cases h)⟩
  | some e =>
    have hlt := live_some b _ e hexp hl
    have hfit := hbrow.expiry e hexp
    obtain ⟨c, hcr, hcv⟩ := remaining_spec t e (by rw [htv]; exact hlt) (by rw [htv]; exact hfit)
    rw [hexp, hcr] at hrem
    simp only [ok.injEq] at hrem
    subst hrem
    rw [htv] at hcv
    refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
    · simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
      exact hlt
    · simp only [Option.map_some, durOf, Dhcp.relTo, Dhcp.durLe, decide_eq_true_eq]
      omega
    · intro t' ht'
      cases ht'
      exact hfit

/-- `new_lease`: the lease of the offer, else with authority the policy's
lease, from now; it needs one of them. -/
theorem new_lease_spec (s : server.Server M B O D Pl J) (hI : Inv inst s.config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (offer : Option server.Offer) (hoff : ∀ o, offer = some o → OfferOk s.config o)
    (auth : Bool) (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.Server.new_lease inst s r offer auth = ok (some (lease, exp))) :
    LeaseCore s lease exp ∧ (offer = none → auth = true) := by
  have hsf := sound_of inst s hI
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  unfold server.acknowledge.Server.new_lease at h
  cases offer with
  | some o =>
    have hok := hoff o rfl
    simp only at h
    rw [ht, bind_ok] at h
    obtain ⟨e, he, hev⟩ := deadline_s_spec t o.lease (by rw [htv]; exact now_bound inst s hI)
    rw [he, bind_ok] at h
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    exact ⟨fresh_core s _ t htv _ hev (leaseOk_of _ hok.leaseZero hok.leaseMax),
      fun h => by cases h⟩
  | none =>
    cases auth with
    | false =>
      simp at h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨d, hd, h⟩ := bind_eq_ok.1 h
      rw [ht, bind_ok] at h
      obtain ⟨e, he, hev⟩ := deadline_s_spec t d (by rw [htv]; exact now_bound inst s hI)
      rw [he, bind_ok] at h
      simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact ⟨fresh_core s _ t htv _ hev (policy_duration_spec s.config r.lease hsf.default
        hsf.maximum (req_lease_lt r m hr) _ hd), fun _ => rfl⟩

/-- `ack_lease`: the lease of the acknowledgement of `a` (RFC 2131 sections
3.3, 4.3.1 and 4.3.2), and what it keeps of the client's row. -/
theorem ack_lease_spec (laws : Laws inst) (s : server.Server M B O D Pl J) (hI : Inv inst s.config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (row : Option Usize) (hrow : ∀ j, row = some j → j.val < s.bindings_len.val)
    (offer : Option server.Offer) (hoff : ∀ o, offer = some o → OfferOk s.config o) (a : U32)
    (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.Server.ack_lease inst s r row offer a = ok (some (lease, exp))) :
    LeaseFacts inst s row a offer lease exp := by
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  obtain ⟨ab, hab, habiff⟩ := authority_spec s.config a
  obtain ⟨kb, hkb⟩ := keeps_expiry_total r
  obtain ⟨kv, hkv, hkv1, hkv2⟩ := live_binding_spec inst laws s hI row hrow a
  unfold server.acknowledge.Server.ack_lease at h
  rw [hab, bind_ok, hkb, bind_ok] at h
  -- the lease of a fresh start: no live lease of `a` was kept
  have hfresh : (ab = true ∨ kv = none) →
      server.acknowledge.Server.new_lease inst s r offer ab = ok (some (lease, exp)) →
      LeaseFacts inst s row a offer lease exp := by
    intro hk hn
    obtain ⟨hcore, hoffer⟩ := new_lease_spec inst s hI r m hr offer hoff ab lease exp hn
    refine ⟨hcore, fun hna j' b hj' hb hl ha => ?_, fun hna => ?_⟩
    · rcases hk with hk | hk
      · exact absurd (habiff.1 hk) hna
      · have := hkv2 j' b hj' hb hl ha
        rw [hk] at this
        cases this
    · cases offer with
      | none =>
        exact absurd (habiff.1 (hoffer rfl)) hna
      | some o => exact Or.inr ⟨o, rfl⟩
  -- the client's live lease of `a`, kept to the second
  have hkept : ∀ b1, kv = some b1 →
      (do
        let i ← server.receive.Server.now_s inst s
        let d ← server.receive.remaining i b1.expires_s
        ok (some (d, b1.expires_s)) : Result (Option (Duration × Option U64))) =
        ok (some (lease, exp)) → LeaseFacts inst s row a offer lease exp := by
    intro b1 hk1 hk
    obtain ⟨j1, hj1, hb1, hl1, ha1⟩ := hkv1 b1 hk1
    rw [ht, bind_ok] at hk
    obtain ⟨d, hd, hk⟩ := bind_eq_ok.1 hk
    simp only [ok.injEq, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨hk1, hk2⟩ := hk
    subst hk1 hk2
    refine ⟨kept_core inst s hI j1 (hrow j1 hj1) b1 hb1 hl1 t htv _ hd, fun _ j' b hj' hb hl ha => ?_,
      fun _ => Or.inl ⟨j1, b1, hj1, hb1, hl1, ha1⟩⟩
    have := hkv2 j' b hj' hb hl ha
    rw [hk1] at this
    cases this
    rfl
  have hthen : (do
        let kept ← server.acknowledge.Server.live_binding inst s row a
        match kept with
        | none => server.acknowledge.Server.new_lease inst s r offer ab
        | some b1 => do
          let i ← server.receive.Server.now_s inst s
          let d ← server.receive.remaining i b1.expires_s
          ok (some (d, b1.expires_s)) : Result (Option (Duration × Option U64))) =
        ok (some (lease, exp)) → LeaseFacts inst s row a offer lease exp := by
    intro h
    rw [hkv, bind_ok] at h
    cases kv with
    | none => exact hfresh (Or.inr rfl) h
    | some b1 => exact hkept b1 rfl h
  cases ab <;> cases kb <;> simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or,
    Bool.or_false, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] at h
  · exact hthen h
  · exact hthen h
  · exact hfresh (Or.inl rfl) h
  · exact hthen h

/-! ## The row a binding takes -/

theorem slot_spec (laws : Laws inst) (s : server.Server M B O D Pl J) (hI : Inv inst s.config s)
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

theorem params_of_spec (laws : Laws inst) (s : server.Server M B O D Pl J) (row : Option Usize)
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

theorem commit_spec (laws : Laws inst) (s : server.Server M B O D Pl J) (sl : Usize)
    (nb : server.Binding) (s1 : server.Server M B O D Pl J)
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
  obtain ⟨x, hx, h⟩ := bind_eq_ok.1 h
  -- the row's old marks are taken off its place: only the places change
  have hpre : ∃ p, x = (s.now_ms, s.bindings_len, s.offers_len, s.declined_len,
      s.declined_outside_max, s.heads, s.config.pools, s.config.values,
      s.config.explicit, s.config.clients, s.config.classes,
      s.config.subnets, s.config.recognized, s.config.host,
      s.config.default_lease, s.config.maximum_lease,
      s.config.lease_requests, s.config.offer_hold_ms,
      s.config.decline_probation_s, s.config.unicast,
      s.config.boot_server, s.config.server_name, s.config.boot_file,
      s.config.client_id_bytes_max, s.config.vendor_items,
      s.config.hardware_clients_max, { s.arenas with places := p }) := by
    split at hx
    · obtain ⟨s2, h2, hx⟩ := bind_eq_ok.1 hx
      obtain ⟨s3, h3, hx⟩ := bind_eq_ok.1 hx
      obtain ⟨p, rfl⟩ := (unmark_live_frame inst s s2 sl h2).trans
        (unmark_recorded_frame inst s2 s3 sl h3)
      simp only [ok.injEq] at hx
      exact ⟨p, hx.symm⟩
    · simp only [ok.injEq] at hx
      exact ⟨s.arenas.places, hx.symm⟩
  obtain ⟨p, rfl⟩ := hpre
  obtain ⟨⟨s8, back'⟩, hm, h⟩ := bind_eq_ok.1 h
  have hm' : (ok (sb, back) : Result (Slice server.Binding × (Slice server.Binding → B))) =
      ok (s8, back') := hmut.symm.trans hm
  simp only [ok.injEq, Prod.mk.injEq] at hm'
  obtain ⟨rfl, rfl⟩ := hm'
  obtain ⟨y, hy, h⟩ := bind_eq_ok.1 h
  have hsl : sl.val < sb.val.length := by
    refine Classical.byContradiction fun hc => ?_
    unfold Slice.update at hy
    rw [List.getElem?_eq_none (by omega)] at hy
    simp at hy
  obtain ⟨y', hy', hyv⟩ := Library.ok_of_spec (Slice.update_spec sb sl nb hsl)
  rw [hy', ok.injEq] at hy
  subst hy hyv
  obtain ⟨i10, hi10, h⟩ := bind_eq_ok.1 h
  obtain ⟨p', rfl⟩ := mark_binding_frame inst _ s1 nb h
  have hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      (back (Slice.set sb sl nb)) = sb.val.set sl.val nb := by
    rw [view_of _ _ _ (hback _ (Slice.set_length sb sl nb)), Slice.set_val_eq]
  by_cases he : sl = s.bindings_len
  · rw [ite_eq_left he] at hi10
    obtain ⟨i, hi, hiv⟩ := succ_of s.bindings_len (Slice.len sb)
      ((UScalar.lt_equiv _ _).1 (by
        rw [← he]
        exact (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hsl)))
    rw [hi, ok.injEq] at hi10
    subst hi10
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [viewB, hv]; exact hsl, ?_, ?_⟩
    · show viewOf _ (back (Slice.set sb sl nb)) = _
      rw [hview]
      simp only [viewB, hv]
    · simp only [he, ↓reduceIte]
      exact hiv
  · rw [ite_eq_right he, ok.injEq] at hi10
    subst hi10
    have hne : sl.val ≠ s.bindings_len.val := fun h' => he ((UScalar.eq_equiv _ _).2 h')
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [viewB, hv]; exact hsl, ?_, ?_⟩
    · show viewOf _ (back (Slice.set sb sl nb)) = _
      rw [hview]
      simp only [viewB, hv]
    · simp [hne]

theorem forget_offer_spec (laws : Laws inst) (s : server.Server M B O D Pl J)
    (holen0 : s.offers_len.val ≤ (viewO inst s).length) (key : server.Key) (s1 : server.Server M B O D Pl J)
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
  obtain ⟨s0, h0, h⟩ := bind_eq_ok.1 h
  -- the held offers' places are unmarked: only the places change
  obtain ⟨p, rfl⟩ := unmark_key_offers_frame inst s s0 key h0
  dsimp only at h
  rw [hmut, bind_ok] at h
  obtain ⟨⟨kept, so'⟩, hd, h⟩ := bind_eq_ok.1 h
  have h' : (ok { s with
        offers_len := kept, arenas := { s.arenas with places := p, offers := back so' } } :
      Result (server.Server M B O D Pl J)) = ok s1 := h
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

theorem may_ack_reboot (s : server.Server M B O D Pl J) (pool : Usize) (key : server.Key)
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

theorem should_nak_reboot (s : server.Server M B O D Pl J) (pool : Usize) (key : server.Key)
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
