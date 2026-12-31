import DhcpEngine.Lemmas.Server.Request.A
import DhcpEngine.Lemmas.Server.Places.Commit
import DhcpEngine.Effect.Server.Receive.Remaining
import DhcpEngine.Effect.Server.Receive.ParamsOf
import DhcpEngine.Effect.Server.Receive.RequestKind
import DhcpEngine.Effect.Server.Acknowledge.LiveBinding
import DhcpEngine.Effect.Server.Acknowledge.KeepsExpiry
import DhcpEngine.Effect.Server.Acknowledge.ForgetOffer
import DhcpEngine.Effect.Server.Acknowledge.Slot
import DhcpEngine.Effect.Server.Acknowledge.NewLease
import DhcpEngine.Effect.Server.Acknowledge.AckLease
import DhcpEngine.Effect.Server.Acknowledge.Commit
import DhcpEngine.Effect.Server.Acknowledge.MayAcknowledge
import DhcpEngine.Effect.Server.Acknowledge.ShouldNak

/-! # The DHCPREQUEST path: the lease, the row, the commit

Spec lemmas for the methods `Server::acknowledge` calls after its tests
(`crates/engines/dhcp/src/server/acknowledge.rs`): `ack_lease` (the lease and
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
open DhcpServerReplyCfg (LeaseOk)
open DhcpAddress (num)

namespace DhcpServerRequestB

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

theorem now_bound (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (hI : Inv inst config s) : nowOf s ≤ 2 ^ 62 := by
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
structure LeaseCore (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (lease : Duration)
    (exp : Option U64) : Prop where
  fine : LeaseOk lease
  unexpired : Dhcp.ltT (some (nowOf s)) (exp.map (·.val)) = true
  sent : Dhcp.durLe (durOf lease) (Dhcp.relTo (nowOf s) (exp.map (·.val))) = true
  fits : ∀ t, exp = some t → t.val < nowOf s + 4294967295

/-- What the lease and expiry of an acknowledgement of `a` meet, with the
client's row `row` and the offer `offer` it answers: without authority for
`a`, the client's live lease of `a` keeps its expiry, and the lease is
that of a live lease of `a` the client holds or of the offer. -/
structure LeaseFacts (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (row : Option Usize) (a : U32)
    (offer : Option server.Offer) (lease : Duration) (exp : Option U64) : Prop
    extends LeaseCore s lease exp where
  keep : ¬ (specCfg config).authority (ip a) → ∀ j b, row = some j →
    (viewB inst s)[j.val]? = some b → live b (nowOf s) = true → num b.address = a →
    exp = b.expires_s
  held : ¬ (specCfg config).authority (ip a) →
    (∃ j b, row = some j ∧ (viewB inst s)[j.val]? = some b ∧ live b (nowOf s) = true ∧
      num b.address = a) ∨ ∃ o, offer = some o

/-- A lease taken from now (`deadline_s`): what the acknowledgement's lease
and expiry meet. -/
theorem fresh_core (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (lease : Duration) (t : U64)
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

/-- `live_binding`: the client's row when it is a live lease of `a`. -/
theorem live_binding_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (hI : Inv inst config s) (row : Option Usize)
    (hrow : ∀ j, row = some j → j.val < s.bindings_len.val) (a : U32) :
    ∃ k, server.acknowledge.State.live_binding inst s row a = ok k ∧
      (∀ b, k = some b → ∃ j, row = some j ∧ (viewB inst s)[j.val]? = some b ∧
        live b (nowOf s) = true ∧ num b.address = a) ∧
      (∀ j b, row = some j → (viewB inst s)[j.val]? = some b → live b (nowOf s) = true →
        num b.address = a → k = some b) := by
  cases row with
  | none =>
    refine ⟨none, DhcpServerAck.live_binding_none inst s a, ?_, ?_⟩
    · intro b hb
      cases hb
    · intro j b hj
      cases hj
  | some j =>
    have hjv : j.val < (viewB inst s).length := lt_of_lt_of_le (hrow j rfl) hI.blen
    obtain ⟨t, ht, htv⟩ := now_s_spec inst s
    rw [DhcpServerAck.live_binding_some inst s j a _ _ _
      (row_spec inst laws s j _ (List.getElem?_eq_getElem hjv)) ht (active_spec _ _)]
    by_cases hc : live (viewB inst s)[j.val] t.val = true ∧ num (viewB inst s)[j.val].address = a
    · simp only [hc, and_self, ↓reduceIte]
      refine ⟨some _, rfl, fun b hb => ?_, fun j' b hj' hb _ _ => ?_⟩
      · cases hb
        exact ⟨j, rfl, List.getElem?_eq_getElem hjv, ⟨by rw [← htv]; exact hc.1, hc.2⟩⟩
      · cases hj'
        rw [List.getElem?_eq_getElem hjv] at hb
        cases hb
        rfl
    · simp only [hc, ↓reduceIte]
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
  exact ⟨_, DhcpServerAck.keeps_expiry_eq r⟩

/-- The client's live lease of an address, kept to the second: the lease
`remaining` gives and its expiry. -/
theorem kept_core (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (hI : Inv inst config s) (j : Usize)
    (hj : j.val < s.bindings_len.val) (b : server.Binding)
    (hb : (viewB inst s)[j.val]? = some b) (hl : live b (nowOf s) = true) (t : U64)
    (htv : t.val = nowOf s) (lease : Duration)
    (hrem : server.receive.remaining t b.expires_s = ok lease) :
    LeaseCore s lease b.expires_s := by
  have hbrow : RowOk config (nowOf s) b := hI.rows b (mem_take_of _ _ _ _ hj hb)
  cases hexp : b.expires_s with
  | none =>
    rw [hexp] at hrem
    cases (DhcpServerRecv.remaining_effect t none lease).1 hrem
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
theorem new_lease_spec (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (hI : Inv inst config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (offer : Option server.Offer) (hoff : ∀ o, offer = some o → OfferOk config o)
    (auth : Bool) (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.State.new_lease inst s config r offer auth = ok (some (lease, exp))) :
    LeaseCore s lease exp ∧ (offer = none → auth = true) := by
  have hsf := hI.sound
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  cases (DhcpServerAck.new_lease_effect inst s config r offer auth _).1 h with
  | @offered o _ t1 e1 ht1 he1 =>
    rw [ht] at ht1
    cases DhcpServerEffect.ok_inj ht1
    have hok := hoff o rfl
    obtain ⟨e, he, hev⟩ := deadline_s_spec t (leaseOf o.lease_s)
      (by rw [htv]; exact now_bound inst s config hI)
    rw [he] at he1
    cases DhcpServerEffect.ok_inj he1
    exact ⟨fresh_core s _ t htv _ hev hok.lease,
      fun h => by cases h⟩
  | @policy lease t1 e1 hd ht1 he1 =>
    rw [ht] at ht1
    cases DhcpServerEffect.ok_inj ht1
    obtain ⟨e, he, hev⟩ := deadline_s_spec t lease (by rw [htv]; exact now_bound inst s config hI)
    rw [he] at he1
    cases DhcpServerEffect.ok_inj he1
    exact ⟨fresh_core s _ t htv _ hev (policy_duration_spec config r.lease
      hsf.rules.defaultLease hsf.rules.maximumLease (req_lease_lt r m hr) _ hd), fun _ => rfl⟩

/-- `ack_lease`: the lease of the acknowledgement of `a` (RFC 2131 sections
3.3, 4.3.1 and 4.3.2), and what it keeps of the client's row. -/
theorem ack_lease_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (hI : Inv inst config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (row : Option Usize) (hrow : ∀ j, row = some j → j.val < s.bindings_len.val)
    (offer : Option server.Offer) (hoff : ∀ o, offer = some o → OfferOk config o) (a : U32)
    (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.State.ack_lease inst s config r row offer a = ok (some (lease, exp))) :
    LeaseFacts inst s config row a offer lease exp := by
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  obtain ⟨ab, hab, habiff⟩ := authority_spec config a
  obtain ⟨kv, hkv, hkv1, hkv2⟩ := live_binding_spec inst laws s config hI row hrow a
  -- the lease of a fresh start: no live lease of `a` was kept
  have hfresh : (ab = true ∨ kv = none) →
      server.acknowledge.State.new_lease inst s config r offer ab = ok (some (lease, exp)) →
      LeaseFacts inst s config row a offer lease exp := by
    intro hk hn
    obtain ⟨hcore, hoffer⟩ := new_lease_spec inst s config hI r m hr offer hoff ab lease exp hn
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
  cases (DhcpServerAck.ack_lease_effect inst s config r row offer a _).1 h with
  | @kept _ _ b1 t1 d _ _ _ hlive ht1 hd =>
    -- the client's live lease of `a`, kept to the second
    rw [ht] at ht1
    cases DhcpServerEffect.ok_inj ht1
    rw [hkv] at hlive
    have hk1 := DhcpServerEffect.ok_inj hlive
    obtain ⟨j1, hj1, hb1, ⟨hl1, ha1⟩⟩ := hkv1 b1 hk1
    refine ⟨kept_core inst s config hI j1 (hrow j1 hj1) b1 hb1 hl1 t htv _ hd,
      fun _ j' b hj' hb hl ha => ?_, fun _ => Or.inl ⟨j1, b1, hj1, ⟨hb1, hl1, ha1⟩⟩⟩
    have := hkv2 j' b hj' hb hl ha
    rw [hk1] at this
    cases this
    rfl
  | @unkept _ _ _ ha _ _ hlive hn =>
    rw [hab] at ha
    cases DhcpServerEffect.ok_inj ha
    rw [hkv] at hlive
    exact hfresh (Or.inr (DhcpServerEffect.ok_inj hlive)) hn
  | @fresh _ keep _ ha _ hc hn =>
    rw [hab] at ha
    cases DhcpServerEffect.ok_inj ha
    exact hfresh (Or.inl (by revert hc; cases keep <;> cases ab <;> simp)) hn

/-! ## The row a binding takes -/

theorem slot_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (hI : Inv inst config s)
    (row : Option Usize) (sl : Usize)
    (h : server.acknowledge.State.slot inst s row = ok (some sl)) :
    (∀ j, row = some j → sl = j) ∧
    (row = none → (sl.val = s.bindings_len.val ∧ s.bindings_len.val < (viewB inst s).length) ∨
      (sl.val < s.bindings_len.val ∧ ∃ b, (viewB inst s)[sl.val]? = some b ∧
        live b (nowOf s) = false)) := by
  cases row with
  | some j =>
    rw [DhcpServerAck.slot_own] at h
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨fun j hj => (by cases hj; rfl), fun h => by cases h⟩
  | none =>
    refine ⟨fun j hj => (by cases hj), fun _ => ?_⟩
    obtain ⟨sb, hsb, hv⟩ := bindings_ref inst laws s
    by_cases hlt : s.bindings_len < Slice.len sb
    · rw [DhcpServerAck.slot_next inst s sb hsb hlt] at h
      simp only [ok.injEq, Option.some.injEq] at h
      subst h
      left
      refine ⟨rfl, ?_⟩
      have := (UScalar.lt_equiv _ _).1 hlt
      rw [len_eq, hv] at this
      exact this
    · obtain ⟨t, ht, htv⟩ := now_s_spec inst s
      rw [DhcpServerAck.slot_inactive inst s sb t hsb hlt ht] at h
      obtain ⟨r, hr, hfound⟩ := inactive_row_spec sb s.bindings_len t (by rw [hv]; exact hI.blen)
      rw [hr] at h
      simp only [ok.injEq] at h
      subst h
      right
      obtain ⟨_, hsl, b, ⟨hb, hpb⟩⟩ := hfound.hit sl rfl
      rw [hv] at hb
      refine ⟨hsl, b, hb, ?_⟩
      rw [← htv]
      simpa using hpb

theorem params_of_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (row : Option Usize)
    (hrow : ∀ j, row = some j → j.val < (viewB inst s).length) :
    ∃ prm, server.receive.State.params_of inst s row = ok prm ∧
      (row = none → prm = server.Params.EMPTY) ∧
      (∀ j, row = some j → ∃ b, (viewB inst s)[j.val]? = some b ∧ prm = b.params) := by
  have eff := DhcpServerRecv.params_of_effect inst s row
  cases row with
  | none => exact ⟨_, (eff _).2 .empty, fun _ => rfl, fun j h => by cases h⟩
  | some j =>
    have hj := hrow j rfl
    refine ⟨_, (eff _).2 (.row (row_spec inst laws s j _ (List.getElem?_eq_getElem hj))),
      fun h => (by cases h), fun j' hj' => ?_⟩
    cases hj'
    exact ⟨_, List.getElem?_eq_getElem hj, rfl⟩

/-! ## Writing the tables -/

/-- Postconditions of `Server::commit`: unchanged fields, updated binding row,
updated binding count, and preserved places invariants. -/
structure CommitSpec (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (sl : Usize)
    (nb : server.Binding) (s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  now_ms : s1.now_ms = s.now_ms
  offers_len : s1.offers_len = s.offers_len
  declined_len : s1.declined_len = s.declined_len
  offers : s1.offers = s.offers
  declined : s1.declined = s.declined
  joined : s1.joined = s.joined
  outside_max : s1.declined_outside_max = s.declined_outside_max
  heads : s1.heads = s.heads
  slot_lt : sl.val < (viewB inst s).length
  view_eq : viewB inst s1 = (viewB inst s).set sl.val nb
  bindings_len : s1.bindings_len.val =
    (if sl.val = s.bindings_len.val then s.bindings_len.val + 1 else s.bindings_len.val)
  places_geom : PlacesGeom inst s1 config
  places_counts : PlacesCounts inst s1 config

theorem commit_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (hI : Inv inst config s)
    (sl : Usize) (hsl : sl.val ≤ s.bindings_len.val) (hslb : sl.val < (viewB inst s).length)
    (nb : server.Binding) (s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.acknowledge.State.commit inst s config sl nb = ok s1) :
    CommitSpec inst s config sl nb s1 := by
  obtain ⟨sb, back, href, ⟨hmut, hback⟩⟩ := laws.bindings s.bindings
  have hv := view_of _ _ _ href
  have hblen : s.bindings_len.val ≤ sb.val.length := by rw [← hv]; exact hI.blen
  have hsls : sl.val < sb.val.length := by simp only [viewB, hv] at hslb; exact hslb
  obtain ⟨p', newLen, hnewLen, hcom, hpg', hpc'⟩ :=
    DhcpServerPlacesCommit.commit_places_inv inst laws s config sl nb sb back href hmut hback hblen
        hsl
      hsls hI.placesGeom hI.placesCounts
  rw [hcom] at h
  cases DhcpServerEffect.ok_inj h
  have hview : viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back (sb.set sl nb)) =
      sb.val.set sl.val nb := by
    rw [view_of _ _ _ (hback _ (Slice.set_length sb sl nb)), Slice.set_val_eq]
  refine {
    now_ms := rfl, offers_len := rfl, declined_len := rfl,
    offers := rfl, declined := rfl, joined := rfl, outside_max := rfl, heads := rfl,
    slot_lt := hslb,
    view_eq := by show viewOf _ (back (sb.set sl nb)) = _; rw [hview]; simp only [viewB, hv],
    bindings_len := hnewLen,
    places_geom := hpg',
    places_counts := hpc'
  }

/-- Postconditions of `Server::forget_offer`: unchanged fields, offer-length
bound, filtered held offers, and preserved places invariants. -/
structure ForgetOfferSpec (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (key : server.Key)
    (s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  now_ms : s1.now_ms = s.now_ms
  bindings_len : s1.bindings_len = s.bindings_len
  declined_len : s1.declined_len = s.declined_len
  bindings : s1.bindings = s.bindings
  declined : s1.declined = s.declined
  joined : s1.joined = s.joined
  outside_max : s1.declined_outside_max = s.declined_outside_max
  heads : s1.heads = s.heads
  offers_len_le : s1.offers_len.val ≤ (viewO inst s1).length
  offers_eq : offersOf inst s1 = (offersOf inst s).filter (keepOffer key)
  places_geom : PlacesGeom inst s1 config
  places_counts : PlacesCounts inst s1 config

theorem forget_offer_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config)
    (holen0 : s.offers_len.val ≤ (viewO inst s).length)
    (hkeys : ∀ o ∈ offersOf inst s, o.key.length.val ≤ 255)
    (hpg : PlacesGeom inst s config) (hpc : PlacesCounts inst s config)
    (key : server.Key) (hk : key.length.val ≤ 255)
        (s1 : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (h : server.acknowledge.State.forget_offer inst s config key = ok s1) :
    ForgetOfferSpec inst s config key s1 := by
  obtain ⟨p', hu, hpg', hpc'⟩ :=
    DhcpServerPlacesInv.unmark_key_offers_inv inst laws s config key holen0 hkeys hk hpg hpc
  obtain ⟨so, back, href, ⟨hmut, hback⟩⟩ := laws.offers s.offers
  have hv := view_of _ _ _ href
  cases (DhcpServerAck.forget_offer_effect inst s config key s1).1 h with
  | @mk s0 so0 back0 kept so' hu0 hmut0 hd =>
    rw [hu] at hu0
    cases DhcpServerEffect.ok_inj hu0
    rw [hmut] at hmut0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hmut0)
    have hlen : s.offers_len.val ≤ so.val.length := by rw [← hv]; exact holen0
    obtain ⟨hl', hkl, ht⟩ := drop_key_offers_spec so s.offers_len key hlen kept so' hd
    have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back so') = so'.val :=
      view_of _ _ _ (hback so' hl')
    refine {
      now_ms := rfl, bindings_len := rfl, declined_len := rfl,
      bindings := rfl, declined := rfl, joined := rfl, outside_max := rfl, heads := rfl,
      offers_len_le := ?_, offers_eq := ?_,
      places_geom := ⟨hpg'.sum, hpg'.len, hpg'.links⟩,
      places_counts := ⟨hpc'.recorded, hpc'.live⟩
    }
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
  cases (DhcpServerRecv.request_kind_effect r _).1 h with
  | selecting hs hq hc => exact ⟨hs, hq, hc⟩
  | rebooting hs hq hc => exact ⟨hs, hq, hc⟩
  | extending hs hq hc => exact ⟨hs, hq, hc, rfl⟩

/-! ## INIT-REBOOT -/

theorem may_ack_reboot (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (pool : Usize) (key : server.Key)
    (a : U32) (_hp : pool.val < config.pools.val.length)
    (h : server.acknowledge.State.may_acknowledge inst s config pool key (.Rebooting a) = ok true) :
    ∃ j, server.receive.State.binding_of inst s pool key = ok (some j) := by
  suffices ∀ res, DhcpServerAck.MayAckRun inst s config pool key (.Rebooting a) res → res = true →
      ∃ j, server.receive.State.binding_of inst s pool key = ok (some j) from
    this _ ((DhcpServerAck.may_acknowledge_effect inst s config pool key _ _).1 h) rfl
  intro res hr hres
  cases hr with
  | reboot_off => cases hres
  | reboot_no_row => cases hres
  | reboot_row _ _ hrow _ _ => exact ⟨_, hrow⟩

theorem should_nak_reboot (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (pool : Usize) (key : server.Key)
    (a : U32) (hp : pool.val < config.pools.val.length)
    (h : server.acknowledge.State.should_nak inst s config pool key (.Rebooting a) = ok true) :
    ¬ ((a &&& config.pools.val[pool.val].mask) = config.pools.val[pool.val].network) ∨
      ∃ j, server.receive.State.binding_of inst s pool key = ok (some j) := by
  suffices ∀ res, DhcpServerAck.ShouldNakRun inst s config pool key (.Rebooting a) res → res = true
      →
      ¬ ((a &&& config.pools.val[pool.val].mask) = config.pools.val[pool.val].network) ∨
        ∃ j, server.receive.State.binding_of inst s pool key = ok (some j) from
    this _ ((DhcpServerAck.should_nak_effect inst s config pool key _ _).1 h) rfl
  intro res hr hres
  cases hr with
  | reboot_off hpool hon =>
    left
    rw [index_of config.pools pool _ (List.getElem?_eq_getElem hp)] at hpool
    cases DhcpServerEffect.ok_inj hpool
    rw [on_pool_spec] at hon
    simpa using DhcpServerEffect.ok_inj hon
  | reboot_no_row => cases hres
  | reboot_row _ _ hrow _ => exact Or.inr ⟨_, hrow⟩

end DhcpServerRequestB
