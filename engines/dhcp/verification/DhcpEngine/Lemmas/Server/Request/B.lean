import DhcpEngine.Lemmas.Server.Request.A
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
structure LeaseCore (s : server.Server M B O D J) (lease : Duration) (exp : Option U64) : Prop where
  fine : LeaseOk lease
  unexpired : Dhcp.ltT (some (nowOf s)) (exp.map (·.val)) = true
  sent : Dhcp.durLe (durOf lease) (Dhcp.relTo (nowOf s) (exp.map (·.val))) = true
  fits : ∀ t, exp = some t → t.val < nowOf s + 4294967295

/-- What the lease and expiry of an acknowledgement of `a` meet, with the
client's row `row` and the offer `offer` it answers: without authority for
`a`, the client's live lease of `a` keeps its expiry, and the lease is
that of a live lease of `a` the client holds or of the offer. -/
structure LeaseFacts (s : server.Server M B O D J) (row : Option Usize) (a : U32)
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
theorem fresh_core (s : server.Server M B O D J) (lease : Duration) (t : U64)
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
theorem live_binding_spec (laws : Laws inst) (s : server.Server M B O D J)
    (hI : Inv inst s.config s) (row : Option Usize)
    (hrow : ∀ j, row = some j → j.val < s.bindings_len.val) (a : U32) :
    ∃ k, server.acknowledge.Server.live_binding inst s row a = ok k ∧
      (∀ b, k = some b → ∃ j, row = some j ∧ (viewB inst s)[j.val]? = some b ∧
        live b (nowOf s) = true ∧ b.address = a) ∧
      (∀ j b, row = some j → (viewB inst s)[j.val]? = some b → live b (nowOf s) = true →
        b.address = a → k = some b) := by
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
    by_cases hc : live (viewB inst s)[j.val] t.val = true ∧ (viewB inst s)[j.val].address = a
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
theorem kept_core (s : server.Server M B O D J) (hI : Inv inst s.config s) (j : Usize)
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
theorem new_lease_spec (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (offer : Option server.Offer) (hoff : ∀ o, offer = some o → OfferOk s.config o)
    (auth : Bool) (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.Server.new_lease inst s r offer auth = ok (some (lease, exp))) :
    LeaseCore s lease exp ∧ (offer = none → auth = true) := by
  have hsf := sound_of inst s hI
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  cases (DhcpServerAck.new_lease_effect inst s r offer auth _).1 h with
  | @offered o _ t1 e1 ht1 he1 =>
    rw [ht] at ht1
    cases DhcpServerEffect.ok_inj ht1
    have hok := hoff o rfl
    obtain ⟨e, he, hev⟩ := deadline_s_spec t o.lease (by rw [htv]; exact now_bound inst s hI)
    rw [he] at he1
    cases DhcpServerEffect.ok_inj he1
    exact ⟨fresh_core s _ t htv _ hev (leaseOk_of _ hok.leaseZero hok.leaseMax),
      fun h => by cases h⟩
  | @policy lease t1 e1 hd ht1 he1 =>
    rw [ht] at ht1
    cases DhcpServerEffect.ok_inj ht1
    obtain ⟨e, he, hev⟩ := deadline_s_spec t lease (by rw [htv]; exact now_bound inst s hI)
    rw [he] at he1
    cases DhcpServerEffect.ok_inj he1
    exact ⟨fresh_core s _ t htv _ hev (policy_duration_spec s.config r.lease hsf.default
      hsf.maximum (req_lease_lt r m hr) _ hd), fun _ => rfl⟩

/-- `ack_lease`: the lease of the acknowledgement of `a` (RFC 2131 sections
3.3, 4.3.1 and 4.3.2), and what it keeps of the client's row. -/
theorem ack_lease_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (r : server.request.Request) (m : Dhcp.Message) {j : List U8} (hr : ReqOf r m j)
    (row : Option Usize) (hrow : ∀ j, row = some j → j.val < s.bindings_len.val)
    (offer : Option server.Offer) (hoff : ∀ o, offer = some o → OfferOk s.config o) (a : U32)
    (lease : Duration) (exp : Option U64)
    (h : server.acknowledge.Server.ack_lease inst s r row offer a = ok (some (lease, exp))) :
    LeaseFacts inst s row a offer lease exp := by
  obtain ⟨t, ht, htv⟩ := now_s_spec inst s
  obtain ⟨ab, hab, habiff⟩ := authority_spec s.config a
  obtain ⟨kv, hkv, hkv1, hkv2⟩ := live_binding_spec inst laws s hI row hrow a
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
  cases (DhcpServerAck.ack_lease_effect inst s r row offer a _).1 h with
  | @kept _ _ b1 t1 d _ _ _ hlive ht1 hd =>
    -- the client's live lease of `a`, kept to the second
    rw [ht] at ht1
    cases DhcpServerEffect.ok_inj ht1
    rw [hkv] at hlive
    have hk1 := DhcpServerEffect.ok_inj hlive
    obtain ⟨j1, hj1, hb1, ⟨hl1, ha1⟩⟩ := hkv1 b1 hk1
    refine ⟨kept_core inst s hI j1 (hrow j1 hj1) b1 hb1 hl1 t htv _ hd,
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

theorem slot_spec (laws : Laws inst) (s : server.Server M B O D J) (hI : Inv inst s.config s)
    (row : Option Usize) (sl : Usize)
    (h : server.acknowledge.Server.slot inst s row = ok (some sl)) :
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

/-- Postconditions of `Server::commit`: unchanged fields, updated binding row,
and updated binding count. -/
structure CommitSpec (s : server.Server M B O D J) (sl : Usize)
    (nb : server.Binding) (s1 : server.Server M B O D J) : Prop where
  now_ms : s1.now_ms = s.now_ms
  config : s1.config = s.config
  offers_len : s1.offers_len = s.offers_len
  declined_len : s1.declined_len = s.declined_len
  offers : s1.arenas.offers = s.arenas.offers
  declined : s1.arenas.declined = s.arenas.declined
  joined : s1.arenas.joined = s.arenas.joined
  outside_max : s1.declined_outside_max = s.declined_outside_max
  slot_lt : sl.val < (viewB inst s).length
  view_eq : viewB inst s1 = (viewB inst s).set sl.val nb
  bindings_len : s1.bindings_len.val =
    (if sl.val = s.bindings_len.val then s.bindings_len.val + 1 else s.bindings_len.val)

theorem commit_spec (laws : Laws inst) (s : server.Server M B O D J) (sl : Usize)
    (nb : server.Binding) (s1 : server.Server M B O D J)
    (h : server.acknowledge.Server.commit inst s sl nb = ok s1) :
    CommitSpec inst s sl nb s1 := by
  obtain ⟨sb, back, href, ⟨hmut, hback⟩⟩ := laws.bindings s.arenas.bindings
  have hv := view_of _ _ _ href
  -- the row written, from the answers of `as_mut` and `index_mut_usize`
  have hrow : ∀ (sb' : Slice server.Binding) (back' : Slice server.Binding → B)
      (x : server.Binding) (put : server.Binding → Slice server.Binding),
      inst.coreconvertAsMutSelf_BindingsSliceBindingInst.as_mut s.arenas.bindings =
        ok (sb', back') →
      Slice.index_mut_usize sb' sl = ok (x, put) →
      sl.val < sb.val.length ∧
        viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst (back' (put nb)) =
          sb.val.set sl.val nb := by
    intro sb' back' x put hv' hi
    rw [hmut] at hv'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hv')
    unfold Slice.index_mut_usize at hi
    obtain ⟨y, hy, hi⟩ := bind_eq_ok.1 hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj (DhcpServerEffect.ok_inj hi)
    have hsl : sl.val < sb.val.length := by
      unfold Slice.index_usize at hy
      cases hg : sb[sl]? with
      | none =>
        rw [hg] at hy
        simp at hy
      | some _ =>
        rw [Slice.getElem?_Usize_eq] at hg
        exact (List.getElem?_eq_some_iff.1 hg).1
    exact ⟨hsl, by rw [view_of _ _ _ (hback _ (Slice.set_length sb sl nb)), Slice.set_val_eq]⟩
  cases (DhcpServerAck.commit_effect inst s sl nb s1).1 h with
  | @grow sb' back' x put n hv' hi he hn =>
    obtain ⟨hsl, hview⟩ := hrow sb' back' x put hv' hi
    obtain ⟨i, hi', hiv⟩ := succ_of s.bindings_len (Slice.len sb)
      ((UScalar.lt_equiv _ _).1 (by
        rw [← he]
        exact (UScalar.lt_equiv _ _).2 (by rw [len_eq]; exact hsl)))
    rw [hi'] at hn
    cases DhcpServerEffect.ok_inj hn
    refine {
      now_ms := rfl, config := rfl, offers_len := rfl, declined_len := rfl,
      offers := rfl, declined := rfl, joined := rfl, outside_max := rfl,
      slot_lt := by simp only [viewB, hv]; exact hsl,
      view_eq := ?_, bindings_len := ?_
    }
    · show viewOf _ (back' (put nb)) = _
      rw [hview]
      simp only [viewB, hv]
    · simp only [he, ↓reduceIte]
      exact hiv
  | @overwrite sb' back' x put hv' hi he =>
    obtain ⟨hsl, hview⟩ := hrow sb' back' x put hv' hi
    have hne : sl.val ≠ s.bindings_len.val := fun h' => he ((UScalar.eq_equiv _ _).2 h')
    refine {
      now_ms := rfl, config := rfl, offers_len := rfl, declined_len := rfl,
      offers := rfl, declined := rfl, joined := rfl, outside_max := rfl,
      slot_lt := by simp only [viewB, hv]; exact hsl,
      view_eq := ?_, bindings_len := ?_
    }
    · show viewOf _ (back' (put nb)) = _
      rw [hview]
      simp only [viewB, hv]
    · simp [hne]

/-- Postconditions of `Server::forget_offer`: unchanged fields, offer-length
bound, and filtered held offers. -/
structure ForgetOfferSpec (s : server.Server M B O D J) (key : server.Key)
    (s1 : server.Server M B O D J) : Prop where
  now_ms : s1.now_ms = s.now_ms
  config : s1.config = s.config
  bindings_len : s1.bindings_len = s.bindings_len
  declined_len : s1.declined_len = s.declined_len
  bindings : s1.arenas.bindings = s.arenas.bindings
  declined : s1.arenas.declined = s.arenas.declined
  joined : s1.arenas.joined = s.arenas.joined
  outside_max : s1.declined_outside_max = s.declined_outside_max
  offers_len_le : s1.offers_len.val ≤ (viewO inst s1).length
  offers_eq : offersOf inst s1 = (offersOf inst s).filter (keepOffer key)

theorem forget_offer_spec (laws : Laws inst) (s : server.Server M B O D J)
    (holen0 : s.offers_len.val ≤ (viewO inst s).length) (key : server.Key) (s1 : server.Server M B O D J)
    (h : server.acknowledge.Server.forget_offer inst s key = ok s1) :
    ForgetOfferSpec inst s key s1 := by
  obtain ⟨so, back, href, ⟨hmut, hback⟩⟩ := laws.offers s.arenas.offers
  have hv := view_of _ _ _ href
  obtain ⟨kept, so', hd, h'⟩ := DhcpServerAck.forget_offer_run inst s key so back s1 hmut h
  subst h'
  have hlen : s.offers_len.val ≤ so.val.length := by rw [← hv]; exact holen0
  obtain ⟨hl', hk, ht⟩ := drop_key_offers_spec so s.offers_len key hlen kept so' hd
  have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst (back so') = so'.val :=
    view_of _ _ _ (hback so' hl')
  refine {
    now_ms := rfl, config := rfl, bindings_len := rfl, declined_len := rfl,
    bindings := rfl, declined := rfl, joined := rfl, outside_max := rfl,
    offers_len_le := ?_, offers_eq := ?_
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
    (a : U32) (_hp : pool.val < s.config.pools.val.length)
    (xid : U32)
    (h : server.acknowledge.Server.may_acknowledge inst s pool key (.Rebooting a) xid = ok true) :
    ∃ j, server.receive.Server.binding_of inst s pool key = ok (some j) := by
  suffices ∀ res, DhcpServerAck.MayAckRun inst s pool key xid (.Rebooting a) res → res = true →
      ∃ j, server.receive.Server.binding_of inst s pool key = ok (some j) from
    this _ ((DhcpServerAck.may_acknowledge_effect inst s pool key _ xid _).1 h) rfl
  intro res hr hres
  cases hr with
  | reboot_off => cases hres
  | reboot_no_row => cases hres
  | reboot_row _ _ hrow _ _ => exact ⟨_, hrow⟩

theorem should_nak_reboot (s : server.Server M B O D J) (pool : Usize) (key : server.Key)
    (a : U32) (hp : pool.val < s.config.pools.val.length)
    (h : server.acknowledge.Server.should_nak inst s pool key (.Rebooting a) = ok true) :
    ¬ ((a &&& s.config.pools.val[pool.val].mask) = s.config.pools.val[pool.val].network) ∨
      ∃ j, server.receive.Server.binding_of inst s pool key = ok (some j) := by
  suffices ∀ res, DhcpServerAck.ShouldNakRun inst s pool key (.Rebooting a) res → res = true →
      ¬ ((a &&& s.config.pools.val[pool.val].mask) = s.config.pools.val[pool.val].network) ∨
        ∃ j, server.receive.Server.binding_of inst s pool key = ok (some j) from
    this _ ((DhcpServerAck.should_nak_effect inst s pool key _ _).1 h) rfl
  intro res hr hres
  cases hr with
  | reboot_off hpool hon =>
    left
    rw [index_of s.config.pools pool _ (List.getElem?_eq_getElem hp)] at hpool
    cases DhcpServerEffect.ok_inj hpool
    rw [on_pool_spec] at hon
    simpa using DhcpServerEffect.ok_inj hon
  | reboot_no_row => cases hres
  | reboot_row _ _ hrow _ => exact Or.inr ⟨_, hrow⟩

end DhcpServerRequestB
