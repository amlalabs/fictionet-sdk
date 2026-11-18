import DhcpClientStartTimer

/-! # Choosing an offer

`first_acceptable_spec`: the translated `first_acceptable` finds the first
collected offer the client's preferences accept, or reports none.
`choose_spec`: the translated `choose` of a collected offer is
`chooseOffer` (RFC 2131 sections 3.1 and 4.4.1): REQUESTING, the offer
remembered, a DHCPREQUEST to it, and the first retry.

Two facts these need that are not in `Related`:

* `OfferFacts`: each collected offer's server is its message's server
  identifier, its acceptability is `acceptableOffer`, and the Rust's
  header fields are the message's transaction identifier and offered
  address. The client records them when it collects the offer; they go
  into the client invariant.
* `Faithful`: cloning a payload (`B: Clone`, the caller's buffer type)
  gives a payload the spec reads the same. This is a hypothesis on the
  trusted caller-supplied type, named here. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- Cloning a payload returns, and the copy reads as the original. -/
def Faithful {B : Type} (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message) :
    Prop :=
  ∀ m : Received B, ∃ b, cl.clone m.payload = ok b ∧ msg ⟨b, m.reading⟩ = msg m

/-- What a collected offer's own fields say about its message. -/
structure OfferFact {B : Type} (msg : Received B → DhcpEngineSpec.Message)
    (c : DhcpEngineSpec.ClientConfig) (o : Offer B) : Prop where
  server : (msg o.message).serverId = some (w32 o.server)
  acceptable : o.acceptable = DhcpEngineSpec.acceptableOffer c (msg o.message)
  xid : (msg o.message).xid = w32 o.message.reading.header.xid
  yiaddr : (msg o.message).yiaddr = w32 o.message.reading.header.yiaddr

/-- Every collected offer's fields agree with its message. -/
def OfferFacts {B : Type} {OFFERS OUT : Usize} (msg : Received B → DhcpEngineSpec.Message)
    (c : DhcpEngineSpec.ClientConfig) (s : Client B OFFERS OUT) : Prop :=
  ∀ i (hi : i < OFFERS.val) o,
    s.offers.val[i]'(by simp [s.offers.property, hi]) = some o → OfferFact msg c o

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

/-- Whether a row holds an acceptable offer. -/
def rowAcc : Option (Offer B) → Bool
  | none => false
  | some o => o.acceptable

theorem row_match (x : Option (Offer B)) :
    (match x with
      | none => ok false
      | some o1 => ok o1.acceptable : Result Bool) = ok (rowAcc x) := by
  cases x <;> rfl

/-- Whether row `i` holds an acceptable offer. -/
def acceptableRow (a : Array (Option (Offer B)) OFFERS) (i : Nat) : Bool :=
  match a.val[i]? with
  | some (some o) => o.acceptable
  | _ => false

/-- The loop of `first_acceptable` from row `i` with nothing found: the
first acceptable row in `i .. count`, or `OFFERS` when there is none. -/
theorem first_acceptable_loop_spec (a : Array (Option (Offer B)) OFFERS) (count : Usize)
    (hc : count.val ≤ OFFERS.val) :
    ∀ (k : Nat) (i : Usize), count.val - i.val ≤ k →
      ∃ f, Client.first_acceptable_loop a count OFFERS i = ok f ∧
        ((f.val < count.val ∧ i.val ≤ f.val ∧ acceptableRow a f.val = true ∧
            ∀ j, i.val ≤ j → j < f.val → acceptableRow a j = false) ∨
          (f = OFFERS ∧ ∀ j, i.val ≤ j → j < count.val → acceptableRow a j = false)) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    have hge : ¬ i < count := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨OFFERS, by rw [Client.first_acceptable_loop]; simp [hge], Or.inr ⟨rfl, ?_⟩⟩
    intro j hj hjc; omega
  | succ k ih =>
    intro i hk
    by_cases hi : i.val < count.val
    · have hlt : i < count := (UScalar.lt_equiv _ _).mpr hi
      have hlen : i.val < a.val.length := by rw [a.property]; omega
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec a i hlen)
      have hrow : acceptableRow a i.val = rowAcc x := by
        simp only [acceptableRow, List.getElem?_eq_getElem hlen, ← hxv]
        cases x <;> rfl
      have hloop : Client.first_acceptable_loop a count OFFERS i =
          if rowAcc x then Client.first_acceptable_loop a count i count
          else (i + 1#usize) >>= fun i1 => Client.first_acceptable_loop a count OFFERS i1 := by
        rw [Client.first_acceptable_loop]
        simp only [hlt, ↓reduceIte, hx, bind_ok]
        cases x <;> simp [rowAcc] <;> rfl
      rw [hloop]
      cases hacc : rowAcc x with
      | true =>
        refine ⟨i, ?_, Or.inl ⟨hi, le_refl _, by rw [hrow, hacc], fun j h1 h2 => by omega⟩⟩
        simp only [↓reduceIte]
        rw [Client.first_acceptable_loop]
        simp
      | false =>
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
        obtain ⟨f, hf, hfv⟩ := ih i1 (by omega)
        refine ⟨f, by simpa [hi1] using hf, ?_⟩
        have hfalse : acceptableRow a i.val = false := by rw [hrow, hacc]
        rcases hfv with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨h1, by omega, h3, fun j hj1 hj2 => ?_⟩
          by_cases e : j = i.val
          · rw [e]; exact hfalse
          · exact h4 j (by omega) hj2
        · refine Or.inr ⟨h1, fun j hj1 hj2 => ?_⟩
          by_cases e : j = i.val
          · rw [e]; exact hfalse
          · exact h2 j (by omega) hj2
    · have hge : ¬ i < count := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
      refine ⟨OFFERS, by rw [Client.first_acceptable_loop]; simp [hge], Or.inr ⟨rfl, ?_⟩⟩
      intro j hj hjc; omega

/-- `first_acceptable`: the first collected offer the preferences accept,
or `OFFERS` when they accept none. -/
theorem first_acceptable_spec (s : Client B OFFERS OUT) (rows : OfferRows s) :
    ∃ f, Client.first_acceptable inst cl s = ok f ∧
      ((f.val < s.offer_count.val ∧ acceptableRow s.offers f.val = true) ∨
        (f = OFFERS ∧ ∀ j, j < s.offer_count.val → acceptableRow s.offers j = false)) := by
  obtain ⟨f, hf, hfv⟩ := first_acceptable_loop_spec s.offers s.offer_count rows.1
    s.offer_count.val 0#usize (by simp)
  refine ⟨f, hf, ?_⟩
  rcases hfv with ⟨h1, -, h3, -⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, fun j hj => h2 j (by simp) hj⟩

/-- An offer clones to one with the same fields, its payload read alike. -/
theorem offer_clone (hf : Faithful cl msg) (o : Offer B) :
    ∃ o', Offer.Insts.CoreCloneClone.clone cl o = ok o' ∧ msg o'.message = msg o.message ∧
      o'.message.reading = o.message.reading ∧ o'.server = o.server ∧
      o'.acceptable = o.acceptable := by
  obtain ⟨b, hb, hbm⟩ := hf o.message
  refine ⟨⟨⟨b, o.message.reading⟩, o.server, o.acceptable⟩, ?_, hbm, rfl, rfl, rfl⟩
  simp [Offer.Insts.CoreCloneClone.clone, Received.Insts.CoreCloneClone.clone, hb,
    fictionet_proto_dhcp.dhcp.Message.Insts.CoreCloneClone.clone, lift]

/-- `chooseOffer` of the offer in a collected row. -/
theorem choose_spec (he : EntropyRel einst e r) (hf : Faithful cl msg)
    {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState} (h : Related msg c s a)
    (hw : Within a) (hroom : a.outputs.length < c.outputCapacity)
    (row : Usize) (hrow : row.val < OFFERS.val) {o : Offer B}
    (ho : s.offers.val[row.val]'(by simp [s.offers.property, hrow]) = some o)
    (hfact : OfferFact msg c o) :
    ∃ s', Client.choose inst cl einst s e row = ok s' ∧
      Related msg c s' (DhcpEngineSpec.chooseOffer c r a (msg o.message)) ∧
      (∀ o', s'.chosen = some o' → OfferFact msg c o') ∧
      s'.offers = s.offers ∧ s'.offer_count = s.offer_count := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨o', hc, hm, hrd, hsv, hacc⟩ := offer_clone hf o
  have hfact' : OfferFact msg c o' :=
    { server := by rw [hm, hsv]; exact hfact.server
      acceptable := by rw [hm, hacc]; exact hfact.acceptable
      xid := by rw [hm, hrd]; exact hfact.xid
      yiaddr := by rw [hm, hrd]; exact hfact.yiaddr }
  have hidx : s.offers.index_usize row = ok (some o) := by
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Array.index_usize_spec s.offers row
      (by scalar_tac))
    rw [hx, hxv]
    simp [ho]
  let s1 : Client B OFFERS OUT :=
    { s with
      choose_at := none
      phase := Phase.Requesting
      xid := o'.message.reading.header.xid
      tries := 1#u64
      chosen := some o' }
  have h1 : Related msg c s1
      { view msg s xs with
        phase := .requesting
        chosen := some (msg o.message)
        xid := (msg o.message).xid
        tries := 1
        chooseAt := none } := by
    refine ⟨h.fixed, h.rows, xs, hq, ?_⟩
    simp only [s1, view, phase, Option.map_some, hm, hfact.xid, hrd]
    rfl
  have hk : KindRel (Kind.Select o'.message.reading.header.xid o'.server
      o'.message.reading.header.yiaddr) (.select (msg o.message)) := by
    simp only [KindRel, hrd, hsv]
    exact ⟨hfact.xid, hfact.server, hfact.yiaddr⟩
  obtain ⟨s2, hs2, h2, ks2⟩ := emit_spec (inst := inst) (cl := cl) h1 hroom hk
  obtain ⟨s3, hs3, h3, -, ks3⟩ := schedule_retry_spec (inst := inst) (cl := cl) he h2
    (by obtain ⟨hn, hi, -⟩ := hw; exact ⟨hn, hi, by simp [DhcpEngineSpec.emitClient, limit]⟩)
  have k23 := ks2.trans ks3
  refine ⟨s3, ?_, h3, ?_, k23.offers, k23.count⟩
  rotate_left
  · intro o2 ho2
    have : s1.chosen = some o2 := k23.chosen ▸ ho2
    simp only [s1, Option.some.injEq] at this
    exact this ▸ hfact'
  unfold Client.choose
  simp only [hidx, bind_ok, hc]
  exact (by simpa [s1, bind_ok] using (show (do
    let self1 ← Client.emit inst cl s1 (Kind.Select o'.message.reading.header.xid o'.server
      o'.message.reading.header.yiaddr)
    Client.schedule_retry inst cl einst self1 e) = ok s3 by simp only [hs2, hs3, bind_ok]))

end Client

end DhcpClient

#print axioms DhcpClient.first_acceptable_spec
#print axioms DhcpClient.choose_spec
