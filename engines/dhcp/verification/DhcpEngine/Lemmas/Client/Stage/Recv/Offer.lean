import DhcpEngine.Lemmas.Client.Stage.Recv.Built

/-! # A DHCPOFFER in SELECTING: what the client keeps

The *_spec of `Client.parameter`, `Client.acceptable_loop`,
`Client.acceptable` and `Client.collect` in the form `Client.input` uses
them: each from an `ok` result. Testing an offer changes only the scratch
arena; collecting it writes it to the first free row of the offer table
and starts the collection window if none is running. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes ScratchLawful)

namespace DhcpClientRecv

open DhcpClientView

/-- Two `ok` results of one computation are the same. -/
theorem ok_unique {α : Type} {x : Result α} {a b : α} (ha : x = ok a) (hb : x = ok b) : a = b :=
  Eq.mp Result.ok.injEq (ha.symm.trans hb)

section Offer

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- `Client.parameter` changes only the scratch arena. -/
theorem parameter_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {code : U8} {b : Bool}
    (hp : Client.parameter asRef cl inst c m code = ok (b, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  obtain ⟨b', scr, hp', ⟨hix, -⟩⟩ := parameter_spec asRef cl inst hlaw h code
  have hu := ok_unique hp hp'
  rw [Prod.mk.injEq] at hu
  exact ⟨scr, hu.2, hix⟩

/-- `Client.acceptable_loop` changes only the scratch arena. -/
theorem acceptable_loop_frame (hlaw : ScratchLawful inst) {m : Received B} {sl : Slice U8}
    (req : server.config.Span) (count : Usize) :
    ∀ n (c c' : Client B M V D W S OFFERS OUT) (all b : Bool) (i : Usize),
      count.val - i.val = n → Indexed asRef inst c m sl →
      Client.acceptable_loop asRef cl inst c m req count all i = ok (b, c') →
      ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c c' all b i hn hix h
    rw [Client.acceptable_loop] at h
    by_cases hlt : i < count
    · have hilt : i.val < count.val := (UScalar.lt_equiv _ _).1 hlt
      simp only [hlt, ↓reduceIte] at h
      obtain ⟨s, -, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨s1, -, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨code, -, h⟩ := bind_eq_ok _ _ _ h
      obtain ⟨⟨b1, c1⟩, hp, h⟩ := bind_eq_ok _ _ _ h
      rw [uncurry_apply_pair] at h
      obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw hix hp
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok _ _ _ h
        obtain ⟨j, hj, hjv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
          (by scalar_tac))
        have hij := ok_unique hi1 hj
        subst hij
        have h1 : (1#usize).val = 1 := rfl
        obtain ⟨scr2, rfl, hix2⟩ :=
          ih (count.val - i1.val) (by omega) _ _ _ _ _ rfl hix1 h
        exact ⟨scr2, rfl, hix2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨scr2, rfl, hix2⟩ := ih (count.val - count.val) (by omega) _ _ _ _ _ rfl hix1 h
        exact ⟨scr2, rfl, hix2⟩
    · simp only [hlt, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨c.arenas.scratch, rfl, hix⟩

/-- `Client.acceptable` changes only the scratch arena. -/
theorem acceptable_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {server : U32}
    {lease : Option Duration} {b : Bool}
    (hp : Client.acceptable asRef cl inst c m server lease = ok (b, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  unfold Client.acceptable at hp
  obtain ⟨b1, -, hp⟩ := bind_eq_ok _ _ _ hp
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact ⟨c.arenas.scratch, rfl, h⟩
  | true =>
    simp only [↓reduceIte] at hp
    obtain ⟨b2, -, hp⟩ := bind_eq_ok _ _ _ hp
    cases b2 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      exact ⟨c.arenas.scratch, rfl, h⟩
    | true =>
      simp only [↓reduceIte] at hp
      obtain ⟨s, -, hp⟩ := bind_eq_ok _ _ _ hp
      obtain ⟨s1, -, hp⟩ := bind_eq_ok _ _ _ hp
      exact acceptable_loop_frame asRef cl inst hlaw _ _ _ c c' true b 0#usize rfl h hp

/-- Result of `Client.collect`: writes the offer it makes (the message, its
server and whether it is acceptable) to row `offer_count`, increments
`offer_count`, and starts or keeps the collection window. -/
structure CollectFrame (c c' : Client B M V D W S OFFERS OUT) (m : Received B)
    (server : U32) (acc : Bool) where
  offers : Array (Option (Offer B)) OFFERS
  offer_count : Usize
  choose_at : Option U64
  offer : Offer B
  client_eq : c' = { c with choose_at := choose_at, offer_count := offer_count, offers := offers }
  count_val : offer_count.val = c.offer_count.val + 1
  offers_val : offers.val = c.offers.val.set c.offer_count.val (some offer)
  offer_message : offer.message = m
  offer_server : offer.server = server
  offer_acceptable : offer.acceptable = acc
  choose_some : choose_at.isSome = true
  choose_kept : c.choose_at.isSome = true → choose_at = c.choose_at

/-- `Client.collect` with a free row: the offer written to row `offer_count`,
the count one more, and a collection window running. -/
theorem collect_frame {c c' : Client B M V D W S OFFERS OUT} {m : Received B} {server : U32}
    {acc : Bool} (hroom : c.offer_count.val < OFFERS.val)
    (hc : Client.collect asRef cl inst c m server acc = ok c') :
    Nonempty (CollectFrame c c' m server acc) := by
  unfold Client.collect at hc
  obtain ⟨u, -, hc⟩ := bind_eq_ok _ _ _ hc
  have hlt : c.offer_count < OFFERS := (UScalar.lt_equiv _ _).2 hroom
  have hlen : c.offer_count.val < c.offers.length := by
    rw [Array.length, c.offers.property]; exact hroom
  obtain ⟨⟨o, back⟩, hidx, ho, hback⟩ := Library.ok_of_spec
    (Array.index_mut_usize_spec c.offers c.offer_count hlen)
  have hlen' : c.offer_count.val < (back o).length := by
    rw [hback]; simp [Array.length]; omega
  have hset : ∀ v a', Array.update (back o) c.offer_count v = ok a' →
      a'.val = c.offers.val.set c.offer_count.val v := by
    intro v a' h
    obtain ⟨a'', h', hv⟩ := Library.ok_of_spec (Array.update_spec (back o) c.offer_count v hlen')
    rw [h', Result.ok.injEq] at h
    subst h
    rw [hv, hback, ho]
    simp
  obtain ⟨k, hk, hkv⟩ := Library.ok_of_spec (Usize.add_spec (x := c.offer_count) (y := 1#usize)
    (by scalar_tac))
  simp only [hlt, ↓reduceIte, hidx, bind_ok] at hc
  obtain ⟨⟨i, a⟩, hia, hc⟩ := bind_eq_ok _ _ _ hc
  obtain ⟨a2, hup, hia⟩ := bind_eq_ok _ _ _ hia
  rw [hk, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hia
  obtain ⟨rfl, rfl⟩ := hia
  simp only [uncurry_apply_pair] at hc
  have ha2v := hset _ _ hup
  have h1 : (1#usize).val = 1 := rfl
  cases hch : c.choose_at with
  | none =>
    rw [hch] at hc
    simp only at hc
    obtain ⟨t, ht, hc⟩ := bind_eq_ok _ _ _ hc
    rw [Result.ok.injEq] at hc
    exact ⟨{
      offers := a2, offer_count := k, choose_at := some t, offer := _,
      client_eq := hc.symm, count_val := by omega, offers_val := ha2v,
      offer_message := rfl, offer_server := rfl, offer_acceptable := rfl,
      choose_some := rfl, choose_kept := fun h => by simp [hch] at h
    }⟩
  | some x =>
    rw [hch] at hc
    simp only [Result.ok.injEq] at hc
    exact ⟨{
      offers := a2, offer_count := k, choose_at := some x, offer := _,
      client_eq := by rw [← hc, ← hch], count_val := by omega, offers_val := ha2v,
      offer_message := rfl, offer_server := rfl, offer_acceptable := rfl,
      choose_some := rfl, choose_kept := fun _ => hch.symm
    }⟩

end Offer

end DhcpClientRecv
