import DhcpEngine.Lemmas.Client.Stage.Recv.Built
import DhcpEngine.Effect.Client.Acceptable
import DhcpEngine.Effect.Client.Collect

/-! # A DHCPOFFER in SELECTING: what the client keeps

The *_spec of `Client.parameter`, the loop of `Client.acceptable`,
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

/-- A run of the loop over the required parameters changes only the
scratch arena. -/
theorem acceptableLoopRun_frame (hlaw : ScratchLawful inst) {m : Received B} {sl : Slice U8}
    {req : server.config.Span} {count : Usize} {c : Client B M V D W S OFFERS OUT} {all : Bool}
    {i : Usize} {r : Bool × Client B M V D W S OFFERS OUT}
    (run : DhcpEffect.AcceptableLoopRun asRef cl inst m req count c all i r)
    (hix : Indexed asRef inst c m sl) :
    ∃ scr, r.2 = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  revert hix
  induction run with
  | @done c _ _ _ => intro hix; exact ⟨c.arenas.scratch, rfl, hix⟩
  | held _ _ _ _ hp _ _ ih =>
    intro hix
    obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw hix hp
    obtain ⟨scr2, h2, hix2⟩ := ih hix1
    exact ⟨scr2, h2, hix2⟩
  | missing _ _ _ _ hp _ ih =>
    intro hix
    obtain ⟨scr1, rfl, hix1⟩ := parameter_frame asRef cl inst hlaw hix hp
    obtain ⟨scr2, h2, hix2⟩ := ih hix1
    exact ⟨scr2, h2, hix2⟩

/-- `Client.acceptable` changes only the scratch arena. -/
theorem acceptable_frame (hlaw : ScratchLawful inst) {c c' : Client B M V D W S OFFERS OUT}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {server : U32}
    {lease : Option Duration} {b : Bool}
    (hp : Client.acceptable asRef cl inst c m server lease = ok (b, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  cases (DhcpEffect.acceptable_effect asRef cl inst c m server lease _).mp hp with
  | server_refused _ => exact ⟨c.arenas.scratch, rfl, h⟩
  | lease_refused _ _ => exact ⟨c.arenas.scratch, rfl, h⟩
  | checked _ _ _ _ hl => exact acceptableLoopRun_frame asRef cl inst hlaw hl h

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
  have h1 : (1#usize).val = 1 := rfl
  have rowOf : ∀ {p : Usize × Array (Option (Offer B)) OFFERS},
      DhcpEffect.CollectRow c m server acc p → p.1 = k ∧
        p.2.val = c.offers.val.set c.offer_count.val
          (some ({ message := m, server := server, acceptable := acc } : Offer B)) := by
    intro p row
    cases row with
    | full hf => exact absurd hlt hf
    | written _ hs hw hk' =>
      rw [hidx, Result.ok.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨ok_unique hk' hk, hset _ _ hw⟩
  cases (DhcpEffect.collect_effect asRef cl inst c c' m server acc).mp hc with
  | @opened k₂ a t row hch _ =>
    obtain ⟨hk2, ha⟩ := rowOf row
    exact ⟨{
      offers := a, offer_count := k₂, choose_at := some t, offer := _,
      client_eq := rfl, count_val := by rw [show k₂ = k from hk2]; omega, offers_val := ha,
      offer_message := rfl, offer_server := rfl, offer_acceptable := rfl,
      choose_some := rfl, choose_kept := fun h => by simp [hch] at h
    }⟩
  | @running k₂ a x row hch =>
    obtain ⟨hk2, ha⟩ := rowOf row
    exact ⟨{
      offers := a, offer_count := k₂, choose_at := some x, offer := _,
      client_eq := by rw [← hch], count_val := by rw [show k₂ = k from hk2]; omega, offers_val := ha,
      offer_message := rfl, offer_server := rfl, offer_acceptable := rfl,
      choose_some := rfl, choose_kept := fun _ => hch.symm
    }⟩

end Offer

end DhcpClientRecv
