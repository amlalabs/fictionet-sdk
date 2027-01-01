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

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- `Client.parameter` changes only the scratch arena. -/
theorem parameter_frame (hlaw : ScratchLawful inst) {c c' : Client B M O Q V W S}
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
    {req : server.config.Span} {count : Usize} {c : Client B M O Q V W S} {all : Bool}
    {i : Usize} {r : Bool × Client B M O Q V W S}
    (run : DhcpEffect.AcceptableLoopRun asRef cl inst m req count c all i r)
    (hix : Indexed asRef inst c m sl) :
    ∃ scr, r.2 = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  revert hix
  induction run with
  | @short c _ _ _ _ _ _ _ _ => intro hix; exact ⟨c.scratch, rfl, hix⟩
  | @done c _ _ _ => intro hix; exact ⟨c.scratch, rfl, hix⟩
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
theorem acceptable_frame (hlaw : ScratchLawful inst) {c c' : Client B M O Q V W S}
    {m : Received B} {sl : Slice U8} (h : Indexed asRef inst c m sl) {server : U32}
    {lease : Option Duration} {b : Bool}
    (hp : Client.acceptable asRef cl inst c m server lease = ok (b, c')) :
    ∃ scr, c' = withScratch c scr ∧ Indexed asRef inst (withScratch c scr) m sl := by
  cases (DhcpEffect.acceptable_effect asRef cl inst c m server lease _).mp hp with
  | server_refused _ => exact ⟨c.scratch, rfl, h⟩
  | lease_refused _ _ => exact ⟨c.scratch, rfl, h⟩
  | checked _ _ _ _ hl => exact acceptableLoopRun_frame asRef cl inst hlaw hl h

/-- Result of `Client.collect`: writes the offer it makes (the message and
its server) to row `offer_count`, increments
`offer_count`, and starts or keeps the collection window. -/
structure CollectFrame (c c' : Client B M O Q V W S) (m : Received B)
    (server : core.net.ip_addr.Ipv4Addr) where
  offers : O
  offer_count : Usize
  choose_at : Option U64
  client_eq : c' = { c with choose_at := choose_at, offer_count := offer_count, offers := offers }
  count_val : offer_count.val = c.offer_count.val + 1
  offers_val : rowsOf inst offers =
    (rowsOf inst c.offers).set c.offer_count.val (some (DhcpBuild.offer m server))
  window : ∀ t, choose_at = some t → c.choose_at = some t ∨ c.now.val ≤ t.val

/-- `Client.collect` with a free row: the offer written to row `offer_count`,
the count one more, and a collection window running. -/
theorem collect_frame (law : DhcpEngineSend.OffersLawful inst)
    {c c' : Client B M O Q V W S} {m : Received B} {server : core.net.ip_addr.Ipv4Addr}
    (hroom : c.offer_count.val < (rowsOf inst c.offers).length)
    (hc : Client.collect asRef cl inst c m server = ok c') :
    Nonempty (CollectFrame inst c c' m server) := by
  obtain ⟨rows, back, read, write, kept⟩ := law c.offers
  have before : rowsOf inst c.offers = rows.val := by simp [rowsOf, read]
  rw [before] at hroom
  have written : ∀ {k : Usize} {a : Slice (Option (Offer B))},
      DhcpEffect.CollectRow c.offer_count rows m server (k, a) →
      k.val = c.offer_count.val + 1 ∧ rowsOf inst (back a) =
        (rowsOf inst c.offers).set c.offer_count.val (some (DhcpBuild.offer m server)) := by
    intro k a row
    cases row with
    | full full => exact absurd hroom full
    | written _ next =>
      refine ⟨DhcpEffect.add_val next, ?_⟩
      have after := kept (rows.set c.offer_count (some (DhcpBuild.offer m server)))
        (by simp [Slice.length])
      rw [before, rowsOf, after]
      simp
  cases (DhcpEffect.collect_effect asRef cl inst c c' m server).mp hc with
  | @opened _ _ _ k t view row _ opens =>
    cases DhcpEffect.ok_inj (view.symm.trans write)
    obtain ⟨count, rows'⟩ := written row
    exact ⟨{
      offers := _, offer_count := k, choose_at := some t, client_eq := rfl, count_val := count
      offers_val := rows'
      window := fun _ same => by
        cases same
        have := DhcpEffect.add_val opens
        omega }⟩
  | @running _ _ _ k x view row hch =>
    cases DhcpEffect.ok_inj (view.symm.trans write)
    obtain ⟨count, rows'⟩ := written row
    exact ⟨{
      offers := _, offer_count := k, choose_at := some x, client_eq := rfl, count_val := count
      offers_val := rows', window := fun _ same => Or.inl (hch.trans same) }⟩

end Offer

end DhcpClientRecv
