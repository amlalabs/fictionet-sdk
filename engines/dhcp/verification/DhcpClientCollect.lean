import DhcpClientRead
import DhcpClientInv

/-! # Collecting an offer

`collect_spec`: the translated `collect` is `collectOffer` (RFC 2131
section 4.4.1): the offer goes in the next row, and the collection window
starts at the first offer and is never postponed. The row it writes holds
the offer's server and acceptability as the Rust computed them, so the
invariant's `OfferFacts` holds after it exactly when that row's
`OfferFact` does.

`offer_fact`: for a decoded message read as `msgOf` (`Decoded`), the
row `input` writes has its `OfferFact` when the server is the value of
option 54 (`word_spec`) and the acceptability is `acceptableOffer`: the
transaction and the offered address come from the stored header
(`msgOf_xid`, `msgOf_yiaddr`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig}

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (le_refl n), List.getElem?_set_self h]
  rfl

/-- `collectOffer`, with room for the row. -/
theorem collect_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hw : a.now ≤ limit) (hcap : s.offer_count.val < OFFERS.val)
    (m : Received B) (server : U32) (acc : Bool) :
    ∃ s', Client.collect inst cl s m server acc = ok s' ∧
      Related msg c s' (DhcpEngineSpec.collectOffer c a (msg m)) ∧
      s'.release_ahead = s.release_ahead ∧ s'.chosen = s.chosen ∧
      (OfferFacts msg c s → OfferFact msg c ⟨m, server, acc⟩ → OfferFacts msg c s') := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlt : s.offer_count < OFFERS := (UScalar.lt_equiv _ _).mpr hcap
  have hlen : s.offer_count.val < s.offers.length := by scalar_tac
  obtain ⟨⟨x, back⟩, hm, hx, hback⟩ := ok_of_spec
    (Array.index_mut_usize_spec s.offers s.offer_count hlen)
  let o : Offer B := ⟨m, server, acc⟩
  obtain ⟨a2, hu, ha2⟩ := ok_of_spec (Array.update_spec (back x) s.offer_count (some o)
    (by rw [hback]; simpa using hlen))
  obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (Usize.add_spec (x := s.offer_count) (y := 1#usize)
    (by scalar_tac))
  have hn1' : n1.val = s.offer_count.val + 1 := by rw [hn1v]; rfl
  have ha2v : a2.val = s.offers.val.set s.offer_count.val (some o) := by
    rw [ha2, hback]; simp
  have hcol := h.fixed.collect
  have hnow : s.now.val ≤ limit := by simpa [view] using hw
  obtain ⟨t, ht, htv⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := s.config.collect_milliseconds)
    (by unfold limit at hnow; scalar_tac))
  let s' : Client B OFFERS OUT :=
    { s with
      choose_at := some (s.choose_at.getD t)
      offer_count := n1
      offers := a2 }
  have hrows : OfferRows s' := by
    refine ⟨by simp [s']; omega, fun i hi => ⟨fun hi' => ?_, fun hi' => ?_⟩⟩
    · simp only [s', ha2v]
      by_cases e : i = s.offer_count.val
      · subst e; simp
      · rw [List.getElem_set_ne (Ne.symm e)]
        exact (h.rows.2 i hi).1 (by simp [s'] at hi'; omega)
    · simp only [s', ha2v]
      rw [List.getElem_set_ne (by simp [s'] at hi'; omega)]
      exact (h.rows.2 i hi).2 (by simp [s'] at hi'; omega)
  have hoffers : offers s' = offers s ++ [o] := by
    simp only [offers, s', hn1', ha2v]
    rw [take_set_succ _ _ _ (by simpa using hlen)]
    simp
  refine ⟨s', ?_, ⟨h.fixed, hrows, xs, hq, ?_⟩, rfl, rfl, ?_⟩
  · unfold Client.collect
    have hu' : Array.update (back x) s.offer_count
        (some ({ message := m, server := server, acceptable := acc } : Offer B)) = ok a2 := hu
    simp only [hlt, ↓reduceIte, hm, bind_ok, hn1, massert, decide_true, Bool.or_true]
    cases hc : s.choose_at with
    | none => simp [ht, s', hc, hu']
    | some y => simp [s', hc, hu']
  · have hcm : c.collectMilliseconds = s.config.collect_milliseconds.val :=
      h.fixed.config.collectMilliseconds
    simp only [view, DhcpEngineSpec.collectOffer, hoffers, s', List.map_append, List.map_cons,
      List.map_nil]
    cases hc : s.choose_at <;> simp [htv, hcm] <;> rfl
  · intro hf ho i hi o' ho'
    simp only [s', ha2v] at ho'
    by_cases e : i = s.offer_count.val
    · subst e; simp at ho'; rw [← ho']; exact ho
    · rw [List.getElem_set_ne (Ne.symm e)] at ho'
      exact hf i hi o' ho'

/-- The row `input` writes has its `OfferFact`: the server is option 54,
the acceptability is `acceptableOffer`, and the transaction and offered
address are the stored header's. -/
theorem offer_fact {bytes : B → Slice U8} {m : Received B} (hd : Decoded bytes m)
    {server : U32} (hs : (msgOf bytes m).serverId = some (w32 server)) {acc : Bool}
    (ha : acc = DhcpEngineSpec.acceptableOffer c (msgOf bytes m)) :
    OfferFact (msgOf bytes) c ⟨m, server, acc⟩ where
  server := hs
  acceptable := ha
  xid := msgOf_xid hd
  yiaddr := msgOf_yiaddr hd

end Client

end DhcpClient

#print axioms DhcpClient.collect_spec
#print axioms DhcpClient.offer_fact
