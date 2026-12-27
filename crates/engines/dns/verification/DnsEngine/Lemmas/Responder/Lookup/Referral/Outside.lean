import DnsEngine.Lemmas.Responder.Lookup.Exact.Node
import DnsEngine.Effect.Responder.Resolve.Outside

/-! # Names outside every zone held

* `none_of_best_zone`: when `best_zone` finds no zone for a name, no zone
  row of the class is at or above it (the "none" half of
  `DnsResponderLookupExact.BestSoFar`).
* `outside_eq`: `Server::outside` (read through its effect lemma) keeps the
  server and sets REFUSED, or NXDOMAIN and the Blocked flag for a blocked
  name (RFC 8914 4.16). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderLookupReferral

variable {M Z R B O S X : Type}

open DnsResponderRun in
/-- No zone row of the class is at or above the name when `best_zone` finds
none (`DnsResponderLookupExact.best_zone_full`). -/
theorem none_of_best_zone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X}
    (hg : DnsResponderStore.StoreGood MI config s) (x : Slice U8) (a : Usize) (cls : U16) (n : Dns.Name)
    (rest : Dns.Bytes) (hv : Dns.Name.Valid n)
    (hx : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (h : responder.store.Server.best_zone MI s x a cls = ok none) :
    ∀ j (hj : j < (zoneRows MI s).length), j < (zoneRows MI s).length →
      ((zoneRows MI s)[j]).class = cls →
      ¬ Dns.Name.AtOrBelow n (DnsResponderLookupExact.originOf MI s j hj) := by
  obtain ⟨bl, -, h2⟩ := DnsResponderLookupExact.best_zone_full MI hlaw (hg.toW MI none) x a cls n rest hv hx h
  exact h2 rfl

/-- `Server::outside` keeps the server and sets REFUSED, or NXDOMAIN and the
Blocked flag when `is_blocked` holds for the name. -/
theorem outside_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (at_ : Usize) {s1 : responder.Server M Z R B O S X}
    {rp1 : responder.write.Reply} (h : responder.resolve.Server.outside MI s rp at_ = ok (s1, rp1)) :
    s1 = s ∧ ∃ st bl, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧
      responder.store.Server.is_blocked MI s st at_ = ok bl ∧
      rp1 = if bl then { rp with rcode := responder.write.NXDOMAIN, blocked := true }
        else { rp with rcode := responder.write.REFUSED } := by
  obtain ⟨rfl, run⟩ := (DnsEffect.Responder.Resolve.outside_effect MI s s1 rp rp1 at_).mp h
  cases run with
  | blocked view isBlocked => simp [view, isBlocked]
  | refused view notBlocked => simp [view, notBlocked]

end DnsResponderLookupReferral
