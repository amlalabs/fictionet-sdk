import DnsEngine.Lemmas.Responder.Lookup.Exact.Node

/-! # The search for a cut ends

`cut_of` walks over the record rows once. At each row it reads names that the store holds as valid names.
`is_cut` reads the row that `cut_of` found. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsEffect.Responder.Store

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `cut_of` returns for a zone in use and a valid name. -/
theorem cut_of_returns (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (good : StoreGoodW MI w config s) {z a : Usize} {x : Slice U8} {n : Dns.Name} {rest : Dns.Bytes}
    (inUse : z.val < s.zones_len.val) (valid : n.Valid)
    (at_name : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ cut, responder.store.Server.cut_of MI s z x a = ok cut := by
  obtain ⟨inZones, zone⟩ := zone_view MI hlaw good z inUse
  have origin := DnsResponderLookupExact.origin_at MI good z.val inZones
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  obtain ⟨cut, walk⟩ := Fold.returns (step := CutOf.Step MI s z x a ((zoneRows MI s)[z.val]'inZones).origin) (out := CutOf.Acc.best)
    (n := s.records_len.val) (by scalar_tac) (fun i acc lt => by
      obtain ⟨_, y, read, row⟩ := row_view MI hlaw good i lt
      obtain ⟨strict, isStrict, -⟩ := DnsResponderNames.strictly_below_rfc oc oc _ _ _ _ _ _ row.owner.1 origin.1
        (drop_of_nameAt oc same row.owner) (drop_of_nameAt oc same origin)
      obtain ⟨below, isBelow, -⟩ := DnsEngineNames.zones_below_rfc x oc a _ n _ rest _ valid row.owner.1 at_name
        (drop_of_nameAt oc same row.owner)
      obtain ⟨labels, isLabels, -⟩ := DnsEngineNames.zones_labels_rfc oc _ _ _ row.owner.1 (drop_of_nameAt oc same row.owner)
      by_cases ofZone : ((((recordRows MI s)[i.val]).zone = z) && (((recordRows MI s)[i.val]).kind = responder.store.NS)) = true
      · by_cases both : (strict && below) = true
        · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp both
          cases better : CutOf.better acc labels with
          | false => exact ⟨_, .lower read ofZone octets isStrict isBelow isLabels better⟩
          | true => exact ⟨_, .higher read ofZone octets isStrict isBelow isLabels better⟩
        · exact ⟨_, .notCut read ofZone octets isStrict isBelow both⟩
      · exact ⟨_, .other read ofZone⟩) s.records_len.val 0#usize ⟨none, 0#usize⟩ (by simp)
  exact ⟨cut, (cut_of_effect MI s z x a cut).mpr ⟨_, zone, walk⟩⟩

/-- `is_cut` returns for a zone in use and a valid name. -/
theorem is_cut_returns (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {w : Option Nat} (good : StoreGoodW MI w config s) {z a : Usize} {x : Slice U8} {n : Dns.Name} {rest : Dns.Bytes}
    (inUse : z.val < s.zones_len.val) (valid : n.Valid)
    (at_name : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest) :
    ∃ cut, responder.store.Server.is_cut MI s z x a = ok cut := by
  obtain ⟨found, cut⟩ := cut_of_returns hlaw good inUse valid at_name
  cases found with
  | none => exact ⟨_, (is_cut_effect ..).mpr (.noCut cut)⟩
  | some row =>
    obtain ⟨inZones, -⟩ := zone_view MI hlaw good z inUse
    obtain ⟨⟨inRows, -⟩, -⟩ := cut_of_spec MI hlaw good z inUse x a n rest valid at_name _ inZones
      (DnsResponderLookupExact.origin_at MI good z.val inZones) _ cut row rfl
    obtain ⟨_, _, _, owned⟩ := owned_by_row MI hlaw good row (lt_records MI good inRows) x a n rest valid at_name
    exact ⟨_, (is_cut_effect ..).mpr (.cut cut owned.owned)⟩

end DnsResponderLookupReturns
