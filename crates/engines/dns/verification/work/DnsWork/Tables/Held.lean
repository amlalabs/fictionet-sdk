import DnsEngine.Lemmas.Responder.Lookup.Returns.Names
import DnsEngine.Lemmas.Responder.Lookup.Full.Saying
import DnsWork.Names.Here
import DnsWork.Tables.Names

/-! # The tables of a server that a program filled

The names that they hold are valid, so they end within 255 octets. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupReturns

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config}

private theorem stored_ends {s : responder.Server M Z R B O S X} {o oc : Slice U8} {c : Nat} {limit : Nat} {a length : Usize} {n : Dns.Name}
    (octets : responder.store.Server.octets MI s = ok oc) (same : octetsOf MI s = wireOf oc.val)
    (run : (Counted.responder.store.Server.octets MI s).run = ok (o, c)) (at_ : NameAt (octetsOf MI s) limit a.val length.val n) :
    Ends o a.val 255 := by
  obtain rfl := DnsEffect.Lib.ok_inj (octets.symm.trans ((Counted.responder.store.Server.octets.erase MI s o).mpr ⟨c, run⟩))
  exact (NameHere.stored same at_).ends

/-- The data of a CNAME or a DNAME record is one name. -/
private theorem alias_target {o : Dns.Bytes} {lim : Nat} {zones : List responder.ZoneRow} {row : responder.RecordRow} {x : Dns.RR}
    (rowOk : RowOk o lim zones row x) (inside : lim ≤ o.length) (leads : IsAlias row.kind) :
    ∃ target : Dns.Name, target.Valid ∧ Dns.flatRData x.rdata = target.flat := by
  rcases leads with kind | kind
  · obtain ⟨target, rdata, valid, -⟩ := DnsResponderLookupBuilt.cname_target rowOk inside kind
    exact ⟨target, valid, by rw [rdata]; rfl⟩
  · obtain ⟨target, rdata, valid, -⟩ := DnsResponderLookupBuilt.dname_target rowOk inside kind
    exact ⟨target, valid, by simp [rdata, Dns.flatRData]⟩

theorem names_end (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (good : StoreGood MI config s) :
    NamesEnd MI s := by
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  refine { owner := ?_, target := ?_, origin := ?_, blocked := ?_ }
  · intro i row c o c' inUse read run
    obtain ⟨_, _, read', rowOk⟩ := row_view MI hlaw (good.toW MI none) i inUse
    obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans ((Counted.responder.store.Server.record.erase MI s i row).mpr ⟨c, read⟩))
    exact stored_ends octets same run rowOk.owner
  · intro i row c inUse read leads
    obtain ⟨_, _, read', rowOk⟩ := row_view MI hlaw (good.toW MI none) i inUse
    obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans ((Counted.responder.store.Server.record.erase MI s i row).mpr ⟨c, read⟩))
    obtain ⟨target, valid, data⟩ := alias_target rowOk good.sizes.octets leads
    have length := (rowOk_dataLength rowOk good.sizes.octets).trans (congrArg List.length data)
    exact ⟨DnsResponderFull.target_short rowOk good.sizes.octets valid data, fun o c' run =>
      stored_ends octets same run (.intro valid length rowOk.data (rowOk.flat.trans data))⟩
  · intro i row c o c' inUse read run
    obtain ⟨inZones, read'⟩ := zone_view MI hlaw (good.toW MI none) i inUse
    obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans ((Counted.responder.store.Server.zone.erase MI s i row).mpr ⟨c, read⟩))
    obtain ⟨_, at_⟩ := (good.zoneRowsOk i.val inZones).origin
    exact stored_ends octets same run at_
  · intro i rows row o c' inUse view read run
    obtain ⟨_, at_, -⟩ := good.blocked row (by
      rw [blockedRows, listOf_ok _ _ _ view]
      exact List.mem_take_iff_getElem.mpr ⟨i.val, by have := (DnsEffect.Lib.slice_index_iff ..).mp read; grind, by
        have := (DnsEffect.Lib.slice_index_iff ..).mp read; grind⟩)
    exact stored_ends octets same run at_

end DnsWork
