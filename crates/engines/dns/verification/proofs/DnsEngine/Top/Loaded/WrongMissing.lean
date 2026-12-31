import DnsEngine.Lemmas.Responder.Store.Cuts
import DnsEngine.Top.Loaded.WrongStream

/-! # A server that forgets its wildcard

The zone `a.` has an address at `*.a.`, and the query asks for the addresses of `b.a.` The server leaves the query in the stream and says that
`b.a.` is missing. `KeepsEveryQuery` refuses it (`wildcard_refuted`): the wildcard answers for that name (RFC 4592, section 3.3.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded.WrongMissing

open Example WrongStream

/-- The query for the addresses of `b.a.` -/
def asked : Dns.Message := { question with question := [{ qname := [[98], [97]], qtype := 1, qclass := 1 }] }

/-- The address of `*.a.` -/
def address : records.Record := { host 60#u32 1#u8 with owner := star }

def loads : Loads := ⟨[(0#usize, zone)], [(zone, address)], []⟩

theorem origin_name : nameOf origin = [[97]] := by decide +kernel

theorem star_name : nameOf star = [[42], [97]] := by decide +kernel

/-- What the zone has is at `a.` or at `*.a.`, and the NS record is at `a.` -/
theorem owner_of {r : Dns.RR} (gives : loads.Gives r) : r.name = [[97]] ∨ r.name = [[42], [97]] ∧ r.type.val = 1 := by
  cases gives with
  | soa mem is | nameServer mem is =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact .inl (is.owner.trans origin_name)
  | record mem is =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact .inr ⟨is.owner.trans star_name, by rw [is.type]; rfl⟩

/-- `*.a.` stands for `b.a.` -/
theorem covers {data : Dns.Run.ServedData} (serves : Serves loads data) :
    ∃ z ∈ data.zones, z.2.1 = 1 ∧ Dns.WildcardSource z.1 z.2.1 z.2.2 [[98], [97]] [[42], [97]] := by
  have apexes : data.zones.map (fun z => (z.1.origin, z.2.1)) = [([[97]], 1)] := serves.apexes.trans (by rw [← origin_name]; rfl)
  obtain ⟨z, isZone, apex⟩ := List.mem_map.mp (apexes ▸ List.mem_singleton_self _)
  obtain ⟨isOrigin, rclass⟩ := Prod.mk.inj apex
  let rr : Dns.RR := { «name» := [[42], [97]], type := 1, rclass := 1, ttlRaw := 60, rdata := .a (Dns.bits 32 0xC0000201) }
  have gives : loads.Gives rr := .record (List.mem_singleton_self _) ⟨star_name.symm, rfl, rfl, rfl, trivial, by decide +kernel⟩
  obtain ⟨x, mem, same, -⟩ := (serves.all z isZone rr gives <| by
    rw [apexes, apex]
    exact ⟨rfl, .inl ⟨by decide, by decide, fun other mem _ _ => by rw [List.mem_singleton.mp mem]; exact below_refl _⟩⟩).resolve_right
      fun ns => absurd ns.1 (by decide)
  have same := sameRRSet_iff.mp same.1
  have exists_ {n : Dns.Name} (above : Dns.Name.AtOrBelow [[42], [97]] n) : z.1.NameExists z.2.1 z.2.2 n :=
    ⟨x, mem, same.rclass.trans rclass.symm, isOrigin ▸ below_congr same.owner.symm (eqv_refl _) (by decide),
      below_congr same.owner.symm (eqv_refl _) above⟩
  refine ⟨z, isZone, rclass, ⟨by rw [isOrigin]; decide, fun cut isCut => ?_⟩, fun ⟨r, held, _, _, low⟩ => ?_,
    1, by decide, by decide, exists_ (by decide), fun _ _ _ => by omega, rfl, exists_ (by decide)⟩
  · obtain ⟨r, source⟩ := (cutsOf_source _ _).source cut (serves.cuts z isZone ▸ isCut)
    rcases owner_of (serves.given z isZone r source.mem).1 with owner | ⟨-, type⟩
    · exact absurd (owner.trans isOrigin.symm ▸ eqv_refl _) source.ne_origin
    · exact absurd (source.ns.symm.trans type) (by decide)
  · rcases owner_of (serves.given z isZone r held).1 with owner | ⟨owner, -⟩ <;> rw [owner] at low <;> revert low <;> decide

theorem wildcard_refuted : ¬ KeepsEveryQuery (server 0#usize (.Missing below) []) := by
  intro keeps
  obtain ⟨_, serves, _, isAsked, missing⟩ :=
    missing_of (asked := asked) (loads := loads) keeps
      (.record (.zone (.made (s := ()) trivial) origin_ok (s' := ()) rfl) (List.mem_singleton_self _) star_ok rfl)
      (by decide +kernel) (by decide +kernel)
  obtain rfl := List.mem_singleton.mp isAsked
  obtain ⟨z, isZone, rclass, covers⟩ := covers serves
  exact missing.noWildcard z isZone rclass _ ((by decide +kernel : nameOf below = [[98], [97]]) ▸ covers)

end DnsLoaded.WrongMissing
