import DnsEngine.Lemmas.Responder.Store.Accepted
import DnsEngine.Top.Loaded.Example
import DnsEngine.Top.Loaded.Refused

/-! # What `RefusedForAReason` refuses

Each server below takes any zone and says the same of every record. The program loads the zone `a.` and gives it an address of `a.`. The wrong
servers

* say that there is no room, though the program asked for enough (`full_refuted`);
* say that the address conflicts with a record of the zone (`conflict_refuted`);
* take the address, and then an alias of the same name (`lax_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore
open DnsEffect.Responder.Store (dataOctets)

set_option autoImplicit false

namespace DnsLoaded.WrongRefused

open Example

def server (reply : core.result.Result Unit responder.Refusal) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (reply, ())
  block _ _ := ok (.Ok (), ())
  answer _ _ _ out _ := ok (.Dropped, (), out)
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

theorem zone_given {reply : core.result.Result Unit responder.Refusal} :
    Given (server reply) room 512 ⟨[(0#usize, zone)], [], []⟩ () :=
  .zone (loads := ⟨[], [], []⟩) (s := ()) (.made trivial) origin_ok rfl

theorem full_refuted : ¬ RefusedForAReason (server (.Err .NoRoom)) := by
  intro reasons
  obtain ⟨_, -, noRoom⟩ := reasons.record zone_given 0#usize (record := host 60#u32 1#u8) origin_ok rfl
  exact noRoom ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem conflict_refuted : ¬ RefusedForAReason (server (.Err .Conflict)) := by
  intro reasons
  obtain ⟨_, serves, fault⟩ := reasons.record zone_given 0#usize (record := host 60#u32 1#u8) origin_ok rfl
  cases fault with
  | @conflict z r x named is mem _ clash =>
    have address : r.type = 1 := is.type
    have ofZone : x.type = 6 ∨ x.type = 2 := by
      rcases (serves.given z named.mem x mem).1 with ⟨_, soa⟩ | ⟨_, ns⟩ | ⟨none, _⟩
      · exact .inl soa.type
      · exact .inr ns.type
      · cases none
    rcases clash with clash | clash <;> cases clash <;> rcases ofZone with type | type <;> simp_all [Dns.RRType.cname, Dns.RRType.ns]

/-- `a.` is another name for `a.` -/
def otherName : records.Record := { host 60#u32 1#u8 with data := .Cname origin }

theorem lax_refuted : ¬ RefusedForAReason (server (.Ok ())) := by
  intro reasons
  have given : Given (server (.Ok ())) room 512 ⟨[(0#usize, zone)], [(zone, host 60#u32 1#u8)], []⟩ () :=
    .record zone_given (List.mem_singleton_self _) origin_ok rfl
  obtain ⟨data, serves, noFault⟩ := reasons.record given 0#usize (record := otherName) origin_ok rfl
  have named : nameOf origin = [[97]] := by decide +kernel
  have apexes : data.zones.map (fun z => (z.1.origin, z.2.1)) = [([[97]], 1)] := serves.apexes.trans (by rw [← named]; rfl)
  obtain ⟨z, isZone, apex⟩ := List.mem_map.mp (apexes ▸ List.mem_singleton_self _)
  obtain ⟨isOrigin, cls⟩ := Prod.mk.inj apex
  let address : Dns.RR := { «name» := [[97]], type := 1, rclass := 1, ttlRaw := 60, rdata := .a (Dns.bits 32 0xC0000201) }
  have gives : Loads.Gives ⟨[(0#usize, zone)], [(zone, host 60#u32 1#u8)], []⟩ address :=
    .record (List.mem_singleton_self _) ⟨named.symm, rfl, rfl, rfl, trivial, by decide +kernel⟩
  obtain ⟨x, held, same, -⟩ := (serves.all z isZone address gives <| by
    rw [apexes, apex]
    exact ⟨rfl, .inl ⟨by decide, below_refl _, fun other mem _ _ => by rw [List.mem_singleton.mp mem]; exact below_refl _⟩⟩).resolve_right
      fun ns => absurd ns.1 (by decide)
  have same := sameRRSet_iff.mp same.1
  let cname : Dns.RR := { «name» := [[97]], type := 5, rclass := 1, ttlRaw := 60, rdata := .cname [[97]] }
  have isAlias : RecordRR 1 (nameOf origin) 5#u16 60#u32 (wireOf (dataOctets (.Cname origin))) cname :=
    ⟨named.symm, rfl, rfl, rfl, origin_named.valid, by decide +kernel⟩
  rw [← show z.2.1 = 1 from cls] at isAlias
  exact noFault _ (.conflict ⟨isZone, zone, List.mem_singleton_self _, named.trans isOrigin.symm, cls.symm⟩
    ⟨isAlias.owner, isAlias.type, isAlias.rclass, isAlias.ttlRaw, fun _ => isAlias.unique⟩ held
    (fun copy => by have := (sameRRSet_iff.mp copy.1).type; rw [same.type] at this; cases this)
    (.inr (.cname rfl same.owner (by rw [same.type]; decide))))

end DnsLoaded.WrongRefused
