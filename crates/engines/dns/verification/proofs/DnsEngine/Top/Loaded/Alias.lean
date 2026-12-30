import DnsEngine.Top.Loaded.Address
import DnsEngine.Top.Loaded.Stream
import DnsEngine.Lemmas.Responder.Lookup.Built.Follow

/-! # The aliases of a zone

A CNAME or a DNAME that a zone holds has the target that the program gave in its record (`aliasTarget_eq`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsEffect.Responder.Store

set_option autoImplicit false

namespace DnsLoaded

/-- The RR is an alias for `target` (a CNAME), or for the names below it (a DNAME). -/
inductive AliasTo (r : Dns.RR) (target : Dns.Name) : Prop
  | cname (type : r.type.val = Dns.RRType.cname) (rdata : r.rdata = .cname target)
  | dname (type : r.type.val = 39) (rdata : r.rdata = .fields [] [target] [])

/-- The RDATA of an alias is the octets of its target. -/
theorem aliasTo_octets {cls : Fin (2 ^ 16)} {n target : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes} {r : Dns.RR}
    (read : RecordRR cls n kind ttl data r) (alias_ : AliasTo r target) :
    (kind.val = Dns.RRType.cname ∨ kind.val = 39) ∧ target.Valid ∧ data = target.flat := by
  have fits := read.fits
  have flat := read.flat
  have type := congrArg Fin.val read.type
  rw [fin16_val] at type
  cases alias_ with
  | cname isCname rdata =>
    rw [← type, isCname, show Dns.RRType.cname = 5 from rfl, rdataFormat_cname, rdata] at fits
    exact ⟨.inl (type ▸ isCname), fits, by rw [flat, rdata]; rfl⟩
  | dname isDname rdata =>
    rw [← type, isDname, rdataFormat_dname, rdata] at fits
    exact ⟨.inr (type ▸ isDname), fits.1 target (by simp), by rw [flat, rdata]; simp [Dns.flatRData]⟩

/-- The target of an alias that a zone took from `data` is the one that `data` has. -/
theorem aliasTarget_eq {cls : Fin (2 ^ 16)} {n target : Dns.Name} {kind : U16} {ttl : U32} {data : records.Data} {r : Dns.RR}
    (isKind : data.kind = ok kind) (read : RecordRR cls n kind ttl (wireOf (dataOctets data)) r) (alias_ : AliasTo r target) :
    aliasTarget data = some target := by
  obtain ⟨isAlias, valid, octets⟩ := aliasTo_octets read alias_
  cases data with
  | Cname nm => exact congrArg some (nameOf_eq ⟨valid, octets⟩)
  | Other other data =>
    simp only [records.Data.kind, ok.injEq] at isKind
    subst isKind
    have length : data.length = target.flat.length := (wireOf_length _).symm.trans (congrArg List.length octets)
    simp only [aliasTarget, isAlias, ↓reduceIte]
    exact nameAt_of (lim := data.length) (.intro valid length (by omega) (by
      rw [show wireOf data.val = target.flat from octets, length]; simp [Dns.slice]))
  | _ =>
    simp only [records.Data.kind, records.RecordType.A, records.RecordType.AAAA, records.RecordType.NS,
      records.RecordType.PTR, records.RecordType.MX, records.RecordType.SRV, records.RecordType.TXT, ok.injEq] at isKind
    subst isKind
    simp [Dns.RRType.cname] at isAlias

end DnsLoaded
