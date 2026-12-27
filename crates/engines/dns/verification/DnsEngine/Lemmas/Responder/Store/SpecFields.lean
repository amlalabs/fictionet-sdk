import Dns.Spec.ProtoSpec
import Dns.Spec.Wire
import FictionetEngineDns

/-! # Parts of the `rfc/dns` predicates the store proofs read, by name

`Dns.SameRRSet`, `Dns.ZoneStructure`, `Dns.Wire.RRFits` and
`Dns.CnameExclusive` state their facts as one conjunction (or disjunction)
each. For each part the store proofs read or build: a structure (or
inductive) with one named field per fact, in the spec's order, and an iff
with the spec's form. The iffs come from `mk_iff`, so no proof here reads the
spec by position; the spec itself is unchanged. -/

namespace DnsResponderStore

/-- The facts of `Dns.SameRRSet a b`, by name. -/
@[mk_iff rrsetFields_iff]
structure RRSetFields (a b : Dns.RR) : Prop where
  owner : Dns.Name.Equiv a.name b.name
  rclass : a.rclass = b.rclass
  type : a.type = b.type
  covered : a.covered = b.covered
  nxt : a.type.val = 30 → a.rdata = b.rdata

theorem sameRRSet_iff {a b : Dns.RR} : Dns.SameRRSet a b ↔ RRSetFields a b :=
  (rrsetFields_iff a b).symm

theorem sameRRSet_symm {a b : Dns.RR} (h : Dns.SameRRSet a b) : Dns.SameRRSet b a :=
  have hf := sameRRSet_iff.mp h
  sameRRSet_iff.mpr { owner := Eq.symm hf.owner, rclass := hf.rclass.symm, type := hf.type.symm,
                      covered := hf.covered.symm, nxt := fun ht => (hf.nxt (hf.type ▸ ht)).symm }

/-- Every RR is the same RR as itself. -/
theorem sameRR_refl (a : Dns.RR) : Dns.SameRR a a :=
  ⟨sameRRSet_iff.mpr { owner := rfl, rclass := rfl, type := rfl, covered := rfl, nxt := fun _ => rfl }, rfl⟩

/-- An NS RR of `rs`, of CLASS `cls`, owned by `n` (a part of
`Dns.ZoneStructure`). -/
@[mk_iff nsAt_iff]
structure NsAt (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (n : Dns.Name) (r : Dns.RR) : Prop where
  mem : r ∈ rs
  owner : Dns.Name.Equiv r.name n
  rclass : r.rclass = cls
  type : r.type.val = Dns.RRType.ns

/-- The SOA RR of zone `z` (a part of `Dns.ZoneStructure`): at the origin, of
CLASS `cls`, the same RR as every SOA RR of the zone. -/
@[mk_iff soaRR_iff]
structure SoaRR (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (s : Dns.RR) : Prop where
  mem : s ∈ rs
  owner : Dns.Name.Equiv s.name z.origin
  rclass : s.rclass = cls
  type : s.type.val = Dns.RRType.soa
  unique : ∀ r ∈ rs, z.Contains r.name → r.rclass = cls → r.type.val = Dns.RRType.soa → Dns.SameRR s r

/-- A declared cut `c` of zone `z` (a part of `Dns.ZoneStructure`): valid,
strictly below the origin, with delegation NS RRs. -/
@[mk_iff cutOk_iff]
structure CutOk (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) (c : Dns.Name) : Prop where
  valid : Dns.Name.Valid c
  below : Dns.Name.AtOrBelow c z.origin
  ne_origin : ¬ Dns.Name.Equiv c z.origin
  ns : ∃ r, NsAt cls rs c r

/-- `CutOk` in the spec's form. -/
theorem cutOk_spec {z : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR} {c : Dns.Name} :
    CutOk z cls rs c ↔ Dns.Name.Valid c ∧ Dns.Name.AtOrBelow c z.origin ∧ ¬ Dns.Name.Equiv c z.origin ∧
      ∃ r ∈ rs, Dns.Name.Equiv r.name c ∧ r.rclass = cls ∧ r.type.val = Dns.RRType.ns := by
  simp only [cutOk_iff, nsAt_iff]

/-- The SOA part of `Dns.ZoneStructure` in the spec's form. -/
theorem soaRR_spec {z : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR} :
    (∃ s, SoaRR z cls rs s) ↔ ∃ s ∈ rs, Dns.Name.Equiv s.name z.origin ∧ s.rclass = cls ∧
      s.type.val = Dns.RRType.soa ∧
      ∀ r ∈ rs, z.Contains r.name → r.rclass = cls → r.type.val = Dns.RRType.soa → Dns.SameRR s r := by
  simp only [soaRR_iff]

/-- The facts of `Dns.ZoneStructure`, by name. -/
@[mk_iff zoneFields_iff]
structure ZoneFields (z : Dns.Zone) (cls : Fin (2 ^ 16)) (rs : List Dns.RR) : Prop where
  origin_valid : Dns.Name.Valid z.origin
  apex_ns : ∃ r, NsAt cls rs z.origin r
  soa : ∃ s, SoaRR z cls rs s
  cuts_ok : ∀ c ∈ z.cuts, CutOk z cls rs c
  cuts_disjoint : z.cuts.Pairwise (fun a b => ¬ Dns.Name.AtOrBelow a b ∧ ¬ Dns.Name.AtOrBelow b a)
  ns_under_cut : ∀ r ∈ rs, r.rclass = cls → r.type.val = Dns.RRType.ns →
    Dns.Name.AtOrBelow r.name z.origin → ¬ Dns.Name.Equiv r.name z.origin →
    ∃ c ∈ z.cuts, Dns.Name.AtOrBelow r.name c
  nxt_unique : Dns.ZoneNxtUnique rs
  ds_at_cut : ∀ r ∈ rs, r.rclass = cls → r.type.val = 43 → ∃ c ∈ z.cuts, Dns.Name.Equiv r.name c

theorem zoneStructure_fields {z : Dns.Zone} {cls : Fin (2 ^ 16)} {rs : List Dns.RR} :
    Dns.ZoneStructure z cls rs ↔ ZoneFields z cls rs := by
  simp only [Dns.ZoneStructure, zoneFields_iff, cutOk_iff, nsAt_iff, soaRR_iff]

/-- The facts of `Dns.Wire.RRFits r`, by name. -/
@[mk_iff rrFitsFields_iff]
structure RRFitsFields (r : Dns.RR) : Prop where
  name_valid : r.name.Valid
  not_opt : r.type.val ≠ Dns.RRType.opt
  fits : Dns.Wire.RData.Fits (Dns.rdataFormat r.type.val r.rclass.val) r.rdata
  rdlen : (Dns.flatRData r.rdata).length < 2 ^ 16

theorem rrFits_iff {r : Dns.RR} : Dns.Wire.RRFits r ↔ RRFitsFields r :=
  (rrFitsFields_iff r).symm

/-- The RRs `Dns.CnameExclusive` lets share an owner with the CNAME RR `a`:
TYPE 24, 25, 30, 46 or 47, or a CNAME RR with the same data. -/
@[mk_iff cnameNeighbor_iff]
inductive CnameNeighbor (a b : Dns.RR) : Prop
  | t24 : b.type.val = 24 → CnameNeighbor a b
  | t25 : b.type.val = 25 → CnameNeighbor a b
  | t30 : b.type.val = 30 → CnameNeighbor a b
  | t46 : b.type.val = 46 → CnameNeighbor a b
  | t47 : b.type.val = 47 → CnameNeighbor a b
  | cname : b.type.val = Dns.RRType.cname → b.rdata.canon = a.rdata.canon → CnameNeighbor a b

theorem cnameExclusive_iff {rs : List Dns.RR} :
    Dns.CnameExclusive rs ↔ ∀ a ∈ rs, a.type.val = Dns.RRType.cname → ∀ b ∈ rs,
      Dns.Name.Equiv b.name a.name → b.rclass = a.rclass → CnameNeighbor a b := by
  simp only [Dns.CnameExclusive, cnameNeighbor_iff]

end DnsResponderStore
