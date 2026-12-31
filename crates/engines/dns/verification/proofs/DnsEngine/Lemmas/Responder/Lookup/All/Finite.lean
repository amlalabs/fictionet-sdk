import DnsEngine.Lemmas.Responder.Lookup.All.Short

/-! # A query asks for finitely many records

They are records of the zones, or copies with one of finitely many names (`answer_finite`) or TTLs (`authority_finite`). -/

open fictionet_engine_dns
open DnsResponderRun DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question}

theorem rows_finite (zones : List HeldZone) : {r : Dns.RR | ∃ z ∈ zones, r ∈ z.2.2}.Finite :=
  (zones.flatMap (·.2.2)).finite_toSet.subset fun _ ⟨z, isZone, mem⟩ => List.mem_flatMap.mpr ⟨z, isZone, mem⟩

theorem answer_finite (formed : Formed zones) (start : Short qn.qname) (any : responder.write.AnyAnswer) :
    {x | (askedFor zones q qn any).answer x}.Finite := by
  have rows := rows_finite zones
  let renamed := Set.image2 (fun (r : Dns.RR) n => { r with «name» := n }) {r | ∃ z ∈ zones, r ∈ z.2.2} {n | Short n}
  have renamed_finite : renamed.Finite := rows.image2 _ short_finite
  let aliases := Set.image2 (fun (x : Dns.RR) target => { x with type := 5, rdata := .cname target }) renamed {n | Short n}
  have aliases_finite : aliases.Finite := renamed_finite.image2 _ short_finite
  refine ((rows.union renamed_finite).union aliases_finite).subset ?_
  rintro x ⟨n, z, reaches, speaks, asked⟩
  have short {m : Dns.Name} (same : Dns.Name.Equiv m n) : Short m := Short.congr (reaches.short formed start) same.symm
  cases id asked.said with
  | own mem | dname mem => exact .inl (.inl ⟨z, speaks.isZone, mem⟩)
  | wildcard mem _ _ owner copy => exact .inl (.inr ⟨_, ⟨z, speaks.isZone, mem⟩, _, short owner, copy.symm⟩)
  | @synthesized d mem made owner ttlRaw =>
    obtain ⟨-, type, rclass, _, target, -, rdata, -⟩ := id made
    refine .inr ⟨{ d with «name» := x.name }, ⟨d, ⟨z, speaks.isZone, mem⟩, x.name, short owner, rfl⟩, target,
      alias_short formed speaks.isZone asked.said type rdata, ?_⟩
    show Dns.RR.mk x.name 5 d.rclass d.ttlRaw (.cname target) = x
    rw [← rclass, ← ttlRaw, ← rdata, ← show x.type = 5 from Fin.ext type]

theorem authority_finite : {x | ∃ n, Reaches zones q qn n ∧ InAuthority zones q qn n x}.Finite := by
  have rows := rows_finite zones
  refine (rows.union (rows.image2 (fun r ttl => { r with ttlRaw := ttl }) Set.finite_univ)).subset ?_
  rintro x ⟨n, -, said⟩
  cases said with
  | negative speaks mem _ _ _ copy => exact .inr ⟨_, ⟨_, speaks.isZone, mem⟩, x.ttlRaw, trivial, copy.symm⟩
  | referral isZone _ mem => exact .inl ⟨_, isZone, mem⟩

end DnsResponderFull
