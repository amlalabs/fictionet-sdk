import DnsEngine.Lemmas.Responder.Lookup.Negative.Base

/-! # `Inv`, `AInv` and `Keeps` by field

`Inv.rows` and `AInv.rows` are existentials over `InvRows` and `AInvRows`, and
`Keeps` an existential over the arenas a step rewrites. Proofs read and
build them here, by name: the rows a reply stands for (`Inv.built`), their
provenance (`Inv.allFrom`), the sections still open (`Inv.open_`), the
answer section (`AInv.an_eq`), and the server lengths a step keeps
(`Keeps.zones_len`); `AInv.ofInv` builds `AInv` back. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupBuilt DnsResponderLookupFrame

variable {M Z R B O S X : Type}

namespace DnsResponderLookupBuilt

/-- A reply with `Inv` stands for a list of rows. -/
theorem Inv.built {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) : ∃ L, Built MI s rp L := by
  obtain ⟨L, hR302⟩ := h.rows; have hb := hR302.built
  exact ⟨L, hb⟩

/-- Every RR the rows of a reply with `Inv` stand for comes from the zones. -/
theorem Inv.allFrom {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) {L : Secs} (hb : Built MI s rp L) : AllFrom held L := by
  obtain ⟨L', hR403⟩ := h.rows; have hb' := hR403.built; have hf := hR403.allFrom
  rw [DnsResponderLookupNegative.built_unique hb hb']; exact hf

/-- The sections after `ph` of a reply with `Inv` are still empty. -/
theorem Inv.open_ {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) {L : Secs} (hb : Built MI s rp L) : L.Open ph := by
  obtain ⟨L', hR404⟩ := h.rows; have hb' := hR404.built; have ho := hR404.isOpen
  rw [DnsResponderLookupNegative.built_unique hb hb']; exact ho

end DnsResponderLookupBuilt

namespace DnsResponderLookupNegative

/-- The answer section of every row list the reply stands for is `A`. -/
theorem AInv.an_eq {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) {L : Secs} (hb : Built MI s rp L) :
    L.an = A := by
  obtain ⟨L', r⟩ := h.rows
  rw [built_unique hb r.built]; exact r.an

/-- `AInv` from `Inv` and the answer section of the rows the reply stands for. -/
theorem AInv.ofInv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : Inv MI config held ph s rp) (hA : ∀ L, Built MI s rp L → L.an = A) :
    AInv MI config held ph A s rp := by
  obtain ⟨L, hR303⟩ := h.rows; have hb := hR303.built; have hf := hR303.allFrom; have ho := hR303.isOpen
  exact AInv.ofRows h.good h.data { built := hb, allFrom := hf, isOpen := ho, an := hA L hb }

end DnsResponderLookupNegative
