import DnsEngine.Lemmas.Resolver.FlatName
import DnsEngine.Top.Resolver.LookupShows

/-! # A fault does not depend on the letters of the query -/

open Dns Dns.Resolver

set_option autoImplicit false

namespace DnsResolver

variable {q : Question} {m : Message} {n n' : Name} {s s' : Sent}

private theorem reached_recased {answers : List RR} {cls : Fin (2 ^ 16)} {v : Name}
    (same : Name.Equiv n n') (reached : AnswerName { q with qname := n } answers cls v) :
    AnswerName { q with qname := n' } answers cls v := by
  induction reached with
  | question v at_ => exact .question v (at_.trans same)
  | cname a t member class_ kind data _ notAlias notAny ih =>
    exact .cname a t member class_ kind data ih notAlias notAny
  | equiv _ _ _ same' ih => exact .equiv _ _ ih same'

private theorem Fault.recased (valid : n.Valid) (asks : s.qname = n.flat) (asks' : s'.qname = n'.flat)
    (same : Name.Equiv n n') (well : ¬ RefusesEdns s' m) (fault : Fault q s m) : Fault q s' m := by
  obtain ⟨_, is_, whole, other, -, cause⟩ := fault
  obtain rfl := flat_valid valid (is_.symm.trans asks)
  refine ⟨n', asks', whole, other, well, cause.imp_right (.imp ?_ ?_)⟩
  · refine fun ⟨notAlias, notAny, odd⟩ => ⟨notAlias, notAny, odd.imp ?_ ?_⟩
    · exact mt fun one a isA b isB kind kind' class_ class' reached =>
        one a isA b isB kind kind' class_ class' (reached_recased same reached)
    · exact fun ⟨a, isA, b, isB, holds, rest⟩ =>
        ⟨a, isA, b, isB, ⟨reached_recased same holds.1, holds.2⟩, rest⟩
  · refine fun ⟨nothing, rest⟩ => ⟨fun ⟨a, isA, holds⟩ => nothing ⟨a, isA, holds.imp ?_ ?_⟩, rest⟩
    · exact fun holds => ⟨reached_recased same.symm holds.1, holds.2⟩
    · exact fun ⟨link, at_⟩ => ⟨link, at_.trans same.symm⟩

/-- Two queries for one name, whose EDNS the reply does not refuse, have a fault together. -/
theorem fault_recased (valid : n.Valid) (valid' : n'.Valid) (asks : s.qname = n.flat)
    (asks' : s'.qname = n'.flat) (same : Name.Equiv n n') (well : ¬ RefusesEdns s m)
    (well' : ¬ RefusesEdns s' m) : Fault q s m ↔ Fault q s' m :=
  ⟨.recased valid asks asks' same well', .recased valid' asks' asks same.symm well⟩

end DnsResolver
