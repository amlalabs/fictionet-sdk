import DnsMessage

/-! # The events of one section, as a list

`QuestionsMatch` and `RecordsMatch` compare a run of events with the entries of one section.
Here each is the list of its questions or records, entry by entry. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

set_option autoImplicit false

namespace DnsMessage

theorem QuestionsMatch.list {msg : Slice U8} : ∀ {events questions}, QuestionsMatch msg events questions →
    ∃ asked, events = asked.map .Question ∧
      List.Forall₂ (fun event question => QuestionsMatch msg [.Question event] [question]) asked questions
  | [], [], _ => ⟨[], rfl, .nil⟩
  | .Question event :: _, _ :: _, ⟨kind, «class», ordered, within, decoded, rest⟩ => by
    obtain ⟨asked, rfl, each⟩ := QuestionsMatch.list rest
    exact ⟨event :: asked, rfl, .cons ⟨kind, «class», ordered, within, decoded, trivial⟩ each⟩

theorem RecordsMatch.list {msg : Slice U8} {part : dns_message.Section} :
    ∀ {events records}, RecordsMatch msg part events records →
    ∃ kept, events = kept.map (.Record part) ∧
      List.Forall₂ (fun event record => RecordsMatch msg part [.Record part event] [record]) kept records
  | [], [], _ => ⟨[], rfl, .nil⟩
  | .Record _ event :: _, .rr _ :: _, ⟨rfl, plain, kind, «class», ttl, located, rest⟩ => by
    obtain ⟨kept, rfl, each⟩ := RecordsMatch.list rest
    exact ⟨event :: kept, rfl, .cons ⟨rfl, plain, kind, «class», ttl, located, trivial⟩ each⟩
  | .Record _ event :: _, .opt _ :: _, ⟨rfl, add, kind, size, code, version, ok_, z, options, rest⟩ => by
    obtain ⟨kept, rfl, each⟩ := RecordsMatch.list rest
    exact ⟨event :: kept, rfl, .cons ⟨rfl, add, kind, size, code, version, ok_, z, options, trivial⟩ each⟩

end DnsMessage
