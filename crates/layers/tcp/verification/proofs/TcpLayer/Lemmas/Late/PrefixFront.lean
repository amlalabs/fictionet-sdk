import TcpProtoSpec.Progress

/-! # The log up to an event is a front of the log -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerLate

theorem withPrefix_front : ∀ {p : List Event} {pe : List Event × Event}, pe ∈ withPrefix p →
    pe.1 ++ [pe.2] <+: p := by
  suffices all : ∀ (l acc : List Event) (pe : List Event × Event), pe ∈ withPrefixAux acc l →
      pe.1 ++ [pe.2] <+: acc ++ l from
    fun {p pe} member => all p [] pe member
  intro l
  induction l with
  | nil => intro _ _ member; cases member
  | cons e rest ih =>
    intro acc pe member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨rest, by rw [List.append_assoc, List.singleton_append]⟩
    · have := ih (acc ++ [e]) pe member
      rwa [List.append_assoc, List.singleton_append] at this

end TcpLayerLate
