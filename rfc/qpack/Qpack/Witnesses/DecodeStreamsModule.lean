module

public import Qpack.Facts.ProtoSpec
public import Qpack.Spec.DecodeStreams

section

@[expose] public section

namespace Qpack
/-- Section 4.2: one stream of each type is fine; a second encoder stream, a
closure, or a request to close is not. -/
example : EndpointStreamActionsOk [.open .encoder, .open .decoder] := by
  refine ⟨?_, ?_, ?_⟩ <;> intro k <;> cases k <;> decide
example : ¬ EndpointStreamActionsOk [.open .encoder, .open .encoder] := by
  rintro ⟨h, _, _⟩; exact absurd (h .encoder) (by decide)
example : ¬ EndpointStreamActionsOk [.open .encoder, .close .encoder] := by
  rintro ⟨_, h, _⟩; exact h .encoder (by decide)
example : ¬ EndpointStreamActionsOk [.requestClose .decoder] := by
  rintro ⟨_, _, h⟩; exact h .decoder (by decide)

end Qpack

end
