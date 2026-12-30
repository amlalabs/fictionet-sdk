import DnsEngine.Effect.Responder.Build

/-! # A server that `Builder::build` makes starts a run of the top theorem

`owned_responder_meets_rfc` speaks of every server `Builder::build_in` makes
on tables from an allocator, which are lawful. `build_starts` says that `build`
makes no other. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRun

/-- `Builder::build_in` makes the server that `Builder::build` made. -/
theorem build_starts {A : Type} {clA : core.clone.Clone A} {b : responder.builder.Builder A} {s}
    (run : responder.builder.Builder.build clA b = ok (.Ok s)) :
    ∃ arenas, responder.builder.Builder.build_in
      (responder.owned.Owned.Insts.Fictionet_engine_dnsResponderMemoryBlockZoneRowABlockRecordRowABlockBlockedRowABlockU8ABlockU8ABlockRecordA
        A) b arenas = ok (.Ok s) := by
  obtain ⟨_, -, refused⟩ | ⟨_, -, refused | ⟨arenas, -, made⟩⟩ := DnsEffect.Responder.build_cases run
  · cases refused
  · cases refused
  · exact ⟨arenas, made⟩

end DnsResponderRun
