import DhcpEngine.Lemmas.Server.Reply.Cfg
import DhcpEngine.Lemmas.Server.Reply.Msg
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEngine.Effect.Server.Table.SpanIsKey
import DhcpEngine.Lemmas.Server.Select.Pick

/-! # The table lookups of the selection (`crates/engines/dhcp/src/server/select.rs`)

Each lookup of `select.rs` is the spec's first-row lookup of the same table
(`specCfg`): `explicit_pick` is `explicit`, `client_pick` is `perClient`
on the client's scoped key, `class_pick` is `perClass` of the request's
vendor class, `subnet_pick` is `perSubnet` of the client's subnet, and
`stored_pick` is the binding's `param` (`paramsOf`, but for T1 and T2). The value a pick
holds is `pickBytes`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg

namespace DhcpServerPicks

theorem oct_beq (a b : U8) : (oct a == oct b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨DhcpServerReplyMsg.oct_inj, fun h => h ▸ rfl⟩

/-- `config::octets` of a span inside the arena. -/
theorem octets_spec (arena : Slice U8) (sp : server.config.Span) (h : SpanIn arena sp) :
    ∃ s, server.config.octets arena sp = ok s ∧ s.val = spanList arena.val sp :=
  DhcpServerEffect.octets_eq arena sp h

/-- `same_octets`: the two slices hold the same octets. -/
theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) :=
  DhcpServerEffect.same_octets_eq a b

/-- `span_is_key`: the configured identity is the client's. -/
theorem span_is_key_spec (arena : Slice U8) (sp : server.config.KeySpan) (k : server.Key)
    (hin : SpanIn arena sp.octets) (hk : k.length.val ≤ 255) :
    server.table.span_is_key arena sp k = ok (keySpanOf arena.val sp == keyOf k) :=
  DhcpServerEffect.span_is_key_eq arena sp k hin hk

end DhcpServerPicks
