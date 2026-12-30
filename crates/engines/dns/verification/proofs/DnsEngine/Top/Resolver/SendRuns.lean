import DnsEngine.Effect.Names.Root
import DnsEngine.Lemmas.Resolver.SentMessage

/-! # Runs that `SendsOk` allows and refuses

A query for the addresses of the root, over UDP. -/

set_option autoImplicit false

open Dns

namespace DnsResolver.Witness

/-- A host with one address, excluding port 2048, receiving 1232 octets. -/
def host : Host := ⟨[⟨2048, by decide⟩], [[192, 0, 2, 1]], 1232⟩

def own : Endpoint := ⟨[192, 0, 2, 1], ⟨4096, by decide⟩⟩
def server : Endpoint := ⟨[198, 51, 100, 2], ⟨53, by decide⟩⟩

/-- The root's address query, ID 7, offering 1232. -/
def rootQuery : Sent := ⟨7#u16, Name.flat [], 1#u16, 1#u16, some 1232#u16⟩

/-- A draw, and the query it gives. -/
theorem sends_ok : SendsOk host [.draw 7#u16 4096#u16, .sent 1 (.udp own server) rootQuery] := by
  have root : DnsQueryWire.nameOf ⟨fictionet_engine_dns.names.Name.ROOT, 1#u16, 1#u16⟩ =
      Name.flat [] := by
    unfold DnsQueryWire.nameOf
    rw [DnsEffect.Names.name_root_wire_val, DnsEffect.Names.name_root_len, List.take_replicate]
    rfl
  intro i h route s at_
  match i with
  | 1 =>
    cases at_
    refine ⟨⟨4096#u16, by simp [rootQuery], ?_⟩, ?_, query_message_ok _ _ _ root.symm rfl rfl
      ⟨[], DnsQueryWire.root_valid, root⟩ (by decide) _
      fun size same => by cases same; exact ⟨by decide, by decide⟩⟩
    · intro src dst same; cases same; rfl
    · intro src dst same; cases same
      exact ⟨Or.inr (by decide), by decide, by decide, by simp [host, own]⟩
  | 0 | _ + 2 => cases at_

/-- A query with no draw before it breaks RFC 5452 9.2. -/
theorem no_draw_refuted : ¬ SendsOk host [.sent 1 (.udp own server) rootQuery] := by
  intro ok
  obtain ⟨⟨_, drawn, -⟩, -⟩ := ok 0 _ _ _ rfl
  cases drawn

/-- A query from port 80 breaks the port range of RFC 5452 9.2, even after a draw
of that port. -/
theorem low_port_refuted :
    ¬ SendsOk host [.draw 7#u16 80#u16, .sent 1 (.udp ⟨own.addr, 80⟩ server) rootQuery] := by
  intro ok
  obtain ⟨-, source, -⟩ := ok 1 _ _ _ rfl
  exact absurd (source _ _ rfl).1 (by unfold QueryPortRange; decide)

end DnsResolver.Witness
