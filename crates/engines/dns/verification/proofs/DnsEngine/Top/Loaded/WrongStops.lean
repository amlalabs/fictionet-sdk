import DnsEngine.Top.Loaded.Stops
import DnsEngine.Top.Loaded.WrongStream

/-! # Servers that ask for room without need

One whole query is in the stream, the reply to it has 29 octets, `out` is empty, and `buffer` has 50 octets. Each server below leaves the query
there. `KeepsEveryQuery` allows both lengths (`out_allowed`, `buffer_allowed`): each is longer than what there is, and a reply may be that long.

* It asks for 40 octets of `out`, where 31 are enough (`out_refuted`).
* It asks for a `buffer` of 100 octets, where the one it has is long enough (`buffer_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongStops

open Example WrongStream

/-- Its replies have 29 octets, and `serve` stops at once. -/
def server (stop : responder.stream.Stop) : Calls Unit :=
  { WrongStream.server 0#usize stop [] with answer := fun _ _ _ out _ => ok (.Reply 29#usize, (), out) }

/-- `KeepsEveryQuery` has nothing against the first server here. -/
theorem out_allowed : Left loads 0 (wireOf (stream.val.drop 0)) 0 50 .Never (.OutFull 40#usize) :=
  ⟨by rw [left_whole]; simp, by decide, by decide⟩

/-- Nor against the second. -/
theorem buffer_allowed : Left loads 0 (wireOf (stream.val.drop 0)) 0 50 .Never (.BufferFull 100#usize) :=
  ⟨by rw [left_whole]; simp, by decide, by decide⟩

theorem length_of {stop : responder.stream.Stop} {s : Unit} {asked : Slice U8} {room : Nat} {reply : Dns.Bytes} (enough : 29 ≤ room)
    (comes : SaysTo (server stop) loads 0 s room .Never asked (some reply)) : reply.length = 29 := by
  generalize isReply : some reply = said at comes
  cases comes with
  | silent => cases isReply
  | answer isRoom answer =>
    simp only [server, ok.injEq, Prod.mk.injEq, responder.Outcome.Reply.injEq] at answer
    obtain ⟨rfl, -, rfl⟩ := answer
    cases isReply
    simpa [wireOf] using enough.trans isRoom.ge
  | failure _ answer => cases DnsEffect.Lib.ok_inj answer

theorem needs_of {stop : responder.stream.Stop} (asks : AsksForWhatItNeeds (server stop)) :
    ∃ s asked, NeedsRoom (server stop) loads 0 s 50 .Never asked stop := by
  obtain ⟨s, asked, -, -, -, needs⟩ := asks (loads := loads) (limits := Example.room) (udp := 0) (s := ())
    (.record (.zone (.made (s := ()) trivial) origin_ok (s' := ()) rfl) (List.mem_singleton_self _) origin_ok rfl)
    (rustSlice_octets (Dns.tcpFrame query)) (rustSlice_octets []) (rustSlice_octets (List.replicate 50 0)) (ask := .Never) rfl query
    (congrArg List.head? left_whole)
  exact ⟨s, asked, by simpa [octets_length] using needs⟩

theorem out_refuted : ¬ AsksForWhatItNeeds (server (.OutFull 40#usize)) := fun asks => by
  obtain ⟨_, _, _, comes, is⟩ := needs_of asks
  rw [length_of (by decide) comes] at is
  exact absurd is (by decide)

theorem buffer_refuted : ¬ AsksForWhatItNeeds (server (.BufferFull 100#usize)) := fun asks => by
  obtain ⟨_, _, ⟨_, comes, is⟩, -⟩ := needs_of asks
  rw [length_of (by decide) comes] at is
  exact absurd is (by decide)

end DnsLoaded.WrongStops
