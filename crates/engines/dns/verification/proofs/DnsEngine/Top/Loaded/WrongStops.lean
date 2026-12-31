import DnsEngine.Top.Loaded.Stops
import DnsEngine.Top.Loaded.WrongStream

/-! # Servers that ask for room without need

One whole query is in the stream, the reply to it has 29 octets, and `buffer` has 512. Each server below leaves the query there.

* It asks for 100 octets of `out` (`out_refuted`).
* It asks for a `buffer` of 100 octets (`buffer_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongStops

open Example WrongStream

/-- Its replies have 29 octets, in any buffer, and `serve` stops at once. -/
def server (stop : responder.stream.Stop) : Calls Unit :=
  { WrongStream.server 0#usize stop [] with answer := fun _ _ _ _ _ => ok (.Reply 29#usize, (), octets (List.replicate 29 0)) }

theorem length_of {stop : responder.stream.Stop} {s : Unit} {asked : Slice U8} {room : Nat} {reply : Dns.Bytes}
    (comes : SaysTo (server stop) loads 0 s room .Never asked (some reply)) : reply.length = 29 := by
  generalize isReply : some reply = said at comes
  cases comes with
  | silent => cases isReply
  | answer _ answer =>
    simp only [server, ok.injEq, Prod.mk.injEq, responder.Outcome.Reply.injEq] at answer
    obtain ⟨rfl, -, rfl⟩ := answer
    cases isReply
    decide +kernel
  | failure _ answer => cases DnsEffect.Lib.ok_inj answer

theorem needs_of {stop : responder.stream.Stop} (asks : AsksForWhatItNeeds (server stop)) :
    ∃ s asked, NeedsRoom (server stop) loads 0 s 512 .Never asked stop := by
  obtain ⟨buffer, isBuffer, long⟩ := a_buffer
  obtain ⟨s, asked, -, -, -, needs⟩ := asks (loads := loads) (limits := Example.room) (udp := 0) (s := ())
    (.record (.zone (.made (s := ()) trivial) origin_ok (s' := ()) rfl) (List.mem_singleton_self _) origin_ok rfl)
    (rustSlice_octets (Dns.tcpFrame query)) isBuffer isBuffer (ask := .Never) rfl query
    (congrArg List.head? left_whole)
  exact ⟨s, asked, long ▸ needs⟩

theorem out_refuted : ¬ AsksForWhatItNeeds (server (.OutFull 100#usize)) := fun asks => by
  obtain ⟨_, _, _, comes, is⟩ := needs_of asks
  rw [length_of comes] at is
  exact absurd is (by decide)

theorem buffer_refuted : ¬ AsksForWhatItNeeds (server (.BufferFull 100#usize)) := fun asks => by
  obtain ⟨_, _, ⟨_, comes, is⟩, -⟩ := needs_of asks
  rw [length_of comes] at is
  exact absurd is (by decide)

end DnsLoaded.WrongStops
