import DnsEngine.Top.Loaded.Returns
import DnsEngine.Top.Loaded.Example

/-! # What `ReturnsFromEveryQuery` refuses

Each server below drops every message, which returns (`dropping_returns`), but for one: a query whose name is a pointer to itself. A call with
that query never returns, or stops with a panic. It is enough that one of the two calls does so. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongReturns

open Example

/-- `answer` ends as `answering` says of the query, and `serve` as `serving` says of the stream. -/
def server (answering serving : Slice U8 → Result Unit) : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (.Ok (), ())
  block _ _ := ok (.Ok (), ())
  answer _ _ query out _ := do
    answering query
    ok (.Dropped, (), out)
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ stream out buffer _ := do
    serving stream
    ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

theorem dropping_returns : ReturnsFromEveryQuery (server (fun _ => ok ()) fun _ => ok ()) where
  answer _ _ _ _ _ _ _ := by simp [server]
  serve _ _ _ _ _ _ _ _ := by simp [server]

/-- A query for the addresses of a name that is a pointer to its own first octet. -/
def loop : Dns.Bytes := [0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xC0, 12, 0, 1, 0, 1]

/-- The call ends as `ends` if it is given `bytes`, and returns for all other octets. -/
def forOctets (bytes : Dns.Bytes) (ends : Result Unit) (message : Slice U8) : Result Unit :=
  if wireOf message.val = bytes then ends else ok ()

theorem for_octets {bytes : Dns.Bytes} (short : bytes.length ≤ 512) (ends : Result Unit) : forOctets bytes ends (octets bytes) = ends := by
  rw [forOctets, wireOf_octets, List.take_of_length_le short, ite_eq_left rfl]

theorem answer_refuted {ends : Result Unit} (never : ends ≠ ok ()) : ¬ ReturnsFromEveryQuery (server (forOctets loop ends) fun _ => ok ()) := by
  intro returns
  obtain ⟨_, isOut, _⟩ := a_buffer
  obtain ⟨_, call⟩ := returns.answer (.made (limits := room) (udp := 0) (s := ()) trivial) .Udp .Never (rustSlice_octets loop) isOut
  simp only [server, for_octets (show loop.length ≤ 512 by decide)] at call
  exact never (Library.bind_eq_ok.mp call).choose_spec.1

theorem serve_refuted {ends : Result Unit} (never : ends ≠ ok ()) :
    ¬ ReturnsFromEveryQuery (server (fun _ => ok ()) (forOctets (Dns.tcpFrame loop) ends)) := by
  intro returns
  obtain ⟨_, isOut, _⟩ := a_buffer
  obtain ⟨_, call⟩ := returns.serve (.made (limits := room) (udp := 0) (s := ()) trivial) .Never (rustSlice_octets (Dns.tcpFrame loop)) isOut isOut
  simp only [server, for_octets (show (Dns.tcpFrame loop).length ≤ 512 by decide)] at call
  exact never (Library.bind_eq_ok.mp call).choose_spec.1

theorem endless_answer_refuted : ¬ ReturnsFromEveryQuery (server (forOctets loop div) fun _ => ok ()) :=
  answer_refuted (by simp)

theorem panic_in_answer_refuted : ¬ ReturnsFromEveryQuery (server (forOctets loop (fail .panic)) fun _ => ok ()) :=
  answer_refuted (by simp)

theorem endless_serve_refuted : ¬ ReturnsFromEveryQuery (server (fun _ => ok ()) (forOctets (Dns.tcpFrame loop) div)) :=
  serve_refuted (by simp)

theorem panic_in_serve_refuted : ¬ ReturnsFromEveryQuery (server (fun _ => ok ()) (forOctets (Dns.tcpFrame loop) (fail .panic))) :=
  serve_refuted (by simp)

end DnsLoaded.WrongReturns
