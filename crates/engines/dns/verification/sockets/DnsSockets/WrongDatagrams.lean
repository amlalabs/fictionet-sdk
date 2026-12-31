import DnsSockets.Datagrams

/-! # What `AnswersDatagrams` refuses

The server here has a reply for each query, the first octet of it, and none for a message that is no query. Two clients, `a` and `b`, each send
a query, and `a` sends a message that is no query too. Refused are the programs that

* send the reply to the other client (`other_client_refuted`), or on another socket (`other_socket_refuted`);
* read a query, send nothing, and read on, whether what they read next is a query (`lost_refuted`) or not (`lost_before_no_query_refuted`);
* send a reply twice (`twice_refuted`), send one that has no query (`unasked_refuted`), or cut it (`cut_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsLoaded
open StackAccept (ProgramCall Records)
open fictionet_stack.sockets (UdpHandle)
open fictionet_stack.sockets.udp (UdpTo)

set_option autoImplicit false

namespace DnsSockets.WrongDatagrams

open Classical in
/-- A server that has the first octet of each query for its reply. -/
noncomputable def server : Calls Unit where
  New _ _ _ := True
  addZone _ _ := ok (.Ok 0#usize, ())
  addRecord _ _ _ := ok (.Ok (), ())
  block _ _ := ok (.Ok (), ())
  answer _ _ query _ _ := ok (if IsQuery (wireOf query.val) then .Reply 1#usize else .Dropped, (), query)
  answerTruncated _ _ out _ := ok (.Dropped, (), out)
  serve _ _ out buffer _ := ok ({ consumed := 0#usize, written := 0#usize, stop := .Incomplete }, (), out, buffer)

def service : Service := { udp := fun _ => True, tcp := fun _ => False, udpRoom := 512, tcpRoom := 512 }

open Classical in
/-- What it says to `query`. -/
noncomputable def replyTo (query : List U8) : Option (List U8) := if IsQuery (wireOf query) then some (query.take 1) else none

variable {limits : responder.Limits} {udp : Nat} {loads : Loads} {calls : List ProgramCall} {r : Records}

theorem says_replyTo {room : Nat} {query : List U8} {reply : Option (List U8)} (is : SaysToDatagram server limits udp loads room query reply) :
    reply = replyTo query := by
  cases is with
  | noQuery silent => rw [replyTo, ite_eq_right silent]
  | reply _ is _ ran | noRoom _ is _ _ ran =>
    subst is
    simp only [server, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨outcome, -, rfl⟩ := ran
    split at outcome <;> cases outcome
    all_goals exact (ite_eq_left ‹_›).symm

/-- What the statement asks of the calls, with the replies of this server. -/
theorem sent_of (answers : AnswersDatagrams server service limits udp loads calls r) :
    let queries := calls.filterMap (queryOf service)
    let owed := queries.filterMap fun query => (replyTo query.data).map fun reply => { query with data := reply }
    calls.filterMap (sentBy service) = owed ∨ calls.filterMap (sentBy service) = owed.dropLast ∧
      (∃ call ∈ calls.getLast?, (queryOf service call).isSome) ∧ ∃ query ∈ queries.getLast?, (replyTo query.data).isSome := by
  obtain ⟨said, are, sent⟩ := answers.replies
  obtain rfl : said = (calls.filterMap (queryOf service)).map fun query => replyTo query.data := by
    refine (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.mpr (are.imp fun _ _ is => ?_)).symm
    exact (says_replyTo is).symm
  rw [List.zip, List.zipWith_map_right, List.zipWith_self, List.filterMap_map, List.getLast?_map] at sent
  refine sent.imp_right fun ⟨sent, justRead, _, last, reply⟩ => ⟨sent, justRead, ?_⟩
  obtain ⟨query, isLast, rfl⟩ := Option.mem_map.mp last
  exact ⟨query, isLast, reply⟩

def a : UdpTo := { remote := { address := .V4 (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8]), port := 1024#u16 }, «local» := none }
def b : UdpTo := { a with remote := { a.remote with port := 1025#u16 } }
def one : UdpHandle := { row := 0#u32, tag := 1#u64 }
def two : UdpHandle := { row := 1#u32, tag := 1#u64 }

/-- Two queries, with the IDs 256 and 512. -/
def first : List U8 := 1#u8 :: List.replicate 11 0#u8
def second : List U8 := 2#u8 :: List.replicate 11 0#u8

/-- The program reads `data`, which came from `from_`. -/
def reads (data : List U8) (from_ : UdpTo) : ProgramCall := .udpTaken one 512 (.Ok (data, from_))
/-- It sends `data`, and the stack accepts it. -/
def sends (data : List U8) (to_ : UdpTo) (socket : UdpHandle := one) : ProgramCall := .udpSend socket data to_ (.Ok ())

theorem first_reply : replyTo first = some [1#u8] := ite_eq_left (by unfold IsQuery; decide +kernel)
theorem second_reply : replyTo second = some [2#u8] := ite_eq_left (by unfold IsQuery; decide +kernel)
theorem no_reply : replyTo [] = none := ite_eq_right (by unfold IsQuery; decide +kernel)

theorem other_client_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, sends [1#u8] b] r := fun answers => by
  simpa [List.filterMap_cons, reads, sends, queryOf, sentBy, service, first_reply, a, b] using sent_of answers

theorem other_socket_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, sends [1#u8] a two] r := fun answers => by
  simpa [List.filterMap_cons, reads, sends, queryOf, sentBy, service, first_reply, one, two] using sent_of answers

theorem lost_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, reads second b, sends [2#u8] b] r :=
  fun answers => by simpa [List.filterMap_cons, reads, sends, queryOf, sentBy, service, first_reply, second_reply, a, b] using sent_of answers

/-- What the program read last has no reply, so none may be missing. -/
theorem lost_before_no_query_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, reads [] a] r := fun answers => by
  simpa [List.filterMap_cons, reads, queryOf, sentBy, service, first_reply, no_reply] using sent_of answers

/-- The program read a query and then did something else, so its reply may not be missing. -/
theorem lost_before_other_call_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, .routesApplied] r := fun answers => by
  simpa [List.filterMap_cons, reads, queryOf, sentBy, service, first_reply] using sent_of answers

theorem twice_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, sends [1#u8] a, sends [1#u8] a] r :=
  fun answers => by simpa [List.filterMap_cons, reads, sends, queryOf, sentBy, service, first_reply] using sent_of answers

theorem unasked_refuted : ¬ AnswersDatagrams server service limits udp loads [reads [] a, sends [1#u8] a] r := fun answers => by
  simpa [List.filterMap_cons, reads, sends, queryOf, sentBy, service, no_reply] using sent_of answers

theorem cut_refuted : ¬ AnswersDatagrams server service limits udp loads [reads first a, sends [] a] r := fun answers => by
  simpa [List.filterMap_cons, reads, sends, queryOf, sentBy, service, first_reply] using sent_of answers

end DnsSockets.WrongDatagrams
