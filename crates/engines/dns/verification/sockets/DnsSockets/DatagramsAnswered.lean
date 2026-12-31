import DnsEngine.Top.Loaded.EngineReplies
import DnsSockets.DatagramsAccepted
import DnsSockets.ProgramKept
import StackProofs.Top.Accept.Final

/-! # The documented program answers the datagrams that it reads

`DatagramsKept` is what holds after every call of the program: each query has what the server said to it, and the replies are sent, but for the
one that the program sends next. That is so by the rules of the program and what is known of `answer` (`RepliesToEveryQuery`). The replies on
UDP's record are those of `DatagramsAccepted.lean`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsLoaded
open StackAccept (ProgramCall Step)

set_option autoImplicit false

namespace DnsSockets

variable {S : Type} {server : Calls S} {service : Service} {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}
  {steps : List Step} {doing : Doing S}

/-- The reply that the program sends next. -/
def owed : Next → List OnSocket
  | .reply socket octets to_ => [⟨socket, octets, to_⟩]
  | _ => []

/-- The replies to `queries`, of which `said` has the data. -/
def repliesTo (queries : List OnSocket) (said : List (Option (List U8))) : List OnSocket :=
  (queries.zip said).filterMap fun x => x.2.map fun reply => { x.1 with data := reply }

/-- What holds after the calls `calls`, when the program is at `next`. -/
structure DatagramsKept (server : Calls S) (service : Service) (limits : responder.Limits) (udp : Nat) (loads : Loads) (calls : List ProgramCall)
    (next : Next) : Prop where
  replies : ∃ said, List.Forall₂ (fun query reply => SaysToDatagram server limits udp loads service.udpRoom query.data reply)
      (calls.filterMap (queryOf service)) said ∧
    calls.filterMap (sentBy service) ++ owed next = repliesTo (calls.filterMap (queryOf service)) said ∧
    (owed next ≠ [] → (∃ call ∈ calls.getLast?, (queryOf service call).isSome) ∧ ∃ reply ∈ said.getLast?, reply.isSome)
  onDns : ∀ sent ∈ owed next, service.udp sent.socket

/-- A call that reads no query and sends no reply leaves all as it was, and the program owes no more than before. -/
theorem DatagramsKept.other {calls : List ProgramCall} {next next' : Next} {call : ProgramCall}
    (kept : DatagramsKept server service limits udp loads calls next) (reads : queryOf service call = none) (sends : sentBy service call = none)
    (none_ : owed next = []) (none' : owed next' = []) : DatagramsKept server service limits udp loads (calls ++ [call]) next' where
  replies := by simpa [reads, sends, none_, none'] using kept.replies
  onDns := by simp [none']

/-- A call that reads a query, to which the server says `reply`. -/
theorem DatagramsKept.read {calls : List ProgramCall} {next : Next} {call : ProgramCall} {query : OnSocket} {reply : Option (List U8)}
    (kept : DatagramsKept server service limits udp loads calls .free) (reads : queryOf service call = some query)
    (sends : sentBy service call = none) (mine : service.udp query.socket)
    (is : SaysToDatagram server limits udp loads service.udpRoom query.data reply)
    (then_ : owed next = (reply.map fun reply => { query with data := reply }).toList) :
    DatagramsKept server service limits udp loads (calls ++ [call]) next where
  replies := by
    obtain ⟨said, are, sent, -⟩ := kept.replies
    refine ⟨said ++ [reply], ?_, ?_, fun owes => ⟨⟨call, by simp, by simp [reads]⟩, reply, by simp, ?_⟩⟩
    · simpa [reads] using List.rel_append are (.cons is .nil)
    · rw [repliesTo] at sent
      cases reply <;> simp_all [repliesTo, owed, List.zip_append are.length_eq]
    · cases reply <;> simp_all
  onDns := by cases reply <;> simp_all

/-- **After every call of the documented program** the server has the same loads, and the datagrams that were read are answered. -/
theorem datagrams_kept (answers : RepliesToEveryQuery server) (given_ : Given server limits udp loads s)
    (follows : Follows (Documented server service) ⟨s, .free, []⟩ steps doing) :
    Given server limits udp loads doing.server ∧ DatagramsKept server service limits udp loads (steps.map (·.call)) doing.next := by
  induction follows with
  | nil => exact ⟨given_, ⟨[], .nil, rfl, nofun⟩, nofun⟩
  | next _ may ih =>
    obtain ⟨loaded, kept⟩ := ih
    refine ⟨may.loads loaded, ?_⟩
    rw [List.map_append, List.map_singleton]
    generalize StackAccept.Step.call _ = call at may ⊢
    cases may with
    | query mine _ _ long ran =>
      exact kept.read (ite_eq_left mine) rfl mine (.reply loaded rfl long ran) rfl
    | noReply mine isQuery isOut long ran none_ =>
      refine kept.read (reply := none) (ite_eq_left mine) rfl mine ?_ rfl
      cases answers (reached_of_given loaded) isQuery isOut ran with
      | dropped silent => exact .noQuery silent
      | reply => exact absurd rfl (none_ _)
      | noRoom _ short => exact .noRoom loaded rfl long (long ▸ short) ran
      | missing _ asked => cases asked
    | reply =>
      obtain ⟨said, are, sent, -⟩ := kept.replies
      exact ⟨⟨said, by simpa [List.filterMap_cons, queryOf] using are,
        by simpa [List.filterMap_cons, owed, sentBy, queryOf, kept.onDns _ (List.mem_singleton_self _)] using sent, nofun⟩, nofun⟩
    | serve => exact kept.other rfl rfl rfl (by split <;> rfl)
    | elsewhere other =>
      refine kept.other ?_ ?_ rfl rfl <;> cases call <;> simp_all [Elsewhere, queryOf, sentBy]
      all_goals split <;> simp_all
    | _ => exact kept.other rfl rfl rfl rfl

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- **Over UDP the documented program answers every query that it reads**, on the server and on the stack that run. -/
theorem datagrams_answered (hlaw : DnsResponderArena.MemoryLawful MI) : DatagramsAnswered (engine MI) (Documented (engine MI)) := by
  obtain ⟨o, meets⟩ := StackAccept.programMeetsRfc
  refine ⟨o, fun p _ start _ _ calls => ?_⟩
  obtain ⟨settings, steps, made, shown, g, r, replay⟩ := meets p start calls
  refine ⟨settings, steps, g, r, made, shown, replay, fun service _ _ _ _ doing given_ follows => ⟨?_, accepted_on_record service replay⟩⟩
  obtain ⟨-, ⟨said, are, sent, justRead⟩, -⟩ := datagrams_kept (engine_replies hlaw) given_ follows
  refine ⟨said, are, ?_⟩
  change _ = repliesTo _ said ∨ _ = (repliesTo _ said).dropLast ∧ _
  cases next : doing.next with
  | reply => exact .inr ⟨by rw [← sent, next, owed, List.dropLast_concat], justRead (by simp [next, owed])⟩
  | _ => exact .inl (by simpa [next, owed] using sent)

end DnsSockets
