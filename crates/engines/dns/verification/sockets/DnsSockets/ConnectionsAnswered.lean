import DnsEngine.Top.Loaded.EngineCounts
import DnsEngine.Top.Loaded.EngineServes
import DnsEngine.Top.Loaded.Keeps
import DnsSockets.ConnectionKept
import StackProofs.OnePair.Delivers
import StackProofs.Top.Accept.SendsWhatFits

/-! # The documented program answers the connections that it serves

Along the run of both programs, a call of the server's program is one of `At.next`, and a call of the client's writes behind what it wrote
before. What `peek_slice` shows is what the client wrote (`ReadsWhatWasWritten`), and what `send` takes is what `status` had room for
(`TakesWhatFits`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsLoaded
open Machines.Streams (Side)
open StackAccept (RunStepOf Step TakesWhatFits)
open StackAccept.OnePair
open fictionet_stack.sockets (TcpHandle)

set_option autoImplicit false

namespace DnsSockets

variable {S : Type} {server : Calls S} {service : Service} {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}

/-- What a program is shown behind what it took are the octets that come next. -/
theorem shown_next {seen : List (Option U8)} {octets asked : List U8} (start : StartOf (seen ++ octets.map some) asked) :
    octets <+: asked.drop seen.length := by
  refine List.prefix_iff_getElem?.mpr fun i inside => ?_
  rw [List.getElem?_drop]
  exact start.2 _ _ (by simp [inside])

/-- After every call of the run, from the call `from_` on. -/
theorem connection_kept (says_ : ServesWhatItAnswers server) (keeps : KeepsEveryQuery server) (counts : CountsWhatIsThere server) {run : Run}
    {host : Side → Host} {conn : Side → Conn} (reads : ReadsWhatWasWritten run host conn) {e : Side} (fits : TakesWhatFits (callsOf run e))
    (loaded : Given server limits udp loads s) {socket : TcpHandle} (mine : service.tcp socket) {from_ to_ : Nat} (le : from_ ≤ to_)
    (within : to_ ≤ run.length) (one : OnOneSocket (host e) (conn e) socket from_ to_)
    (nothing : written run e (host e) (conn e) from_ = []) (none_ : taken run e (host e) (conn e) from_ = []) :
    ∀ {doing}, Follows (Documented server service) ⟨s, .free, []⟩ (callsOf ((run.take to_).drop from_) e) doing →
      Given server limits udp loads doing.server ∧
        At (SaysToMessage server limits udp loads service.tcpRoom) socket ((callsOf (run.take to_) e).map (·.call))
          (written run e.other (host e.other) (conn e.other) to_) (written run e (host e) (conn e) to_) (taken run e (host e) (conn e) to_).length
          doing := by
  induction to_, le using Nat.le_induction with
  | base =>
    intro doing follows
    rw [List.drop_eq_nil_of_le (List.length_take_le _ _)] at follows
    obtain rfl := follows.none
    rw [nothing, none_]
    exact ⟨loaded, .away nofun ⟨[], [], .nil, List.nil_prefix, rfl, rfl⟩ le_rfl fun _ => rfl⟩
  | succ i le ih =>
    intro doing' follows
    obtain ⟨⟨d, step⟩, turn⟩ : ∃ call, run[i]? = some call := ⟨_, List.getElem?_eq_getElem within⟩
    have ih := @ih (by omega) fun j h after before => one j h after (by omega)
    have part : (run.take (i + 1)).drop from_ = (run.take i).drop from_ ++ [(d, step)] := by
      rw [List.take_add_one, turn, List.drop_append_of_le_length (by rw [List.length_take]; omega)]; rfl
    rw [part, callsOf, List.filterMap_append] at follows
    rw [callsOf_succ turn]
    by_cases own : d = e
    · subst own
      obtain ⟨doing, before, may⟩ := Follows.last (by simpa using follows)
      obtain ⟨loaded, at_⟩ := ih before
      refine ⟨may.loads loaded, ?_⟩
      have holds (h) := one i h le (by omega)
      have on {α : Type} (did : Option (TcpHandle × List α)) : (host d).part (conn d) i did = onSocket socket did := by
        unfold Host.part onSocket; split
        · congr 1; exact propext (holds _)
        · rfl
      have other : written run d.other (host d.other) (conn d.other) (i + 1) = written run d.other (host d.other) (conn d.other) i :=
        stream_other _ (by cases d <;> exact turn)
      rw [other, show written run d _ _ (i + 1) = _ from stream_own _ turn, show taken run d _ _ (i + 1) = _ from stream_own _ turn, on, on,
        List.length_append]
      simp only [↓reduceIte, List.map_append, List.map_singleton]
      refine at_.next says_ keeps counts loaded mine may (fun is => ?_) (fun last is => ?_) _
      · exact shown_next (reads d i step socket _ turn (by rw [is]; rfl) ((holds socket).mpr rfl))
      · rw [List.getLast?_map, Option.mem_map] at last
        obtain ⟨asked, last, status⟩ := last
        refine fits ?_ status is
        obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.mp last
        obtain ⟨later, all⟩ := callsOf_take run d (i + 1)
        exact ⟨front, later, by rw [all, callsOf_succ turn, whole]; simp⟩
    · obtain rfl : d = e.other := by cases d <;> cases e <;> first | rfl | exact absurd rfl own
      obtain ⟨loaded, at_⟩ := ih (by simpa [callsOf, own] using follows)
      refine ⟨loaded, ?_⟩
      rw [show written run e _ _ (i + 1) = _ from stream_other _ turn, show taken run e _ _ (i + 1) = _ from stream_other _ turn, ite_eq_right own,
        List.append_nil]
      exact at_.more (by rw [written, stream_own _ turn]; exact List.prefix_append _ _)

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- **Over TCP the documented program answers the messages of each connection, whole and in order**, on the server and on the stacks that run. -/
theorem connections_answered (hlaw : DnsResponderArena.MemoryLawful MI) : ConnectionsAnswered (engine MI) (Documented (engine MI)) := by
  obtain ⟨o, delivers⟩ := pairDelivers
  refine ⟨o, fun run ran => ⟨(delivers run ran).1, fun host on conn has joined => ?_⟩⟩
  have reads := (delivers run ran).2 host on conn has joined
  refine ⟨reads, fun e _ _ _ _ _ _ _ _ _ loaded mine le within follows one nothing none_ => ?_⟩
  exact (connection_kept (engine_serves_what_it_answers hlaw) (engine_keeps hlaw) engine_counts reads
    (StackAccept.sendsWhatFits _ (ran e).start (ran e).calls (ran e).shown) loaded mine le within one nothing none_ follows).2.answers

end DnsSockets
