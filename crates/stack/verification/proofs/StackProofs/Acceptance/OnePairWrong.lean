import StackProofs.Acceptance.OnePair
import StackProofs.Acceptance.WrongReads
import StackProofs.Top.Accept.Final

/-! # What `OnePair` refuses

The peer sent `[1, 2, 3, 4]`, and the program was shown

* `[2, 1, 3, 4]`: two octets out of order;
* `[1, 1, 2, 3]`: one twice;
* `[1, 3, 4]`: one is lost;
* `[9]`: one that was never written.

`refuses`: no run that has this meets the claim. `wrongOctets_refuted`: the stack that runs, with each of these answers to a RECEIVE,
is refused in a run in which the octets of the peer came in a frame. It is refused because no record allows the answer
(`Correct.meets`), and so before the two hosts are compared. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Streams (Side)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll StackGlue.Poll.TcpLoopback

/-- The four wrong answers. -/
def wrongs : List (List U8) := [[2#u8, 1#u8, 3#u8, 4#u8], [1#u8, 1#u8, 2#u8, 3#u8], [1#u8, 3#u8, 4#u8], [9#u8]]

theorem wrongs_disagree : ∀ octets ∈ wrongs, ¬ octets <+: four_ ∧ ¬ four_ <+: octets := by decide

theorem StartOf.prefix {octets data : List U8} (start : StartOf (octets.map some) data) : octets <+: data := by
  refine List.prefix_iff_getElem?.mpr fun i inside => ?_
  exact start.2 i _ (by simp [inside])

/-- No run in which the other program wrote `[1, 2, 3, 4]` and the first read has such octets meets the claim. -/
theorem refuses {run : Run} {host : Side → Host} {conn : Side → Conn} {e : Side} {i : Nat} {step : Step} {h : sockets.TcpHandle}
    {octets : List U8} (here : run[i]? = some (e, step)) (shows_ : read step.call = some (h, octets.map some))
    (holds : (host e).Holds (conn e) h i) (first : taken run e (host e) (conn e) i = [])
    (wrote : written run e.other (host e.other) (conn e.other) i = four_) (wrong : octets ∈ wrongs) :
    ¬ ReadsWhatWasWritten run host conn := by
  intro right
  have start := right e i step h _ here shows_ holds
  rw [first, wrote, List.nil_append] at start
  exact (wrongs_disagree _ wrong).1 start.prefix

/-! ## Stacks -/

theorem steps_changed {change : Step → Step} {p : PublicProfile} {iface last : p.Iface} {sockets final : p.Sockets}
    {calls : ProgramTrace p iface sockets last final} {steps : List Step} (shown : ProgramSteps (fun _ _ _ => StepOf) calls steps) :
    ProgramSteps (changed change) calls (steps.map change) := by
  induction shown with
  | nil => exact .nil _ _
  | cons here _ ih => exact .cons ⟨_, here, rfl⟩ ih

theorem callsOf_a (steps : List Step) : callsOf (steps.map (Side.a, ·)) .a = steps := by
  induction steps with
  | nil => rfl
  | cons => simp [callsOf]

theorem callsOf_b (steps : List Step) : callsOf (steps.map (Side.a, ·)) .b = [] := by
  simp [callsOf]

/-- A stack that meets the statement for two hosts meets that for one: the other host does nothing. -/
theorem Correct.meets {change : Step → Step} (correct : Correct (changed change)) : MeetsRfc (changed change) := by
  obtain ⟨o, holds⟩ := correct
  obtain ⟨_, runs⟩ := programMeetsRfc
  refine ⟨o, fun p initial start last final calls => ?_⟩
  obtain ⟨_, steps, _, listed, _⟩ := runs p start calls
  have shown := steps_changed (change := change) listed
  let ran : ∀ e, Ran (changed change) (callsOf ((steps.map change).map (Side.a, ·)) e)
    | .a => ⟨p, initial, start, last, final, calls, (callsOf_a _).symm ▸ shown⟩
    | .b => ⟨p, initial, start, _, _, .nil _ _, (callsOf_b _).symm ▸ .nil _ _⟩
  obtain ⟨host, on⟩ := (holds _ ran).1 .a
  have replay := on.replay _ le_rfl
  rw [List.take_length, callsOf_a] at replay
  exact ⟨host.settings, _, on.made, shown, _, _, replay⟩

/-- A RECEIVE gives `octets`, whatever came. -/
def gives (octets : List U8) : ProgramCall → ProgramCall
  | .tcpTaken h most _ => .tcpTaken h most (.Ok octets)
  | call => call

theorem wrongOctets_refuted {octets : List U8} (wrong : octets ∈ wrongs) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (ipv4Ids : entropy.Ipv4IdKey) : ¬ Correct (changed (replying (gives octets))) := by
  intro correct
  have plain : Plain (gives octets) := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, _, start, h, minted, calls, reads⟩ := answered plain withData (fun _ => by simp [withData])
    (fun _ f inside => by rcases List.mem_pair.mp inside with rfl | rfl <;> exact fromPeer_away ..) sources ports ipv4Ids
  obtain ⟨answer, next, filled, ran⟩ := public_net_calls_return start calls (.tcpRecvSlice h minted hello) trivial
  obtain ⟨o, meets⟩ := correct.meets.onOne
  obtain ⟨s, steps, made, all, _, _, replay⟩ :=
    meets _ start (join calls (.cons (.tcpRecvSlice h minted hello answer next filled ran) (.nil _)))
  obtain ⟨x, _, rfl, early, all⟩ := steps_join _ _ all
  obtain ⟨_, _, rfl, ⟨a, isA, rfl⟩, last⟩ := steps_cons all
  obtain rfl := steps_nil last
  obtain ⟨g, _, _, _, _, before, _, _, _, _, tells, _⟩ := Replay.last replay
  obtain ⟨g₁, step, r₁, more₁, n₁, d, seq, rfl, k, outside⟩ := reads made early before
  have call : gives octets (obliging a.call) = .tcpTaken h hello.length (.Ok octets) := congrArg (gives octets ∘ obliging) isA.said
  have tcp := tells.1.1
  simp only [replying] at tcp
  rw [call] at tcp
  obtain ⟨_, _, _, agree, _⟩ := tcp
  rw [k.shown outside] at agree
  exact agree.elim (wrongs_disagree _ wrong).1 (wrongs_disagree _ wrong).2

end StackAccept.OnePair

#print axioms StackAccept.OnePair.refuses
#print axioms StackAccept.OnePair.wrongOctets_refuted
