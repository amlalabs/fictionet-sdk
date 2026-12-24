import TcpLayer.Top.Calls.CallsAnswered
import TcpLayer.Top.Calls.OpenedNames
import TcpLayer.Top.Join.NameSent

/-! # Where the octets of a name come from

`TcpRel.sent_of_step`: a step adds a name to those with octets to send (`NameSent`) only by a SEND of at least one
octet on it, that crossed in the step with its own answer "taken". `TcpRel.sent_of_no_send`: a step with no SEND, as a
poll, adds none. `TcpRel.unsent_of_named`: a name that an OPEN of the step is answered with had no SEND before the
step, as no OPEN gives a name twice. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

/-- What reads as a SEND is one. -/
private theorem send_of_read {q : TcpHostCall × Slice U8} {nm : Nat} {octets : Bytes} {urgent push : Bool}
    (is : tcpReading.above [] (.call q) = .call nm (.send octets urgent push) ∨
      ∃ o, tcpReading.above [] (.call q) = .opens o (.send octets urgent push)) :
    ∃ who count, q.1 = .SendWritten who count urgent ∧ tcpNameId who = nm ∧ octets = tcpOcts q.2.val := by
  obtain ⟨c, data⟩ := q
  cases c with
  | SendWritten who count _ =>
    rcases is with is | ⟨_, is⟩
    · cases is; exact ⟨who, count, rfl, rfl, rfl⟩
    · cases is
  | Set who setting =>
    rcases is with is | ⟨_, is⟩
    · injection is with _ is
      exact (is ▸ asked_of_setting setting).elim
    · cases is
  | _ => rcases is with is | ⟨_, is⟩ <;> cases is

/-- What reads as a call of the program or a refusal of it crossed. -/
private theorem crossed_of_took {ask : Above} : ∀ (xs done : List LayerEvSettle),
    .base ask ∈ tookAbove tcpReadingWithSettle done xs →
      ∃ w, .above w ∈ xs ∧ tcpReadingWithSettle.above [] w = .base ask
  | [], _, took => nomatch took
  | x :: xs, _, took => by
    rcases List.mem_append.mp took with here | later
    · cases x with
      | above w => exact ⟨w, List.mem_cons_self .., (List.mem_singleton.mp here).symm⟩
      | _ => cases here
    · obtain ⟨w, inside, reads⟩ := crossed_of_took xs _ later
      exact ⟨w, List.mem_cons_of_mem _ inside, reads⟩

theorem TcpRel.sent_of_step (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (answered : CallsAnswered xs)
    {nm : Nat} (sent : NameSent (project (l ++ es)) nm) :
    NameSent (project l) nm ∨ ∃ a b who count urgent, ∃ data : Slice U8, ∃ out, tcpNameId who = nm ∧ data.val ≠ [] ∧
      xs = a ++ .above (.call (.inl (.SendWritten who count urgent, data))) ::
        .up (.answer (.inl (.Taken, out))) :: b := by
  rw [project_append] at sent
  refine (nameSent_append.mp sent).imp_right fun sent => ?_
  obtain ⟨above, up⟩ := crossed rel rel'
  obtain ⟨e, inside, tells, ask, _, urgent, push, asks, some_, is⟩ := sent.asked
  obtain ⟨a, ⟨c, data⟩, ⟨x, out⟩, b, rfl, reads, told⟩ :=
    answer_of_call answered above up (base_of_project inside asks) asks tells
  obtain ⟨who, count, rfl, named, rfl⟩ := send_of_read (reads ▸ is)
  obtain rfl : x = .Taken := by
    cases x with
    | Taken => rfl
    | Named _ => cases told
    | Refused _ => rcases told with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> cases same
    | _ => obtain ⟨_, same⟩ := told; cases same
  exact ⟨a, b, who, count, urgent, data, out, named, fun none_ => some_ (by rw [none_]; rfl), rfl⟩

/-- A step in which no SEND crossed. -/
theorem TcpRel.sent_of_no_send (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ who count urgent data, .above (.call (.inl (.SendWritten who count urgent, data))) ∉ xs) {nm : Nat}
    (sent : NameSent (project (l ++ es)) nm) : NameSent (project l) nm := by
  rw [project_append] at sent
  refine (nameSent_append.mp sent).resolve_right fun sent => ?_
  obtain ⟨e, inside, -, ask, _, urgent, push, asks, -, is⟩ := sent.asked
  have asked : ask ∈ e.above := asks ▸ List.mem_cons_self ..
  have took : .base ask ∈ es.flatMap (tcpForm config key cookieKey deviceMtu).above :=
    List.mem_flatMap.mpr ⟨_, base_of_project inside asks, List.mem_map.mpr ⟨ask, asked, rfl⟩⟩
  rw [(crossed rel rel').1] at took
  obtain ⟨w, crossed, reads⟩ := crossed_of_took _ _ took
  cases w with
  | unit rq _ => cases rq
  | request rq => cases rq
  | refusal _ => cases reads; rcases is with is | ⟨_, is⟩ <;> cases is
  | call q =>
    rcases q with ⟨c, data⟩ | _ | _
    · obtain ⟨who, count, rfl, -, -⟩ := send_of_read (TcpSettleAbove.base.inj reads ▸ is)
      exact none_ _ _ _ _ crossed
    · cases reads
    · cases reads

theorem TcpRel.unsent_of_named (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) {nm : TcpName} {out : List U8}
    (named : .up (.answer (.inl (.Named nm, out))) ∈ xs) : ¬ NameSent (project l) (tcpNameId nm) := by
  rintro ⟨y, before, -⟩
  obtain ⟨x, member, opened⟩ := rel.given_of_named rel' named
  rw [rel'.record_starts member opened] at before
  cases before

end TcpTop

#print axioms TcpTop.TcpRel.sent_of_step
#print axioms TcpTop.TcpRel.sent_of_no_send
#print axioms TcpTop.TcpRel.unsent_of_named
