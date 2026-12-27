import TcpLayer.Top.Calls.OpenedNames
import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Join.NameSent

/-! # Where the octets of a name come from

`TcpRel.sent_of_no_send`: a step with no SEND, as a poll, adds no name to those with octets to send (`NameSent`).
`TcpRel.unsent_of_named`: a name that an OPEN of the step is answered with had no SEND before the step, as no OPEN gives a
name twice. `nameSent_iff`: the names with octets to send are those whose SENDs on record have octets. -/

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

theorem nameSent_iff {log : List (CallsEv Msg)} {nm : Nat} :
    NameSent log nm ↔ (sendsOf (subLog nm (toHostLog log))).flatten ≠ [] := by
  simp only [NameSent, sendsOf, ne_eq, List.flatten_eq_nil_iff, List.mem_filterMap, not_forall]
  constructor
  · rintro ⟨x, inside, t, data, urgent, push, is, some_⟩
    exact ⟨data, ⟨x, inside, by rw [is]⟩, some_⟩
  · rintro ⟨data, ⟨x, inside, is⟩, some_⟩
    split at is
    case h_1 t _ urgent push entry => cases is; exact ⟨x, inside, t, data, urgent, push, entry, some_⟩
    case h_2 => cases is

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

#print axioms TcpTop.TcpRel.sent_of_no_send
#print axioms TcpTop.TcpRel.unsent_of_named
