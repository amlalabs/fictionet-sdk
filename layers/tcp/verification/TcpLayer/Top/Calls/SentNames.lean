import LayerTcpAcceptance.SettledGone
import TcpLayer.Top.Calls.CallsAnswered
import TcpLayer.Top.Calls.Relation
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

/-- A log entry that took or gave something stands for itself in the log with settlements. -/
private theorem base_of_project {e : CallsEv Msg} (inside : e ∈ project es) {a : Above} (asks : e.above = [a]) :
    .base e ∈ es := by
  obtain ⟨x, member, base⟩ := List.mem_flatMap.mp inside
  cases x with
  | base _ => obtain rfl := List.mem_singleton.mp base; exact member
  | settleFlush _ _ _ => obtain rfl := List.mem_singleton.mp base; cases asks
  | _ => cases base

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
      cases setting with
      | HopLimit limit =>
        cases limit with
        | Default => cases is
        | Set _ => unfold tcpSettingAsk at is; dsimp only at is; split at is <;> cases is
      | KeepAliveMs _ => unfold tcpSettingAsk at is; dsimp only at is; split at is <;> cases is
      | _ => cases is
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
  -- The answer reads as an OPEN of the step, in the record of the name.
  have told : Up.named (tcpNameId nm) ∈ (project es).flatMap CallsEv.up := by
    have crossed_ : Told.answer (.inl (.Named nm, out)) ∈ ups xs := List.mem_filterMap.mpr ⟨_, named, rfl⟩
    obtain ⟨i, inside, is⟩ := List.getElem_of_mem crossed_
    have up := (crossed rel rel').2
    have reads := (List.forall₂_iff_get.mp up).2 i inside (up.length_eq ▸ inside)
    simp only [List.get_eq_getElem, is] at reads
    obtain ⟨x, member, at_⟩ := List.mem_flatMap.mp (List.getElem_mem (up.length_eq ▸ inside))
    generalize (es.flatMap (tcpForm config key cookieKey deviceMtu).up)[i]'(up.length_eq ▸ inside) = u at reads at_
    cases u with
    | base u =>
      obtain rfl : u = _ := reads
      cases x with
      | base e =>
        obtain ⟨_, inside, same⟩ := List.mem_map.mp at_
        cases same
        exact List.mem_flatMap.mpr ⟨e, List.mem_flatMap.mpr ⟨_, member, List.mem_singleton.mpr rfl⟩, inside⟩
      | pullReport _ => obtain ⟨_, _, same⟩ := List.mem_map.mp at_; cases same
      | _ => cases List.mem_singleton.mp at_
    | _ => cases reads
  obtain ⟨x, member, opened⟩ := nameGiven_of_named told
  -- An OPEN is the first event of its record.
  obtain ⟨-, _, base, -⟩ := rel'
  obtain ⟨cs, own, -⟩ := base.witness
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp member
  have whole : (subLog (tcpNameId nm) (toHostLog (project (l ++ es))))[
      (subLog (tcpNameId nm) (toHostLog (project l))).length + j]? = some x := by
    rw [project_append, subLog_hostLog_append, List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, at_]
  have first := Uniq.open_index_zero (own.1 _ (mem_names_of_conn_mem (Uniq.mem_subLog (List.mem_of_getElem? whole))))
    (base.open_first _) (Uniq.passiveFirst_of_hostRules own.2 _) whole opened
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right first)] at before
  cases before

end TcpTop

#print axioms TcpTop.TcpRel.sent_of_step
#print axioms TcpTop.TcpRel.sent_of_no_send
#print axioms TcpTop.TcpRel.unsent_of_named
