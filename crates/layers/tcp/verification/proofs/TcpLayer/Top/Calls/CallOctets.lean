import TcpLayer.Top.Calls.CallsAnswered
import TcpLayer.Top.Calls.SentEntry

/-! # The octets of the calls, and those on the log

In a step where every call of the program has its answer right behind it, the octets that SEND was given on a name are those
of the SENDs that TCP took, and the octets that RECEIVE gave on it are those in its answers, one call after the other
(`octets_in_order`). This is read from the rules alone. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpHostCall TcpHostAnswer)

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

/-- The octets that RECEIVE gave in a connection's record, in order. -/
def takesOf {Message : Type} (record : List (Tagged Message)) : List Bytes :=
  record.filterMap fun x => match x.ev with
    | .entry (.user _ (.receive octets)) => some octets
    | _ => none

theorem takesOf_append {Message : Type} (a b : List (Tagged Message)) : takesOf (a ++ b) = takesOf a ++ takesOf b :=
  List.filterMap_append

/-- The octets that a call took from the connection `nm`, by its answer. -/
def octetsTaken (nm : Nat) : (TcpHostCall × Slice U8) × (TcpHostAnswer × List U8) → List Bytes
  | ((.ReceiveRead who _, _), (.Received count, out)) => if tcpNameId who = nm then [tcpOcts (out.take count.val)] else []
  | _ => []

private def sentAt (nm : Nat) : Above × Up → List Bytes
  | (.call who (.send octets _ _), .user _ .taken) => if who = nm then [octets] else []
  | _ => []

private def takenAt (nm : Nat) : Above × Up → List Bytes
  | (.call who .receive, .user _ (.data octets)) => if who = nm then [octets] else []
  | _ => []

/-- A call that opens a connection neither gives nor takes octets. -/
private def Plain (p : Above × Up) : Prop :=
  ∀ sockets ask, p.1 = .opens sockets ask → ask ≠ .receive ∧ ∀ octets urgent push, ask ≠ .send octets urgent push

private theorem read_call {nm : Nat} {c : (TcpHostCall × Slice U8) × (TcpHostAnswer × List U8)} {p : Above × Up}
    (reads : tcpReading.above [] (.call c.1) = p.1 ∧ tcpReading.up (.answer c.2) p.2) :
    Plain p ∧ sentBy nm (.inl c.1, .inl c.2) = sentAt nm p ∧ octetsTaken nm c = takenAt nm p := by
  obtain ⟨⟨call, data⟩, answer, out⟩ := c
  obtain ⟨ask, told⟩ := p
  obtain ⟨rfl, tells⟩ := reads
  have setting (set) : tcpSettingAsk set ≠ .receive ∧ ∀ octets urgent push, tcpSettingAsk set ≠ .send octets urgent push := by
    unfold tcpSettingAsk
    grind
  cases answer <;> simp only [tcpReading] at tells <;>
    first
    | obtain rfl := tells
    | obtain ⟨_, rfl⟩ := tells
    | rcases tells with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals
    refine ⟨?_, ?_, ?_⟩ <;> cases call <;>
      first
      | simp [Plain, tcpReading, sentBy, sentAt, octetsTaken, takenAt]; done
      | (rename_i set; have := setting set; simp only [tcpReading, sentBy, sentAt, octetsTaken, takenAt]; grind)

private theorem one_event {nm : Nat} (e : CallsEv Msg) (plain : ∀ p ∈ callOf e, Plain p) :
    sendsOf (subLog nm (toHostLog [e])) = (callOf e).flatMap (sentAt nm) ∧
      takesOf (subLog nm (toHostLog [e])) = (callOf e).flatMap (takenAt nm) := by
  cases e with
  | host e =>
    cases e with
    | conn n x =>
      obtain ⟨pair, opens, ev⟩ := x
      cases ev with
      | entry e =>
        cases e with
        | user t call =>
          by_cases same : n = nm <;> cases opens <;> cases call <;>
            simp_all [Plain, toHostLog, subLog, sendsOf, takesOf, callOf, List.filter_cons, isAnswer, sentAt, takenAt, CallsEv.up,
              CallsEv.above, HostEv.up, HostEv.above, Tagged.up, Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above,
              TcpProtoSpec.Ev.isOpen, UserCall.toAsk]
          rename_i octets urgent push
          cases urgent <;> cases push <;> simp at plain
        | _ => by_cases same : n = nm <;> cases opens <;>
            simp [same, toHostLog, subLog, sendsOf, takesOf, callOf, List.filter_cons, isAnswer, sentAt, takenAt, CallsEv.up, CallsEv.above,
              HostEv.up, HostEv.above, Tagged.up, Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above,
              TcpProtoSpec.Ev.isOpen]
      | _ => by_cases same : n = nm <;>
          simp [same, toHostLog, subLog, sendsOf, takesOf, callOf, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above,
            Tagged.up, Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above]
    | _ => simp [toHostLog, subLog, sendsOf, takesOf, callOf, List.filter_cons, isAnswer, sentAt, takenAt, CallsEv.up, CallsEv.above, HostEv.up,
        HostEv.above]
  | hostRefused t ask why => cases ask <;> simp [toHostLog, subLog, sendsOf, takesOf, callOf, List.filter_cons, isAnswer,
      sentAt, takenAt, CallsEv.up, CallsEv.above]
  | _ => grind [toHostLog, subLog, sendsOf, takesOf, callOf, isAnswer, sentAt, takenAt, CallsEv.up, CallsEv.above]

private theorem on_log {nm : Nat} : ∀ log : List (CallsEv Msg), (∀ p ∈ log.flatMap callOf, Plain p) →
    sendsOf (subLog nm (toHostLog log)) = (log.flatMap callOf).flatMap (sentAt nm) ∧
      takesOf (subLog nm (toHostLog log)) = (log.flatMap callOf).flatMap (takenAt nm)
  | [], _ => ⟨rfl, rfl⟩
  | e :: log, plain => by
    rw [List.flatMap_cons] at plain ⊢
    obtain ⟨sent, taken⟩ := one_event (nm := nm) e fun p here => plain p (List.mem_append_left _ here)
    obtain ⟨sents, takens⟩ := on_log log fun p here => plain p (List.mem_append_right _ here)
    rw [← List.singleton_append, subLog_hostLog_append, sendsOf_append, takesOf_append, sent, taken, sents, takens,
      List.flatMap_append, List.flatMap_append]
    exact ⟨rfl, rfl⟩

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {sackRuns : Nat → Nat} {es : List TcpSettleEv} {done xs : List LayerEvSettle}

local notation "settleForm" =>
  formWithSettle fun l => formWithResolution Msg cfgOf secret tolPpm cfg sackRuns cookies (SettledBefore l)

/-- **The octets on the log are those of the calls**, one call after the other. -/
theorem octets_in_order (answered : CallsAnswered xs)
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (up : List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (settleForm).up)) (nm : Nat) :
    sendsOf (subLog nm (toHostLog (project es))) = (callsIn xs).flatMap (fun c => sentBy nm (.inl c.1, .inl c.2)) ∧
      takesOf (subLog nm (toHostLog (project es))) = (callsIn xs).flatMap (octetsTaken nm) := by
  obtain ⟨calls, -⟩ := calls_in_order answered above up
  suffices (∀ p ∈ (project es).flatMap callOf, Plain p) ∧
      (callsIn xs).flatMap (fun c => sentBy nm (.inl c.1, .inl c.2)) = ((project es).flatMap callOf).flatMap (sentAt nm) ∧
      (callsIn xs).flatMap (octetsTaken nm) = ((project es).flatMap callOf).flatMap (takenAt nm) by
    obtain ⟨plain, sent, taken⟩ := this
    rw [sent, taken]
    exact on_log _ plain
  generalize callsIn xs = asked, (project es).flatMap callOf = logged at calls
  induction calls with
  | nil => exact ⟨nofun, rfl, rfl⟩
  | cons reads _ ih =>
    obtain ⟨plain, sent, taken⟩ := read_call (nm := nm) reads
    exact ⟨List.forall_mem_cons.mpr ⟨plain, ih.1⟩, by rw [List.flatMap_cons, List.flatMap_cons, sent, ih.2.1],
      by rw [List.flatMap_cons, List.flatMap_cons, taken, ih.2.2]⟩


end TcpTop
