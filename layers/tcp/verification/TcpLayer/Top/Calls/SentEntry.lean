import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesGiven
import TcpLayer.Top.Join.ProjectCrossed

/-! # The SENDs that a call puts on record

TCP's record of a connection has the octets of a SEND when a call asked for that SEND and TCP took it, and only then
(`sent_entry`). -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32)
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- The octets of the SENDs in a connection's record, in order. -/
def sendsOf {Message : Type} (record : List (Tagged Message)) : List Bytes :=
  record.filterMap fun x => match x.ev with
    | .entry (.user _ (.send octets _ _)) => some octets
    | _ => none

/-- The octets that a call sent on the connection `nm`, by its answer. -/
def sentBy (nm : Nat) : TcpSettleCall × TcpSettleAnswer → List Bytes
  | (.inl (.SendWritten who _ _, data), .inl (.Taken, _)) => if tcpNameId who = nm then [tcpOcts data.val] else []
  | _ => []

section Log

variable {Message : Type} {nm : Nat}

theorem sendsOf_append (a b : List (Tagged Message)) : sendsOf (a ++ b) = sendsOf a ++ sendsOf b :=
  List.filterMap_append

/-- One event that asked nothing said no "taken" and has no SEND; one that asked for a SEND has it if it said so. -/
private theorem one_event (e : CallsEv Message) :
    (e.above = [] → sendsOf (subLog nm (toHostLog [e])) = [] ∧ ∀ who, .user who .taken ∉ e.up) ∧
    (∀ who octets urgent push, e.above = [.call who (.send octets urgent push)] →
      ((∃ n, .user n .taken ∈ e.up) → sendsOf (subLog nm (toHostLog [e])) = if who = nm then [octets] else []) ∧
      ((∀ n, .user n .taken ∉ e.up) → sendsOf (subLog nm (toHostLog [e])) = [])) ∧
    ∀ octets ∈ sendsOf (subLog nm (toHostLog [e])), ∃ urgent push, .call nm (.send octets urgent push) ∈ e.above ∨
      ∃ sockets, .opens sockets (.send octets urgent push) ∈ e.above := by
  cases e with
  | host e =>
    cases e with
    | conn n x =>
      obtain ⟨pair, opens, ev⟩ := x
      cases ev with
      | entry e =>
        cases e with
        | user _ call => cases call <;> cases opens <;> grind [toHostLog, subLog, sendsOf, CallsEv.up, CallsEv.above,
            HostEv.up, HostEv.above, Tagged.up, Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above,
            TcpProtoSpec.Ev.isOpen, UserCall.toAsk]
        | _ => grind [toHostLog, subLog, sendsOf, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above, Tagged.up,
            Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.isOpen]
      | _ => grind [toHostLog, subLog, sendsOf, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above, Tagged.up,
          Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.isOpen]
    | _ => grind [toHostLog, subLog, sendsOf, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above]
  | _ => grind [toHostLog, subLog, sendsOf, CallsEv.up, CallsEv.above]

private theorem sendsOf_cons (e : CallsEv Message) (rest : List (CallsEv Message)) :
    sendsOf (subLog nm (toHostLog (e :: rest))) =
      sendsOf (subLog nm (toHostLog [e])) ++ sendsOf (subLog nm (toHostLog rest)) := by
  rw [← List.singleton_append, subLog_hostLog_append, sendsOf_append]

/-- Who asked nothing got no "taken", and has no SEND on record. -/
private theorem none_asked {log : List (CallsEv Message)} (none_ : log.flatMap CallsEv.above = []) :
    sendsOf (subLog nm (toHostLog log)) = [] ∧ ∀ who, .user who .taken ∉ log.flatMap CallsEv.up := by
  induction log with
  | nil => exact ⟨rfl, nofun⟩
  | cons e rest ih =>
    have ⟨first, _, _⟩ := one_event (nm := nm) e
    rw [List.flatMap_cons, List.append_eq_nil_iff] at none_
    rw [sendsOf_cons]
    grind

/-- One SEND asked for is on record when it was taken. -/
private theorem one_sent {log : List (CallsEv Message)} {who : Nat} {octets : Bytes} {urgent push : Bool}
    (one : log.flatMap CallsEv.above = [.call who (.send octets urgent push)]) :
    ((∃ n, .user n .taken ∈ log.flatMap CallsEv.up) →
      sendsOf (subLog nm (toHostLog log)) = if who = nm then [octets] else []) ∧
    ((∀ n, .user n .taken ∉ log.flatMap CallsEv.up) → sendsOf (subLog nm (toHostLog log)) = []) := by
  induction log with
  | nil => cases one
  | cons e rest ih =>
    have ⟨first, sent, _⟩ := one_event (nm := nm) e
    have none_ := none_asked (nm := nm) (log := rest)
    rw [List.flatMap_cons, List.append_eq_singleton_iff] at one
    rw [sendsOf_cons]
    grind

/-- A SEND on record was asked for. -/
private theorem send_asked {log : List (CallsEv Message)} {octets : Bytes}
    (sent : octets ∈ sendsOf (subLog nm (toHostLog log))) :
    ∃ urgent push, .call nm (.send octets urgent push) ∈ log.flatMap CallsEv.above ∨
      ∃ sockets, .opens sockets (.send octets urgent push) ∈ log.flatMap CallsEv.above := by
  induction log with
  | nil => cases sent
  | cons e rest ih =>
    have ⟨_, _, asked⟩ := one_event (nm := nm) e
    rw [sendsOf_cons] at sent
    grind

end Log

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

/-- What the base log took from above is what the log took, but for the settlements. -/
private theorem project_above : (project es).flatMap CallsEv.above =
    (es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).above).filterMap
      fun | .base a => some a | _ => none := by
  rw [project, List.flatMap_assoc, List.filterMap_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  cases e with
  | base e =>
    change _ = ((CallsEv.above e).map TcpSettleAbove.base).filterMap _
    simp [TcpSettleEv.toBase, List.filterMap_map]
  | _ => simp [TcpSettleEv.toBase, openResolutionFormWithSettle, formWithSettle, CallsEv.above]

/-- A step with one answer said "taken" when the answer says so. -/
private theorem taken_iff {answer : TcpSettleAnswer}
    (told : List.Forall₂ tcpReadingWithSettle.up [.answer answer]
      (es.flatMap (openResolutionFormWithSettle config deviceMtu key cookieKey).up)) :
    (∃ n, .user n .taken ∈ (project es).flatMap CallsEv.up) ↔ ∃ out, answer = .inl (.Taken, out) := by
  simp only [← base_up (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey)]
  generalize es.flatMap _ = made at told
  obtain _ | ⟨reads, ⟨⟩⟩ := told
  simp only [List.mem_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    rcases answer with ⟨answer, out⟩ | _ | report
    · cases answer <;> simp_all [tcpReadingWithSettle, tcpReading]
    · simp [tcpReadingWithSettle] at reads
    · cases report with
      | Up notice => cases notice <;> simp [tcpReadingWithSettle, tcpReading] at reads
      | _ => simp [tcpReadingWithSettle] at reads
  · rintro ⟨out, rfl⟩
    rename_i u
    cases u with
    | base u => obtain ⟨n, rfl⟩ := reads; exact ⟨n, rfl⟩
    | _ => cases reads

/-- Only a SEND asks for one. -/
private theorem send_of_asks {call : fictionet_interface_streams.tcp.TcpHostCall} {data : Aeneas.Std.Slice U8} {nm : Nat}
    {octets : Bytes} {urgent push : Bool}
    (asks : tcpReading.above [] (.call (call, data)) = .call nm (.send octets urgent push) ∨
      ∃ sockets, tcpReading.above [] (.call (call, data)) = .opens sockets (.send octets urgent push)) :
    ∃ who count urgent, call = .SendWritten who count urgent := by
  cases call with
  | SendWritten who count urgent => exact ⟨who, count, urgent, rfl⟩
  | Set _ setting =>
    simp only [tcpReading, Above.call.injEq, reduceCtorEq, exists_false, or_false] at asks
    unfold tcpSettingAsk at asks
    grind
  | _ => simp [tcpReading] at asks

/-- **The SENDs that a call puts on record** are the one it asked for, if TCP took it. -/
theorem sent_entry {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call question), .up (.answer answer)])) (nm : Nat) :
    sendsOf (subLog nm (toHostLog (project es))) = sentBy nm (question, answer) := by
  obtain ⟨-, above, up, -⟩ := rel.1.step rel'.1
  have asked := project_above.trans (congrArg _ above)
  have taken := taken_iff up
  rcases question with ⟨call, data⟩ | _ | _
  · change _ = [tcpReading.above [] (.call (call, data))] at asked
    by_cases send : ∃ who count urgent, call = .SendWritten who count urgent
    · obtain ⟨who, count, urgent, rfl⟩ := send
      obtain ⟨yes, no⟩ := one_sent (nm := nm) asked
      by_cases is : ∃ out, answer = .inl (.Taken, out)
      · obtain ⟨out, rfl⟩ := is
        exact yes (taken.mpr ⟨out, rfl⟩)
      · rw [no fun n told => is (taken.mp ⟨n, told⟩)]
        unfold sentBy
        split <;> simp_all
    · trans []
      · refine List.eq_nil_iff_forall_not_mem.mpr fun octets sent => send ?_
        obtain ⟨urgent, push, ask⟩ := send_asked sent
        simp only [asked, List.mem_singleton] at ask
        exact send_of_asks (ask.imp Eq.symm fun ⟨sockets, is⟩ => ⟨sockets, is.symm⟩)
      · unfold sentBy
        split <;> simp_all
  all_goals exact (none_asked asked).1

/-- A step without a call puts no SEND on record. -/
theorem no_send_entry (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ call, .above (.call (.inl call)) ∉ xs) (nm : Nat) : sendsOf (subLog nm (toHostLog (project es))) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun octets sent => ?_
  obtain ⟨urgent, push, ask⟩ := send_asked sent
  obtain ⟨a, is, inside⟩ : ∃ a, (a = .call nm (.send octets urgent push) ∨
      ∃ sockets, a = .opens sockets (.send octets urgent push)) ∧ a ∈ (project es).flatMap CallsEv.above :=
    ask.elim (fun mem => ⟨_, .inl rfl, mem⟩) fun ⟨sockets, mem⟩ => ⟨_, .inr ⟨sockets, rfl⟩, mem⟩
  obtain ⟨_, w, mem, reads⟩ | bad :=
    TcpLayerTopRouteFree.mem_tookAbove _ _ _ ((rel.1.step rel'.1).2.1 ▸ base_above.mpr inside)
  · match w with
    | .unit rq _ | .request rq => exact nomatch rq
    | .call (.inl call) => exact none_ call mem
    | .call (.inr (.inl _)) | .call (.inr (.inr _)) => cases reads
    | .refusal _ => obtain rfl := TcpSettleAbove.base.inj reads; simp [tcpReading] at is
  · cases bad


end TcpTop
