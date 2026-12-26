import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesGiven
import TcpLayer.Top.Join.ProjectCrossed

/-! # What a call gives a connection to keep, on its record

TCP's record of a connection has the octets of a SEND, a time limit, whether keep-alives go, or a Differentiated Services
field, when a call asked for that and TCP took it, and only then (`given_entry`; `sent_entry` for the SENDs alone, `limit_entry` for the limits). -/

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

/-- What a call gives a connection to keep: octets to send, the time limit, whether keep-alives go, or the Differentiated
Services field. -/
inductive Given where
  | octets (octets : Bytes)
  | limit (ms : Option Nat)
  | probes (on : Bool)
  | service (field : Nat)

def givenOf : UserAsk → Option Given
  | .send octets _ _ => some (.octets octets)
  | .setUserTimeout ms => some (.limit ms)
  | .setKeepAlive on _ => some (.probes on)
  | .setDiffserv field => some (.service field)
  | _ => none

/-- What a connection's record says it was given, in order. -/
def givenOn {Message : Type} (record : List (Tagged Message)) : List Given :=
  record.filterMap fun x => match x.ev with
    | .entry (.user _ call) => givenOf call.toAsk
    | _ => none

/-- What a call gave the connection `nm`, by its answer. -/
def givenBy (nm : Nat) : TcpSettleCall × TcpSettleAnswer → List Given
  | (.inl call, .inl (.Taken, _)) => match tcpReading.above [] (.call call) with
    | .call who ask => if who = nm then (givenOf ask).toList else []
    | _ => []
  | _ => []

/-- The time limits in a connection's record, in order. -/
def limitsOf {Message : Type} (record : List (Tagged Message)) : List (Option Nat) :=
  (givenOn record).filterMap fun | .limit ms => some ms | _ => none

/-- Whether keep-alives go, as often as a connection's record says it, in order. -/
def probesOf {Message : Type} (record : List (Tagged Message)) : List Bool :=
  (givenOn record).filterMap fun | .probes on => some on | _ => none

/-- The Differentiated Services fields in a connection's record, in order. -/
def servicesOf {Message : Type} (record : List (Tagged Message)) : List Nat :=
  (givenOn record).filterMap fun | .service field => some field | _ => none

/-- The Differentiated Services field that a call gave the connection `nm`, by its answer. -/
def servicesBy (nm : Nat) (call : TcpSettleCall × TcpSettleAnswer) : List Nat :=
  (givenBy nm call).filterMap fun | .service field => some field | _ => none

/-- The time limit that a call gave the connection `nm`, by its answer. -/
def limitsBy (nm : Nat) (call : TcpSettleCall × TcpSettleAnswer) : List (Option Nat) :=
  (givenBy nm call).filterMap fun | .limit ms => some ms | _ => none

/-- The octets that a call sent on the connection `nm`, by its answer. -/
def sentBy (nm : Nat) : TcpSettleCall × TcpSettleAnswer → List Bytes
  | (.inl (.SendWritten who _ _, data), .inl (.Taken, _)) => if tcpNameId who = nm then [tcpOcts data.val] else []
  | _ => []

section Log

variable {Message : Type} {nm : Nat}

theorem sendsOf_append (a b : List (Tagged Message)) : sendsOf (a ++ b) = sendsOf a ++ sendsOf b :=
  List.filterMap_append

theorem givenOn_append (a b : List (Tagged Message)) : givenOn (a ++ b) = givenOn a ++ givenOn b :=
  List.filterMap_append

theorem limitsOf_append (a b : List (Tagged Message)) : limitsOf (a ++ b) = limitsOf a ++ limitsOf b := by
  rw [limitsOf, givenOn_append, List.filterMap_append]; rfl

theorem probesOf_append (a b : List (Tagged Message)) : probesOf (a ++ b) = probesOf a ++ probesOf b := by
  rw [probesOf, givenOn_append, List.filterMap_append]; rfl

theorem servicesOf_append (a b : List (Tagged Message)) : servicesOf (a ++ b) = servicesOf a ++ servicesOf b := by
  rw [servicesOf, givenOn_append, List.filterMap_append]; rfl

theorem sendsOf_given (record : List (Tagged Message)) :
    sendsOf record = (givenOn record).filterMap fun | .octets octets => some octets | _ => none := by
  rw [givenOn, List.filterMap_filterMap]
  refine List.filterMap_congr fun ⟨_, _, ev⟩ _ => ?_
  cases ev with
  | entry e =>
    cases e with
    | user _ call => cases call <;> rfl
    | _ => rfl
  | _ => rfl

theorem sentBy_given (call : TcpSettleCall × TcpSettleAnswer) :
    sentBy nm call = (givenBy nm call).filterMap fun | .octets octets => some octets | _ => none := by
  obtain ⟨⟨call, _⟩ | _, ⟨answer, _⟩ | _⟩ := call
  · cases answer <;> cases call <;> try (simp [sentBy, givenBy, tcpReading, givenOf]; done)
    · simp only [sentBy, givenBy, tcpReading, givenOf]
      split <;> rfl
    · rename_i setting
      cases setting <;> simp only [sentBy, givenBy, tcpReading, tcpSettingAsk] <;> grind [givenOf]
  all_goals simp [sentBy, givenBy]

/-- One event that asked nothing said no "taken" and gave nothing; one that asked to give has it if it said so. -/
private theorem one_event (e : CallsEv Message) :
    (e.above = [] → givenOn (subLog nm (toHostLog [e])) = [] ∧ ∀ who, .user who .taken ∉ e.up) ∧
    (∀ who ask, e.above = [.call who ask] → givenOf ask ≠ none →
      ((∃ n, .user n .taken ∈ e.up) →
        givenOn (subLog nm (toHostLog [e])) = if who = nm then (givenOf ask).toList else []) ∧
      ((∀ n, .user n .taken ∉ e.up) → givenOn (subLog nm (toHostLog [e])) = [])) ∧
    ∀ given ∈ givenOn (subLog nm (toHostLog [e])), ∃ ask, givenOf ask = some given ∧
      (.call nm ask ∈ e.above ∨ ∃ sockets, .opens sockets ask ∈ e.above) := by
  cases e with
  | host e =>
    cases e with
    | conn n x =>
      obtain ⟨pair, opens, ev⟩ := x
      cases ev with
      | entry e =>
        cases e with
        | user _ call => cases call <;> cases opens <;> grind [toHostLog, subLog, givenOn, givenOf, CallsEv.up,
            CallsEv.above, HostEv.up, HostEv.above, Tagged.up, Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above,
            TcpProtoSpec.Ev.isOpen, UserCall.toAsk]
        | _ => grind [toHostLog, subLog, givenOn, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above, Tagged.up,
            Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.isOpen]
      | _ => grind [toHostLog, subLog, givenOn, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above, Tagged.up,
          Tagged.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.isOpen]
    | _ => grind [toHostLog, subLog, givenOn, CallsEv.up, CallsEv.above, HostEv.up, HostEv.above]
  | _ => grind [toHostLog, subLog, givenOn, givenOf, CallsEv.up, CallsEv.above, UserCall.toAsk]

private theorem givenOn_cons (e : CallsEv Message) (rest : List (CallsEv Message)) :
    givenOn (subLog nm (toHostLog (e :: rest))) =
      givenOn (subLog nm (toHostLog [e])) ++ givenOn (subLog nm (toHostLog rest)) := by
  rw [← List.singleton_append, subLog_hostLog_append, givenOn_append]

/-- Who asked nothing got no "taken", and has nothing on record that was given. -/
private theorem none_asked {log : List (CallsEv Message)} (none_ : log.flatMap CallsEv.above = []) :
    givenOn (subLog nm (toHostLog log)) = [] ∧ ∀ who, .user who .taken ∉ log.flatMap CallsEv.up := by
  induction log with
  | nil => exact ⟨rfl, nofun⟩
  | cons e rest ih =>
    have ⟨first, _, _⟩ := one_event (nm := nm) e
    rw [List.flatMap_cons, List.append_eq_nil_iff] at none_
    rw [givenOn_cons]
    grind

/-- What one call asked to give is on record when it was taken. -/
private theorem one_given {log : List (CallsEv Message)} {who : Nat} {ask : UserAsk}
    (one : log.flatMap CallsEv.above = [.call who ask]) (gives : givenOf ask ≠ none) :
    ((∃ n, .user n .taken ∈ log.flatMap CallsEv.up) →
      givenOn (subLog nm (toHostLog log)) = if who = nm then (givenOf ask).toList else []) ∧
    ((∀ n, .user n .taken ∉ log.flatMap CallsEv.up) → givenOn (subLog nm (toHostLog log)) = []) := by
  induction log with
  | nil => cases one
  | cons e rest ih =>
    have ⟨first, given, _⟩ := one_event (nm := nm) e
    have none_ := none_asked (nm := nm) (log := rest)
    rw [List.flatMap_cons, List.append_eq_singleton_iff] at one
    rw [givenOn_cons]
    grind

/-- What is on record as given was asked for. -/
private theorem given_asked {log : List (CallsEv Message)} {given : Given}
    (there : given ∈ givenOn (subLog nm (toHostLog log))) :
    ∃ ask, givenOf ask = some given ∧ (.call nm ask ∈ log.flatMap CallsEv.above ∨
      ∃ sockets, .opens sockets ask ∈ log.flatMap CallsEv.above) := by
  induction log with
  | nil => cases there
  | cons e rest ih =>
    have ⟨_, _, asked⟩ := one_event (nm := nm) e
    rw [givenOn_cons] at there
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

/-- An OPEN gives nothing. -/
private theorem no_given_open {call : fictionet_interface_streams.tcp.TcpHostCall × Aeneas.Std.Slice U8} {sockets}
    {ask : UserAsk} (opens : .opens sockets ask = tcpReading.above [] (.call call)) : givenOf ask = none := by
  obtain ⟨call, _⟩ := call
  cases call <;> cases opens <;> rfl

/-- **What a call puts on record as given** is what it asked to give, if TCP took it. -/
theorem given_entry {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call question), .up (.answer answer)])) (nm : Nat) :
    givenOn (subLog nm (toHostLog (project es))) = givenBy nm (question, answer) := by
  obtain ⟨-, above, up, -⟩ := rel.1.step rel'.1
  have asked := project_above.trans (congrArg _ above)
  have taken := taken_iff up
  rcases question with call | _ | _
  · change _ = [tcpReading.above [] (.call call)] at asked
    by_cases gives : ∃ who ask, tcpReading.above [] (.call call) = .call who ask ∧ givenOf ask ≠ none
    · obtain ⟨who, ask, reads, gives⟩ := gives
      rw [reads] at asked
      obtain ⟨yes, no⟩ := one_given (nm := nm) asked gives
      by_cases is : ∃ out, answer = .inl (.Taken, out)
      · obtain ⟨out, rfl⟩ := is
        rw [yes (taken.mpr ⟨out, rfl⟩), givenBy, reads]
      · rw [no fun n told => is (taken.mp ⟨n, told⟩)]
        unfold givenBy
        split <;> simp_all
    · trans []
      · refine List.eq_nil_iff_forall_not_mem.mpr fun given there => ?_
        obtain ⟨ask, some_, is⟩ := given_asked there
        simp only [asked, List.mem_singleton] at is
        rcases is with is | ⟨_, is⟩
        · exact gives ⟨_, ask, is.symm, by rw [some_]; nofun⟩
        · exact nomatch some_.symm.trans (no_given_open is)
      · unfold givenBy
        grind
  all_goals exact (none_asked asked).1

/-- A step without a call puts nothing on record as given. -/
theorem no_given_entry (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ call, .above (.call (.inl call)) ∉ xs) (nm : Nat) :
    givenOn (subLog nm (toHostLog (project es))) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun given there => ?_
  obtain ⟨ask, some_, asked⟩ := given_asked there
  obtain ⟨a, is, inside⟩ : ∃ a, (a = .call nm ask ∨ ∃ sockets, a = .opens sockets ask) ∧
      a ∈ (project es).flatMap CallsEv.above :=
    asked.elim (fun mem => ⟨_, .inl rfl, mem⟩) fun ⟨sockets, mem⟩ => ⟨_, .inr ⟨sockets, rfl⟩, mem⟩
  obtain ⟨_, w, mem, reads⟩ | bad :=
    TcpLayerTopRouteFree.mem_tookAbove _ _ _ ((rel.1.step rel'.1).2.1 ▸ base_above.mpr inside)
  · match w with
    | .unit rq _ | .request rq => exact nomatch rq
    | .call (.inl call) => exact none_ call mem
    | .call (.inr (.inl _)) | .call (.inr (.inr _)) => cases reads
    | .refusal _ =>
      obtain rfl := TcpSettleAbove.base.inj reads
      rcases is with is | ⟨_, is⟩ <;> cases is
      cases some_
  · cases bad

/-- **The SENDs that a call puts on record** are the one it asked for, if TCP took it. -/
theorem sent_entry {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call question), .up (.answer answer)])) (nm : Nat) :
    sendsOf (subLog nm (toHostLog (project es))) = sentBy nm (question, answer) := by
  rw [sendsOf_given, given_entry rel rel', sentBy_given]

/-- A step without a call puts no SEND on record. -/
theorem no_send_entry (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ call, .above (.call (.inl call)) ∉ xs) (nm : Nat) : sendsOf (subLog nm (toHostLog (project es))) = [] := by
  rw [sendsOf_given, no_given_entry rel rel' none_]; rfl

/-- **The time limits that a call puts on record** are the one it asked for, if TCP took it. -/
theorem limit_entry {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call question), .up (.answer answer)])) (nm : Nat) :
    limitsOf (subLog nm (toHostLog (project es))) = limitsBy nm (question, answer) := by
  rw [limitsOf, given_entry rel rel', limitsBy]

/-- A step without a call puts no time limit on record. -/
theorem no_limit_entry (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (none_ : ∀ call, .above (.call (.inl call)) ∉ xs) (nm : Nat) : limitsOf (subLog nm (toHostLog (project es))) = [] := by
  rw [limitsOf, no_given_entry rel rel' none_]; rfl

end TcpTop
