import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Top.Join.NamesGiven
import TcpLayer.Top.Join.RecordOpened

/-! # An OPEN gave each name in the log

`Opened`: every record of the log was started by an OPEN, or was given up. A step keeps it
because each record is either of a live row or ended (`RowsInv`), and a record with no OPEN
does neither (`idle_of_unopened`) when its entries are of one time, as a step's are. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- An OPEN gave every name in the log, or its record was given up. -/
def Opened {Message : Type} (l : List (CallsEv Message)) : Prop :=
  ∀ nm ∈ names (toHostLog l), NameGiven l nm ∨ RecordGivenUp (subLog nm (toHostLog l))

theorem Opened.nil {Message : Type} : Opened ([] : List (CallsEv Message)) := fun _ inside => by cases inside

theorem NameGone.givenUp {Message : Type} {l : List (CallsEv Message)} {nm : Nat} (gone : NameGone l nm)
    (opened : Opened l) : NameGivenUp l nm := fun inside =>
  (opened nm inside).elim gone .inl

/-- Events that no record holds. -/
theorem Opened.of_hostless {Message : Type} {l es : List (CallsEv Message)} (opened : Opened l)
    (hostless : toHostLog es = []) : Opened (l ++ es) := by
  have same : toHostLog (l ++ es) = toHostLog l := by rw [toHostLog_append, hostless, List.append_nil]
  unfold Opened NameGiven
  rw [same]
  exact opened

section events

variable {Message : Type} {es : List (CallsEv Message)} {nm : Nat} {x : Tagged Message}

/-- A setting in a record is the program's call on its name, taken. -/
theorem setting_of_mem (member : x ∈ subLog nm (toHostLog es)) {y : Entry Message} (is : x.ev = .entry y)
    (setting : y.setting = true) :
    Up.user nm .taken ∈ es.flatMap CallsEv.up ∧ ∃ t c, y = .user t c ∧ c.isSetting = true ∧
      (Above.call nm c.toAsk ∈ es.flatMap CallsEv.above ∨ ∃ o, Above.opens o c.toAsk ∈ es.flatMap CallsEv.above) := by
  obtain ⟨e, inside, at_⟩ := mem_subLog_hostLog member
  suffices one : Up.user nm .taken ∈ CallsEv.up e ∧ ∃ t c, y = .user t c ∧ c.isSetting = true ∧
      (Above.call nm c.toAsk ∈ CallsEv.above e ∨ ∃ o, Above.opens o c.toAsk ∈ CallsEv.above e) by
    obtain ⟨up, t, c, same, set, asked⟩ := one
    exact ⟨List.mem_flatMap.mpr ⟨e, inside, up⟩, t, c, same, set,
      asked.imp (fun a => List.mem_flatMap.mpr ⟨e, inside, a⟩)
        fun ⟨o, a⟩ => ⟨o, List.mem_flatMap.mpr ⟨e, inside, a⟩⟩⟩
  obtain ⟨pair, opens, ev⟩ := x
  obtain rfl : ev = .entry y := is
  cases y with
  | user t c =>
    cases e with
    | host he =>
      cases he with
      | conn n z =>
        simp only [toHostLog, subLog] at at_
        split at at_
        · rename_i same
          obtain rfl := List.mem_singleton.mp at_
          subst same
          refine ⟨?_, t, c, rfl, setting, ?_⟩
          · cases c <;> first | (cases setting; done) | simp [CallsEv.up, HostEv.up, Tagged.up, TcpProtoSpec.Ev.up, Ev.isOpen]
          · cases opens <;> simp [CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above]
        · cases at_
      | _ => simp [toHostLog, subLog] at at_
    | release t n closes =>
      cases closes <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.cons_append] at at_ <;> split at at_ <;> simp [Entry.setting] at at_ setting
      · obtain ⟨_, _, _, rfl⟩ := at_; cases setting
      · rcases at_ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases setting
    | pathLimited n pair t limit tx more lost =>
      cases lost <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.cons_append] at at_ <;> split at at_ <;> simp_all
    | unsentSeg _ _ _ _ _ lost =>
      cases lost
      · cases at_
      · simp only [toHostLog, subLog, ↓reduceIte, List.cons_append, List.nil_append] at at_
        split at at_ <;> simp_all
    | _ =>
      simp only [toHostLog, subLog] at at_
      first
        | cases at_
        | (split at at_ <;> simp_all [Entry.setting, UserCall.isSetting])
  | _ => cases setting

/-- A deferral or a retransmission timeout in a record has the time of its event. -/
theorem time_of_mem (member : x ∈ subLog nm (toHostLog es)) {y : Entry Message} (is : x.ev = .entry y)
    (kind : (∃ f seq syn, y = .lowerDeferred f seq syn) ∨ ∃ t, y = .timerExpired t) :
    ∃ e ∈ es, CallsEv.time e = some y.time := by
  obtain ⟨e, inside, at_⟩ := mem_subLog_hostLog member
  refine ⟨e, inside, ?_⟩
  obtain ⟨pair, opens, ev⟩ := x
  obtain rfl : ev = .entry y := is
  cases e with
  | host he =>
    cases he with
    | conn n z =>
      simp only [toHostLog, subLog] at at_
      split at at_
      · obtain rfl := List.mem_singleton.mp at_
        rfl
      · cases at_
    | _ => simp [toHostLog, subLog] at at_
  | release t n closes =>
    cases closes <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.cons_append] at at_ <;> split at at_ <;> rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at at_
  | pathLimited n pair t limit tx more lost =>
    cases lost <;> simp only [toHostLog, subLog, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.cons_append] at at_ <;> split at at_ <;> rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at at_
  | unsentSeg _ _ _ _ _ lost =>
    cases lost
    · cases at_
    · simp only [toHostLog, subLog, ↓reduceIte, List.cons_append, List.nil_append] at at_
      split at at_ <;> rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at at_
  | _ =>
    simp only [toHostLog, subLog] at at_
    first
      | cases at_
      | (split at at_ <;> rcases kind with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp at at_)

end events

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}

/-- A step whose events are of one time, with a setting only on a name already in the log. -/
theorem Opened.step (opened : Opened l) (rel : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ es) h)
    {t : Nat} (timed : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At t es)
    (unset : ∀ nm, ∀ x ∈ subLog nm (toHostLog es), ∀ y, x.ev = .entry y → y.setting = true →
      nm ∈ names (toHostLog l)) : Opened (l ++ es) := by
  intro nm inside
  by_cases given : NameGiven es nm
  · exact .inl (nameGiven_append.mpr (.inr given))
  by_cases old : nm ∈ names (toHostLog l)
  · exact (opened nm old).imp (fun was => nameGiven_append.mpr (.inl was)) fun gone => recordGivenUp_append gone given
  have whole : subLog nm (toHostLog (l ++ es)) = subLog nm (toHostLog es) := by
    rw [subLog_hostLog_append, subLog_nil_of_not_mem_names old, List.nil_append]
  by_cases gone : ∃ x ∈ subLog nm (toHostLog es), ∃ e, x.ev = .entry e ∧ Entry.discards e = true
  · obtain ⟨x, member, discards⟩ := gone
    exact .inr (recordGivenUp_of_mem member discards given)
  obtain ⟨cs, reads, rows, _⟩ := rel.witness
  have sameTime : ∀ x ∈ subLog nm (toHostLog es), ∀ y, x.ev = .entry y →
      ((∃ f seq syn, y = .lowerDeferred f seq syn) ∨ ∃ t, y = .timerExpired t) → y.time = t := by
    intro x member y is kind
    obtain ⟨e, at_, time⟩ := time_of_mem member is kind
    exact timed e at_ _ time
  obtain ⟨inc, member, idle⟩ := idle_of_unopened reads inside
    (fun x at_ => by
      rw [whole] at at_
      refine ⟨Bool.eq_false_iff.mpr fun opens => given ⟨x, at_, opens⟩, fun y is => ⟨?_, ?_⟩⟩
      · exact Bool.eq_false_iff.mpr fun discards => gone ⟨x, at_, y, is, discards⟩
      · exact Bool.eq_false_iff.mpr fun set => old (unset nm x at_ y is set))
    (fun x atX y atY f seq syn late first second => by
      rw [whole] at atX atY
      have start := sameTime x atX _ first (.inl ⟨f, seq, syn, rfl⟩)
      have stop := sameTime y atY _ second (.inr ⟨late, rfl⟩)
      change f = t at start
      change late = t at stop
      omega)
  by_cases active : ActiveRowOwns deviceMtu mem laws after (l ++ es) nm inc
  · obtain ⟨i, row, _, live, _, matched⟩ := active
    by_cases four : HasFourTuple row.state
    · have lives := (matched.live_sync four).1
      unfold connectionLive at lives
      rw [no_open idle, phase_of_noSegments (noSegments_of_idle idle)] at lives
      simp at lives
    · have hears := matched.listening_eq
      have state : row.state = .Listen := by
        cases state : row.state <;> simp [HasFourTuple, state] at four live ⊢
      rw [state] at hears
      unfold listening at hears
      simp only [Bool.and_eq_true, beq_iff_eq] at hears
      rw [lastCall_of_unopened (no_open idle) fun c b read => by cases c <;> first | rfl | cases read] at hears
      cases hears.1.1.1
  · have ends := (rows.closed_inc_ended nm inside inc member active).1
    rw [show inc.proto = proj (entries inc.log) from rfl, ended_of_idle idle] at ends
    cases ends

#print axioms Opened.step

end TcpLayerTopJoin
