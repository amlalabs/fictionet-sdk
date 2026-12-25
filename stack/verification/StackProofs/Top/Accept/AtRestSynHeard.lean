import RfcFormTcpHeldRebuilt
import RfcFormTcpHeldEveryReading
import RfcFormTcpCalls.Bridge

/-! # What TCP's record says a connection heard

An entry of a connection's record that a segment or an ICMP error made (`Heard`) is there because IP handed TCP that
segment or that error (`heard_le_took`). A record with no such entry has none in any log a reading makes of it
(`unheard_log`): what a log carries over from the one before is its settings, and the SYN that opened it again after a
segment. A SYN rebuilt from a cookie is no exception, since the ACK it was rebuilt from is the record's next segment. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

variable {Message : Type}

/-- A segment or an ICMP error that came made the event. -/
def Heard : TcpProtoSpec.Ev Message → Prop
  | .entry (.received ..) | .entry (.icmp ..) | .dropped .. | .reset .. => True
  | _ => False

/-- IP handed TCP a segment or an ICMP error. -/
def FromPeer : CallsBelow Message → Prop
  | .host (.segment ..) | .icmp _ => True
  | _ => False

instance : DecidablePred (Heard (Message := Message)) := fun e => by unfold Heard; split <;> infer_instance

instance : DecidablePred (FromPeer (Message := Message)) := fun b => by unfold FromPeer; split <;> infer_instance

/-- One event puts at most one heard entry on a record, and none unless it took a segment or an error. -/
theorem heard_of_event {nm : Nat} (e : CallsEv Message)
    (named : ∀ x ∈ subLog nm (toHostLog [e]), Heard x.ev → x.pair.isSome = true) :
    (subLog nm (toHostLog [e])).countP (Heard ·.ev) ≤ e.below.countP (FromPeer ·) := by
  cases e with
  | host e =>
    cases e with
    | conn n x =>
      obtain ⟨pair, opens, ev⟩ := x
      by_cases same : n = nm
      · cases pair with
        | none =>
          have silent : ¬ Heard ev := fun heard => by
            simpa using named ⟨none, opens, ev⟩ (by simp [toHostLog, subLog, same]) heard
          simp [toHostLog, subLog, same, silent]
        | some => cases ev with
          | entry e => cases e <;> simp [toHostLog, subLog, same, Heard, FromPeer, CallsEv.below, HostEv.below, Tagged.below]
          | _ => simp [toHostLog, subLog, same, Heard, FromPeer, CallsEv.below, HostEv.below, Tagged.below]
      · simp [toHostLog, subLog, same]
    | _ => simp [toHostLog, subLog]
  | _ => grind [toHostLog, subLog, Heard, FromPeer, CallsEv.below]

/-- A record heard no more than the segments and the errors that TCP took from IP. -/
theorem heard_le_took {nm : Nat} {log : List (CallsEv Message)}
    (named : ∀ x ∈ subLog nm (toHostLog log), Heard x.ev → x.pair.isSome = true) :
    (subLog nm (toHostLog log)).countP (Heard ·.ev) ≤ (log.flatMap CallsEv.below).countP (FromPeer ·) := by
  induction log with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    rw [← List.singleton_append, TcpLayerTopJoin.subLog_hostLog_append] at named ⊢
    rw [List.countP_append, List.flatMap_append, List.countP_append, List.flatMap_singleton]
    exact Nat.add_le_add (heard_of_event e fun x inside => named x (List.mem_append_left _ inside))
      (ih fun x inside => named x (List.mem_append_right _ inside))

section Reading

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

theorem mem_subLog_of {nm : Nat} {x : Tagged Message} {log : List (HostEv Message)} (entry : .conn nm x ∈ log) :
    x ∈ subLog nm log := by
  induction log with
  | nil => cases entry
  | cons e rest ih =>
    rcases List.mem_cons.mp entry with rfl | later
    · simp [subLog]
    · cases e <;> simp only [subLog] <;> try split
      all_goals first | exact List.mem_cons_of_mem _ (ih later) | exact ih later

/-- An entry that a segment made names the two ends. -/
theorem named_of_heard {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} {x : Tagged Message}
    (entry : .conn nm x ∈ log) (heard : Heard x.ev) : x.pair.isSome = true := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (mem_subLog_of entry)
  obtain ⟨c, -, -, ends, -⟩ := (reads.1 nm (mem_names_of_conn_mem entry)).2.2.2.2.2.2.2.1 k x at_
  have addressed : x.ev.addressed = true := by
    cases is : x.ev with
    | entry e => rw [is] at heard; cases e <;> first | exact heard.elim | rfl
    | rebuilt => rw [is] at heard; exact heard.elim
    | _ => rfl
  rw [ends addressed]; rfl

/-- A record that heard nothing has nothing heard in any of its logs. -/
theorem unheard_log {record : List (Tagged Message)} {logs : List (Inc Message)}
    {stale : Inc Message → Nat → List (Option Bool)} {handed : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg record logs stale handed) (unheard : ∀ x ∈ record, ¬ Heard x.ev)
    {k : Nat} {c : Inc Message} (at_ : logs[k]? = some c) : ∀ e ∈ c.log, ¬ Heard e := by
  have recorded : ∀ e ∈ record.map Tagged.ev, ¬ Heard e := fun e mem => by
    obtain ⟨x, inside, rfl⟩ := List.mem_map.mp mem
    exact unheard x inside
  have own : ∀ c ∈ logs, ∀ y m, .entry (.received y m) ∉ c.own := fun c inside y m mem =>
    recorded (.entry (.received y m))
      (by rw [reads.2.2.2.2.2.1]; exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, inside, rfl⟩, mem⟩) trivial
  suffices none_ : ∀ y m, .entry (.received y m) ∉ c.log by
    intro e mem heard
    obtain inside | ⟨y, m, rfl⟩ := Uniq.events_of_tl reads k c at_ e mem
    · exact recorded e inside heard
    · exact none_ y m mem
  induction k generalizing c with
  | zero =>
    intro y m mem
    rw [Conn.log, (Uniq.first_of_recReads reads at_).2, List.nil_append] at mem
    exact own c (List.mem_of_getElem? at_) y m mem
  | succ k ih =>
    intro y m mem
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    have before : logs[k]? = some (logs[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨_, ⟨-, -, carried⟩, -⟩ := Uniq.follows_at none logs k _ _ reads.2.1 before at_
    rcases List.mem_append.mp mem with over | new
    · split at carried
      · rw [carried] at over; cases over
      · rw [carried] at over; exact ih before y m (Uniq.mem_listenCarried over)
      · obtain ⟨x, _, m', last, -⟩ := carried
        exact ih before x m' (List.mem_of_getLast? last)
      · exact carried
    · exact own c (List.mem_of_getElem? at_) y m new

end Reading

end StackAccept
