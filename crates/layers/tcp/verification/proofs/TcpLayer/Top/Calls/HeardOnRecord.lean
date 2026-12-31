import RfcFormTcpHeldRebuilt
import RfcFormTcpHeldEveryReading
import RfcFormTcpCalls.Bridge
import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Join.NamesGiven

/-! # What TCP's record says a connection heard

An entry of a connection's record that a segment or a hard ICMP error made (`Heard`) is there because IP handed TCP that
segment or that error (`heard_le_took`). A soft error is not heard here: "TCP MUST NOT abort the connection" for one (RFC 1122
4.2.3.9), so it answers nothing and ends nothing. A record with no such entry has none in any log a reading makes of it
(`unheard_log`): what a log carries over from the one before is its settings, and the SYN that opened it again after a
segment. A SYN rebuilt from a cookie is no exception, since the ACK it was rebuilt from is the record's next segment. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {Message : Type}

/-- A segment with octets that are as `K` says, or a hard ICMP error, came and made the event. -/
def Heard (e : TcpProtoSpec.Ev Message) (K : Bytes → Prop := fun _ => True) : Prop :=
  match e with
  | .entry (.received r _) => K r.bytes
  | .dropped _ s _ | .reset _ s _ => K s.bytes
  | .entry (.icmp _ e) => e.hard = true
  | _ => False

/-- IP handed TCP a segment or a hard ICMP error. -/
def FromPeer : CallsBelow Message → Prop
  | .host (.segment ..) => True
  | .icmp e => e.hard = true
  | _ => False

variable {K : Bytes → Prop} [DecidablePred K]

instance (e : TcpProtoSpec.Ev Message) : Decidable (Heard e K) := by unfold Heard; split <;> infer_instance

instance : DecidablePred (FromPeer (Message := Message)) := fun b => by unfold FromPeer; split <;> infer_instance

/-- One event puts at most one heard entry on a record, and none unless it took from IP what the entry is of. -/
theorem heard_of_event {nm : Nat} {P : CallsBelow Message → Prop} [DecidablePred P] (e : CallsEv Message)
    (named : ∀ x ∈ subLog nm (toHostLog [e]), Heard x.ev K → ∃ b ∈ (x.below nm).map hostBelowToCalls, P b) :
    (subLog nm (toHostLog [e])).countP (Heard ·.ev K) ≤ e.below.countP (P ·) := by
  have one : (subLog nm (toHostLog [e])).countP (Heard ·.ev K) ≤ 1 := by
    cases e with
    | host e => cases e <;> grind [toHostLog, subLog]
    | _ => grind [toHostLog, subLog, Heard]
  by_cases some_ : ∃ x ∈ subLog nm (toHostLog [e]), Heard x.ev K
  · obtain ⟨x, inside, heard⟩ := some_
    obtain ⟨b, took, is⟩ := named x inside heard
    refine one.trans (List.countP_pos_iff.mpr ⟨b, ?_, decide_eq_true is⟩)
    cases e with
    | host e => cases e <;> grind [toHostLog, subLog, CallsEv.below, HostEv.below]
    | _ => grind [toHostLog, subLog, Heard, CallsEv.below, Tagged.below, TcpProtoSpec.Ev.below, hostBelowToCalls]
  · rw [List.countP_eq_zero.mpr fun x inside => by simpa using fun heard => some_ ⟨x, inside, heard⟩]
    exact Nat.zero_le _

/-- A record heard no more than what TCP took from IP for its entries. -/
theorem heard_le {nm : Nat} {P : CallsBelow Message → Prop} [DecidablePred P] {log : List (CallsEv Message)}
    (named : ∀ x ∈ subLog nm (toHostLog log), Heard x.ev K → ∃ b ∈ (x.below nm).map hostBelowToCalls, P b) :
    (subLog nm (toHostLog log)).countP (Heard ·.ev K) ≤ (log.flatMap CallsEv.below).countP (P ·) := by
  induction log with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    rw [← List.singleton_append, TcpLayerTopJoin.subLog_hostLog_append] at named ⊢
    rw [List.countP_append, List.flatMap_append, List.countP_append, List.flatMap_singleton]
    exact Nat.add_le_add (heard_of_event e fun x inside => named x (List.mem_append_left _ inside))
      (ih fun x inside => named x (List.mem_append_right _ inside))

/-- No more than the segments and the errors that TCP took from IP. -/
theorem heard_le_took {nm : Nat} {log : List (CallsEv Message)}
    (named : ∀ x ∈ subLog nm (toHostLog log), Heard x.ev → x.pair.isSome = true) :
    (subLog nm (toHostLog log)).countP (Heard ·.ev) ≤ (log.flatMap CallsEv.below).countP (FromPeer ·) :=
  heard_le fun x inside heard => by
    obtain ⟨_, _, ev⟩ := x
    obtain ⟨pair, rfl⟩ := Option.isSome_iff_exists.mp (named _ inside heard)
    cases ev with
    | entry e => cases e <;> first | exact heard.elim | exact ⟨_, List.mem_singleton_self _, heard⟩
    | rebuilt => exact heard.elim
    | _ => exact ⟨_, List.mem_singleton_self _, trivial⟩

section Reading

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- An entry that a segment made names the two ends. -/
theorem named_of_heard {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} {x : Tagged Message}
    (entry : .conn nm x ∈ log) (heard : Heard x.ev) : x.pair.isSome = true := by
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp (mem_subLog_of_entry entry)
  obtain ⟨c, -, -, ends, -⟩ := (reads.1 nm (mem_names_of_conn_mem entry)).2.2.2.2.2.2.2.1 k x at_
  have addressed : x.ev.addressed = true := by
    cases is : x.ev with
    | entry e => rw [is] at heard; cases e <;> first | exact heard.elim | rfl
    | rebuilt => rw [is] at heard; exact heard.elim
    | _ => rfl
  rw [ends addressed]; rfl

/-- A record that heard nothing has nothing heard in any of its logs. -/
theorem unheard_log {cfgOf : Secret → LocalConfig} {record : List (Tagged Message)} {logs : List (Inc Message)}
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

end TcpTop
