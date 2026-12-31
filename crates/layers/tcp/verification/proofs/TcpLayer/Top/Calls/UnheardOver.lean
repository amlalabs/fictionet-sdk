import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Top.Calls.AloneOver
import TcpLayer.Top.Calls.HeardOnRecord

/-! # When a connection that heard nothing, or only the answer to its SYN, is over

`over_alone` for a record of the host in any reading (`HostReads`): when the record heard no more than the answer
(`AnswersHeard`), and the user neither closed, gave up nor set the limit of the connection, its entries are `Alone`
(`alone_of_answers`). No ICMP error ended it, since the host ends a connection on one only right after the error came
(`HardIcmpCloseOk`), and no SYN on its record was rebuilt from a cookie, since the bare ACK the SYN was rebuilt from came.
So it timed out (`over_answered`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- The user closed the connection, gave it up or set its limit, or its memory was taken back. -/
def UserLeft : TcpProtoSpec.Ev Message → Prop
  | .entry (.user _ c) => c = .close ∨ c = .release ∨ c = .abort ∨ ∃ r2, c = .setR2 r2
  | .entry (.reclaimed _) => True
  | _ => False

/-- What the entries of a record say to the protocol. -/
def protoOf (record : List (Tagged Message)) : List Event := proj (entries (record.map Tagged.ev))

/-- All that a record heard is the answer to its SYN. -/
def AnswersHeard (record : List (Tagged Message)) : Prop :=
  ∀ x ∈ record, Heard x.ev → ∃ y m, x.ev = .entry (.received y m) ∧ IsAnswer y

theorem AnswersHeard.of_unheard {record : List (Tagged Message)} (unheard : ∀ x ∈ record, ¬ Heard x.ev) :
    AnswersHeard record := fun x there heard => (unheard x there heard).elim

/-- The connection took no FIN of the peer. -/
def Finless (record : List (Tagged Message)) : Prop := ∀ a, peerFinSeq a (protoOf record) = none

/-- Every event of the record is an entry of its own, and has the segment that it received. -/
def Shaped (record : List (Tagged Message)) : Prop :=
  ∀ x ∈ record, (∀ e, x.ev ≠ .rebuilt e) ∧ ∀ r, x.ev ≠ .entry (.wire (.received r))

/-- A segment that the protocol received is on such a record, as it came. -/
theorem Shaped.received {record : List (Tagged Message)} (shaped : Shaped record) {r : Rx}
    (inside : .received r ∈ protoOf record) : ∃ m, ∃ x ∈ record, x.ev = .entry (.received r m) := by
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp inside
  have logged := Uniq.entry_mem (by rintro _ _ _ rfl; cases read) (fun rebuilt => by
    obtain ⟨x, there, is⟩ := List.mem_map.mp rebuilt
    exact (shaped x there).1 _ is) inside
  obtain ⟨x, there, is⟩ := List.mem_map.mp logged
  cases e with
  | received _ m => cases read; exact ⟨m, x, there, is⟩
  | wire e => obtain rfl := Option.some.inj read; exact ((shaped x there).2 _ is).elim
  | user _ call => cases call <;> cases read
  | _ => cases read

theorem Shaped.unheard {record : List (Tagged Message)} (shaped : Shaped record) (unheard : ∀ x ∈ record, ¬ Heard x.ev) :
    rxs (protoOf record) = [] := List.eq_nil_iff_forall_not_mem.mpr fun r inside => by
  obtain ⟨e, there, is⟩ := List.mem_filterMap.mp inside
  cases e <;> cases is
  obtain ⟨_, x, there, is⟩ := shaped.received there
  exact unheard x there (is ▸ trivial)

theorem Shaped.finless {record : List (Tagged Message)} (shaped : Shaped record) (unheard : ∀ x ∈ record, ¬ Heard x.ev) :
    Finless record := fun _ => peerFin_of_finless fun _ inside =>
  let ⟨_, x, there, is⟩ := shaped.received inside
  (unheard x there (is ▸ trivial)).elim

theorem no_hard_icmp (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (answers : AnswersHeard (subLog nm log)) :
    ∀ x ∈ subLog nm log, ∀ t passive, x.ev ≠ .entry (.wire (.closed t (.hardIcmp passive))) := by
  intro x inside t passive is
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog inside)
  have rule := reads.2.1 i _ at_
  simp only [EvOk, is] at rule
  obtain ⟨tag, _, _, _, last, came, -, -, -, hard, -⟩ := rule
  obtain ⟨_, _, segment, -⟩ := answers tag (mem_subLog_of_entry (List.mem_of_mem_take (Uniq.mem_subLog
    (List.mem_of_getLast? last)))) (by rw [came]; exact hard)
  cases came.symm.trans segment

theorem no_rebuilt (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (answers : AnswersHeard (subLog nm log)) :
    ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e := by
  obtain ⟨-, -, -, -, -, -, -, -, received, rebuilt⟩ := reads
  have syn {i : Nat} {x : Tagged Message} {y m} (at_ : log[i]? = some (.conn nm x))
      (is : x.ev = .rebuilt (.received y m)) : False := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ack, -, -, confirmed, -⟩ := received i nm x y m at_ is
    obtain ⟨_, _, segment, answer⟩ := answers _ (mem_subLog_of_entry (List.mem_of_getElem? ack)) trivial
    cases segment
    have := answer.syn
    simp_all [Cookie.confirms, Segment.isSyn]
  intro x inside e is
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog inside)
  obtain ⟨_, _, rfl⟩ | ⟨_, _, -, -, _, _, _, before, syn_⟩ := rebuilt i nm x e at_ is
  · exact syn at_ is
  · exact syn before syn_

/-- Events of which each is an entry of its own, but for segments that were dropped. -/
def Plain (l : List (TcpProtoSpec.Ev Message)) : Prop := ∀ ev ∈ l, (∀ e, ev ≠ .rebuilt e) ∧ ∀ t s e, ev ≠ .reset t s e

theorem Plain.entry {l : List (TcpProtoSpec.Ev Message)} (plain : Plain l) {e : Entry Message} (inside : e ∈ entries l) :
    .entry e ∈ l := by
  unfold Plain at plain
  fun_induction entries l <;> simp_all
  grind

theorem AnswersHeard.plain (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (answers : AnswersHeard (subLog nm log)) : Plain ((subLog nm log).map Tagged.ev) := fun ev inside => by
  obtain ⟨x, there, rfl⟩ := List.mem_map.mp inside
  refine ⟨no_rebuilt reads answers x there, fun _ _ _ is => ?_⟩
  obtain ⟨_, _, segment, -⟩ := answers x there (by rw [is]; trivial)
  cases is.symm.trans segment

theorem AnswersHeard.shaped (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (answers : AnswersHeard (subLog nm log)) : Shaped (subLog nm log) := fun x inside =>
  ⟨no_rebuilt reads answers x inside, fun r is => by
    have logged := (reads.1 nm named).ownEvents ▸ List.mem_map_of_mem (f := Tagged.ev) inside
    obtain ⟨_, own, logged⟩ := List.mem_flatten.mp logged
    obtain ⟨c, member, rfl⟩ := List.mem_map.mp own
    obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
    exact trace.1 (.wire (.received r)) (mem_entries (.inl is) (List.mem_append_right _ logged))⟩

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log)
  (unheard : ∀ x ∈ subLog nm log, ¬ Heard x.ev) (stays : ∀ x ∈ subLog nm log, ¬ UserLeft x.ev)

include reads named unheard

/-- An entry of a connection's log is one of the record, as it came. -/
theorem entry_of_unheard {k : Nat} {c : Inc Message} (at_ : (cs nm)[k]? = some c) {e : Entry Message}
    (inside : e ∈ entries c.log) : ∃ x ∈ subLog nm log, x.ev = .entry e := by
  have quiet := unheard_log (reads.1 nm named) unheard at_
  have onRecord : ∀ ev ∈ c.log, ev ∈ (subLog nm log).map Tagged.ev := fun ev there =>
    (Uniq.events_of_tl (reads.1 nm named) k c at_ ev there).resolve_right fun ⟨_, _, is⟩ => quiet ev there (is ▸ trivial)
  have plain := AnswersHeard.plain reads (.of_unheard unheard)
  exact List.mem_map.mp (onRecord _ (Plain.entry (fun ev there => plain ev (onRecord ev there)) inside))

/-- No log of it was opened again from TIME-WAIT, which a segment does. -/
theorem not_reopened {k : Nat} {c : Inc Message} (at_ : (cs nm)[k]? = some c) : c.start.isReopened = false := by
  have record := reads.1 nm named
  cases k with
  | zero => rw [(Uniq.first_of_recReads record at_).1]; rfl
  | succ k =>
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    have before : (cs nm)[k]? = some ((cs nm)[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨_, ⟨-, -, carried⟩, -⟩ := Uniq.follows_at none _ k _ _ record.2.1 before at_
    change c.toConn.start.isReopened = false
    split at carried <;> rename_i is <;> rw [is]
    · rfl
    · rfl
    · obtain ⟨_, _, _, last, -⟩ := carried
      exact (unheard_log record unheard before _ (List.mem_of_getLast? last) trivial).elim
    · exact carried.elim

/-- Its logs have no segment of the peer. -/
theorem proto_unheard {k : Nat} {c : Inc Message} (at_ : (cs nm)[k]? = some c) : rxs c.proto = [] := by
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at_)
  refine List.eq_nil_iff_forall_not_mem.mpr fun r there => ?_
  obtain ⟨w, there, is⟩ := List.mem_filterMap.mp there
  cases w <;> cases is
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp there
  obtain ⟨x, mem, is⟩ := entry_of_unheard reads named unheard at_ inside
  have shape := trace.1 e inside
  cases e with
  | received => exact unheard x mem (is ▸ trivial)
  | wire w => obtain rfl := Option.some.inj read; exact shape
  | user t call => cases call <;> cases read
  | _ => cases read

omit unheard

/-- The first log of a record begins it. -/
theorem first_begins {c : Inc Message} (at_ : (cs nm)[0]? = some c) : c.log <+: (subLog nm log).map Tagged.ev := by
  have record := reads.1 nm named
  rw [Conn.log, (Uniq.first_of_recReads record at_).2, List.nil_append, record.2.2.2.2.2.1]
  cases logs : cs nm with
  | nil => rw [logs] at at_; cases at_
  | cons first rest => rw [logs] at at_; cases at_; exact List.prefix_append ..

include stays

/-- The entries of a log that are all on the record are those of a connection that is `Alone`. -/
theorem alone_of_answers (answers : AnswersHeard (subLog nm log)) {c : Inc Message} (member : c ∈ cs nm)
    (recorded : ∀ e ∈ entries c.log, ∃ x ∈ subLog nm log, x.ev = .entry e) : ∀ e ∈ entries c.log, Alone e := by
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  intro e inside
  obtain ⟨x, there, is⟩ := recorded e inside
  have heard := answers x there
  have left := stays x there
  have shape := trace.1 e inside
  rw [is] at heard left
  cases e with
  | wire w => cases w <;> trivial
  | user t call => simpa [UserLeft, Alone, not_or] using left
  | received => obtain ⟨_, _, segment, answer⟩ := heard trivial; cases segment; exact answer
  | icmp => exact Bool.eq_false_iff.mpr fun hard => by obtain ⟨_, _, segment, -⟩ := heard hard; cases segment
  | reclaimed => exact left trivial
  | optionReset =>
    have own := (reads.1 nm named).2.2.2.2.2.1 ▸ List.mem_map.mpr ⟨x, there, is⟩
    obtain ⟨_, log, own⟩ := List.mem_flatten.mp own
    obtain ⟨c, inside, rfl⟩ := List.mem_map.mp log
    obtain ⟨_, -, ok, -⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c inside
    exact ok _ own
  | _ => trivial

/-- TCP ended a connection that heard nothing only by a timeout. -/
theorem closed_by_timeout (unheard : ∀ x ∈ subLog nm log, ¬ Heard x.ev) {x : Tagged Message}
    (inside : x ∈ subLog nm log) {t : Nat} {cause : CloseCause} (is : x.ev = .entry (.wire (.closed t cause))) :
    cause = .timeout := by
  have own := (reads.1 nm named).2.2.2.2.2.1 ▸ List.mem_map.mpr ⟨x, inside, is⟩
  obtain ⟨_, log_, own⟩ := List.mem_flatten.mp own
  obtain ⟨c, member, rfl⟩ := List.mem_map.mp log_
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  rw [not_reopened reads named unheard at_] at trace
  obtain ⟨pre, post, split⟩ := List.append_of_mem (mem_entries (.inl rfl) (List.mem_append_right c.carried own))
  change entries c.log = _ at split
  have alone := alone_of_answers reads named stays (.of_unheard unheard) member
    fun e => entry_of_unheard reads named unheard at_
  have silent := proto_unheard reads named unheard at_
  rw [Conn.proto, split] at silent
  rw [split] at trace alone
  refine (closed_alone trace (fun e there => alone e (List.mem_append_left _ there))
    (AnswersOnly.of_unheard (List.eq_nil_of_sublist_nil (silent ▸
      ((List.sublist_append_left ..).filterMap _).filterMap _))).fin (fun j _ => ?_) fun passive same =>
    no_hard_icmp reads (.of_unheard unheard) x inside t passive (same ▸ is)).1
  exact List.eq_nil_of_sublist_nil (silent ▸
    (((List.take_sublist j pre).trans (List.sublist_append_left ..)).filterMap _).filterMap _)

/-- **When the first log of a record that heard only the answer is over, it has timed out**, a millisecond over three
minutes after one of its segments, or when the time that the program set for it has passed since one. After the answer
keep-alives were never on (`still`). -/
theorem over_answered (answers : AnswersHeard (subLog nm log)) (finless : Finless (subLog nm log)) {c : Inc Message} (at_ : (cs nm)[0]? = some c)
    (still : ∀ j, (keepAliveNow tcpEndpointConfig ((entries c.log).take j)).1 = true →
      rxs (proj ((entries c.log).take j)) = []) (over : ended c.proto = true) :
    ∃ pre t post, entries c.log = pre ++ .wire (.closed t .timeout) :: post ∧
      ∃ e ∈ pre, StartsWait e ∧
        (e.time + 180001 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t) := by
  have member := List.mem_of_getElem? at_
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  rw [(Uniq.first_of_recReads (reads.1 nm named) at_).1] at trace
  have begins := first_begins reads named at_
  have recorded e (inside : e ∈ entries c.log) := List.mem_map.mp (begins.subset (Plain.entry
    (fun ev there => AnswersHeard.plain reads answers ev (begins.subset there)) inside))
  have fin : peerFinSeq c.agreed (proj (entries c.log)) = none := by
    obtain ⟨more, whole⟩ := begins
    refine peerFin_append (q := proj (entries more)) ?_
    rw [← SendStream.proj_append, ← Uniq.entries_append, whole]
    exact finless _
  refine over_alone trace (alone_of_answers reads named stays answers member recorded) fin still (fun t passive inside => ?_) over
  obtain ⟨x, there, is⟩ := recorded _ inside
  exact no_hard_icmp reads answers x there t passive is

end TcpTop
