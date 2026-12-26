import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Top.Calls.AloneOver
import TcpLayer.Top.Calls.HeardOnRecord

/-! # When a connection that heard nothing is over

`over_alone` for a record of the host in any reading (`HostReads`): when nothing on the record was heard (`Heard`), and
the user neither closed, gave up nor set the limit of the connection, its entries are `Alone` (`alone_of_unheard`). No
ICMP error ended it, since the host ends a connection on one only right after the error came (`HardIcmpCloseOk`), and no
SYN on its record was rebuilt from a cookie, since the ACK the SYN was rebuilt from came. So it timed out
(`over_unheard`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- The user closed the connection, gave it up or set its limit, or its memory was taken back. -/
def UserLeft : TcpProtoSpec.Ev Message → Prop
  | .entry (.user _ c) => c = .close ∨ c = .release ∨ c = .abort ∨ ∃ r2, c = .setR2 r2
  | .entry (.reclaimed _) => True
  | _ => False

theorem no_hard_icmp (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (unheard : ∀ x ∈ subLog nm log, ¬ Heard x.ev) :
    ∀ x ∈ subLog nm log, ∀ t passive, x.ev ≠ .entry (.wire (.closed t (.hardIcmp passive))) := by
  intro x inside t passive is
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog inside)
  have rule := reads.2.1 i _ at_
  simp only [EvOk, is] at rule
  obtain ⟨tag, _, _, _, last, came, -⟩ := rule
  refine unheard tag (mem_subLog_of_entry (List.mem_of_mem_take (Uniq.mem_subLog (List.mem_of_getLast? last)))) ?_
  rw [came]; trivial

theorem no_rebuilt (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (unheard : ∀ x ∈ subLog nm log, ¬ Heard x.ev) : ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e := by
  obtain ⟨-, -, -, -, -, -, -, -, received, rebuilt⟩ := reads
  have syn {i : Nat} {x : Tagged Message} {y m} (at_ : log[i]? = some (.conn nm x))
      (is : x.ev = .rebuilt (.received y m)) : False := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, -, -, -, ack, -⟩ := received i nm x y m at_ is
    exact unheard _ (mem_subLog_of_entry (List.mem_of_getElem? ack)) trivial
  intro x inside e is
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp (Uniq.mem_subLog inside)
  obtain ⟨_, _, rfl⟩ | ⟨_, _, -, -, _, _, _, before, syn_⟩ := rebuilt i nm x e at_ is
  · exact syn at_ is
  · exact syn before syn_

/-- An entry of a log with nothing heard and nothing rebuilt is an event of it. -/
theorem entry_mem_of_unheard {l : List (TcpProtoSpec.Ev Message)} (unheard : ∀ ev ∈ l, ¬ Heard ev)
    (rebuilt : ∀ e, .rebuilt e ∉ l) {e : Entry Message} (inside : e ∈ entries l) : .entry e ∈ l := by
  fun_induction entries l <;> first | exact (unheard _ List.mem_cons_self trivial).elim | grind

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log)
  (unheard : ∀ x ∈ subLog nm log, ¬ Heard x.ev) (stays : ∀ x ∈ subLog nm log, ¬ UserLeft x.ev)

include reads named unheard

/-- An entry of a connection's log is one of the record, as it came. -/
theorem entry_of_unheard {k : Nat} {c : Inc Message} (at_ : (cs nm)[k]? = some c) {e : Entry Message}
    (inside : e ∈ entries c.log) : ∃ x ∈ subLog nm log, x.ev = .entry e := by
  have quiet := unheard_log (reads.1 nm named) unheard at_
  have onRecord : ∀ ev ∈ c.log, ∃ x ∈ subLog nm log, x.ev = ev := fun ev mem =>
    ((Uniq.events_of_tl (reads.1 nm named) k c at_ ev mem).resolve_right fun ⟨_, _, is⟩ =>
      quiet ev mem (is ▸ trivial)) |> List.mem_map.mp
  refine onRecord _ (entry_mem_of_unheard quiet (fun _ again => ?_) inside)
  obtain ⟨x, mem, is⟩ := onRecord _ again
  exact no_rebuilt reads unheard x mem _ is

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
theorem proto_unheard {k : Nat} {c : Inc Message} (at_ : (cs nm)[k]? = some c) : Unheard c.proto := by
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at_)
  intro r there
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp there
  obtain ⟨x, mem, is⟩ := entry_of_unheard reads named unheard at_ inside
  have shape := trace.1 e inside
  cases e with
  | received => exact unheard x mem (is ▸ trivial)
  | wire w => obtain rfl := Option.some.inj read; exact shape
  | user t call => cases call <;> cases read
  | _ => cases read

/-- A record that heard nothing has no segment of the peer. -/
theorem unanswered : ¬ TcpLayerTopInv.PeerAnswered (subLog nm log) := fun answered => by
  have record := reads.1 nm named
  unfold TcpLayerTopInv.PeerAnswered at answered
  rw [record.ownEvents, Uniq.proj_entries_flatten] at answered
  obtain ⟨r, inside⟩ := List.exists_mem_of_ne_nil _ answered
  obtain ⟨w, there, is⟩ := List.mem_filterMap.mp inside
  obtain ⟨_, own, there⟩ := List.mem_flatten.mp there
  obtain ⟨c, among, rfl⟩ := List.mem_map.mp own
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp among
  cases w with
  | received =>
    exact proto_unheard reads named unheard at_ _
      (Uniq.proto_eq_carried_append_pevs c ▸ List.mem_append_right _ there)
  | _ => cases is

include stays

/-- Its entries are those of a connection that is `Alone`. -/
theorem alone_of_unheard (off : TcpLayerTopInv.HeardFirst (subLog nm log)) {k : Nat} {c : Inc Message}
    (at_ : (cs nm)[k]? = some c) : ∀ e ∈ entries c.log, Alone e := by
  have putOff := off.resolve_right (unanswered reads named unheard)
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at_)
  intro e inside
  obtain ⟨x, mem, is⟩ := entry_of_unheard reads named unheard at_ inside
  have heard := unheard x mem
  have left := stays x mem
  have shape := trace.1 e inside
  rw [is] at heard left
  cases e with
  | wire w => cases w <;> trivial
  | user t call => simpa [UserLeft, Alone, not_or] using left
  | lowerDeferred t y syn => cases syn <;> first | rfl | exact (putOff x mem t y is).elim
  | received | icmp | reclaimed => first | exact heard trivial | exact left trivial
  | optionReset =>
    have own := (reads.1 nm named).2.2.2.2.2.1 ▸ List.mem_map.mpr ⟨x, mem, is⟩
    obtain ⟨_, log, own⟩ := List.mem_flatten.mp own
    obtain ⟨c, inside, rfl⟩ := List.mem_map.mp log
    obtain ⟨_, -, ok, -⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c inside
    exact ok _ own
  | _ => trivial

/-- TCP ended it only by a timeout. -/
theorem closed_by_timeout (off : TcpLayerTopInv.HeardFirst (subLog nm log)) {x : Tagged Message}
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
  have alone := alone_of_unheard reads named unheard stays off at_
  rw [split] at trace alone
  exact (closed_alone trace (fun e there => alone e (List.mem_append_left _ there)) fun passive same =>
    no_hard_icmp reads unheard x inside t passive (same ▸ is)).1

/-- **A connection that heard nothing and is over has timed out**, a millisecond over three minutes after one of its
segments, or when the time that the program set for it has passed since one. -/
theorem over_unheard (off : TcpLayerTopInv.HeardFirst (subLog nm log)) {k : Nat} {c : Inc Message}
    (at_ : (cs nm)[k]? = some c) (over : ended c.proto = true) :
    ∃ pre t post, entries c.log = pre ++ .wire (.closed t .timeout) :: post ∧
      ∃ e ∈ pre, StartsWait e ∧
        (e.time + 180001 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t) := by
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at_)
  rw [not_reopened reads named unheard at_] at trace
  refine over_alone trace (alone_of_unheard reads named unheard stays off at_) (fun t passive inside => ?_) over
  obtain ⟨x, mem, is⟩ := entry_of_unheard reads named unheard at_ inside
  exact no_hard_icmp reads unheard x mem t passive is

#print axioms over_unheard
#print axioms proto_unheard
#print axioms unanswered

end TcpTop
