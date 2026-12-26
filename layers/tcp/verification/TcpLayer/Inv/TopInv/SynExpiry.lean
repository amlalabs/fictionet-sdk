import TcpProtoSpec.Handshake.Part1
import RfcFormTcpReading
import TcpProtoSpec.SendStream
import TcpLayer.Effect.Seq.Constants

/-! # Deadlines and recorded expiries of a silent dial

A sent SYN arms or extends the timer. A first lower deferral can arm it
before a send, and an expiry rearms it if the connection stays open.
The timestamp bound uses only the entries of the record. -/

open Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSynExpiry

variable {Message : Type} {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)}

/-- Timer anchors in the record of a silent active open. Repeated deferrals
do not start the timer again. -/
def Arm (a : Agreed) (before : List (Entry Message)) : Entry Message → Prop
  | .sent x _ => x.seg.isSyn = true
  | .lowerDeferred _ _ syn => syn = true ∧ earliestRtoPosition a before = none
  | .timerExpired _ => True
  | _ => False

def LastArm (a : Agreed) (tr : List (Entry Message)) (k : Nat) (e : Entry Message) : Prop :=
  tr[k]? = some e ∧ Arm a (tr.take k) e ∧
    ∀ j, k < j → ∀ v, tr[j]? = some v → ¬ Arm a (tr.take j) v

/-- Each expiry was at least one then-current RTO after the latest anchor. -/
def Expiries (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Prop :=
  ∀ (i t : Nat), tr[i]? = some (.timerExpired t) →
    ∃ k e, LastArm a (tr.take i) k e ∧
      (e.time : Rat) + (rtoAfter p a (tr.take i)).rto ≤ t

/-- A finite deadline leaves at least one RTO after the latest anchor.
`FAR` cannot cause an expiry. -/
def Deadline (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (at_ : U64) : Prop :=
  at_ = seq.FAR ∨ ∃ k e, LastArm a tr k e ∧
    (e.time : Rat) + (rtoAfter p a tr).rto ≤ at_.val

private theorem LastArm.snoc {v : Entry Message} (arm : Arm a tr v) :
    LastArm a (tr ++ [v]) tr.length v := by
  refine ⟨by simp, by simpa, ?_⟩
  intro j later e found
  have inside := (List.getElem?_eq_some_iff.mp found).1
  simp only [List.length_append, List.length_singleton] at inside
  omega

private theorem Expiries.snoc {v : Entry Message} (before : Expiries p a tr)
    (new : ∀ (t : Nat), v = .timerExpired t →
      ∃ k e, LastArm a tr k e ∧ (e.time : Rat) + (rtoAfter p a tr).rto ≤ t) :
    Expiries p a (tr ++ [v]) := by
  intro i t found
  by_cases old : i < tr.length
  · rw [List.take_append_of_le_length old.le]
    exact before i t (by rwa [List.getElem?_append_left old] at found)
  · have inside := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at inside
    have eq : i = tr.length := by omega
    subst i
    rw [List.take_append_of_le_length (le_refl _), List.take_length]
    exact new t (by simpa using found)

/-- A new anchor sets a deadline no earlier than its time plus the record RTO. -/
private theorem deadline_armed {v : Entry Message} {at_ : U64} {nativeRto : Nat}
    (arm : Arm a tr v)
    (rto : (rtoAfter p a (tr ++ [v])).rto ≤ nativeRto)
    (deadline : at_ = seq.FAR ∨ min (v.time + nativeRto) seq.FAR.val ≤ at_.val) :
    Deadline p a (tr ++ [v]) at_ := by
  rcases deadline with far | lower
  · exact .inl far
  by_cases far : at_ = seq.FAR
  · exact .inl far
  have within : at_.val ≤ seq.FAR.val := by
    have bound := at_.hBounds
    change at_.val < 18446744073709551616 at bound
    rw [seq.FAR_val]
    omega
  have finite := lt_of_le_of_ne within (fun same => far (UScalar.eq_of_val_eq same))
  have bound : v.time + nativeRto ≤ at_.val := by omega
  have cast : (v.time : Rat) + nativeRto ≤ at_.val := by exact_mod_cast bound
  exact .inr ⟨_, _, LastArm.snoc arm, (add_le_add (le_refl _) rto).trans cast⟩

/-- A record suffix that adds no expiry keeps the earlier expiry bounds. -/
theorem Expiries.snoc_nonexpiry {v : Entry Message} (before : Expiries p a tr)
    (new : ∀ (t : Nat), v ≠ .timerExpired t) : Expiries p a (tr ++ [v]) :=
  before.snoc fun t eq => (new t eq).elim

/-- A send or first deferral sets its new deadline and keeps all earlier expiries. -/
theorem arm {v : Entry Message} {at_ : U64} {nativeRto : Nat}
    (before : Expiries p a tr) (anchor : Arm a tr v)
    (noExpiry : ∀ (t : Nat), v ≠ .timerExpired t)
    (rto : (rtoAfter p a (tr ++ [v])).rto ≤ nativeRto)
    (deadline : at_ = seq.FAR ∨ min (v.time + nativeRto) seq.FAR.val ≤ at_.val) :
    Expiries p a (tr ++ [v]) ∧ Deadline p a (tr ++ [v]) at_ :=
  ⟨before.snoc_nonexpiry noExpiry, deadline_armed anchor rto deadline⟩

/-- Reaching a finite deadline records an on-time expiry, independently of
whether the call closes the row or rearms it. -/
theorem Expiries.expire {at_ : U64} {t : Nat} (before : Expiries p a tr)
    (timer : Deadline p a tr at_) (finite : at_ ≠ seq.FAR) (due : at_.val ≤ t) :
    Expiries p a (tr ++ [.timerExpired t]) := by
  obtain ⟨k, e, last, bound⟩ := timer.resolve_left finite
  have cast : (at_.val : Rat) ≤ t := by exact_mod_cast due
  exact before.snoc fun _ eq => by cases eq; exact ⟨k, e, last, bound.trans cast⟩

theorem Expiries.append_nonexpiries {suffix : List (Entry Message)} (before : Expiries p a tr)
    (quiet : ∀ v ∈ suffix, ∀ t, v ≠ .timerExpired t) : Expiries p a (tr ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil => simpa using before
  | append_singleton rest v ih =>
    rw [← List.append_assoc]
    exact (ih (fun e member => quiet e (List.mem_append_left _ member))).snoc_nonexpiry
      (quiet v (List.mem_append_right _ List.mem_cons_self))

/-- When a finite timer expires, the record keeps its bound and the new
deadline is read against the expiry. A row that closes can use `FAR`. -/
theorem expire {at_ next : U64} {t nativeRto : Nat} (before : Expiries p a tr)
    (timer : Deadline p a tr at_) (finite : at_ ≠ seq.FAR) (due : at_.val ≤ t)
    (rto : (rtoAfter p a (tr ++ [.timerExpired t])).rto ≤ nativeRto)
    (deadline : next = seq.FAR ∨ min (t + nativeRto) seq.FAR.val ≤ next.val) :
    Expiries p a (tr ++ [.timerExpired t]) ∧ Deadline p a (tr ++ [.timerExpired t]) next :=
  ⟨before.expire timer finite due, deadline_armed trivial rto deadline⟩

/-- A record entry that neither anchors the timer nor changes the RTO
preserves its deadline. -/
theorem Deadline.frame {v : Entry Message} {at_ : U64}
    (before : Deadline p a tr at_) (quiet : ¬ Arm a tr v)
    (same : (rtoAfter p a (tr ++ [v])).rto = (rtoAfter p a tr).rto) :
    Deadline p a (tr ++ [v]) at_ := by
  rcases before with far | ⟨k, e, ⟨foundArm, arm, last⟩, bound⟩
  · exact .inl far
  have inside := (List.getElem?_eq_some_iff.mp foundArm).1
  refine .inr ⟨k, e, ⟨?_, ?_, ?_⟩, same ▸ bound⟩
  · simpa [List.getElem?_append_left inside] using foundArm
  · rwa [List.take_append_of_le_length inside.le]
  · intro j later w found
    by_cases old : j < tr.length
    · rw [List.take_append_of_le_length old.le]
      exact last j later w (by rwa [List.getElem?_append_left old] at found)
    · have within := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at within
      have eq : j = tr.length := by omega
      subst j
      have sameEntry : v = w := by simpa using found
      subst w
      simpa using quiet

/-- An extension without timer anchors leaves the deadline paired with the
same entry when the RTO stays fixed. -/
theorem Deadline.append_frame {suffix : List (Entry Message)} {at_ : U64}
    (before : Deadline p a tr at_)
    (quiet : ∀ e ∈ suffix, ∀ pre, ¬ Arm a pre e)
    (same : (rtoAfter p a (tr ++ suffix)).rto = (rtoAfter p a tr).rto) :
    Deadline p a (tr ++ suffix) at_ := by
  rcases before with far | ⟨k, e, ⟨anchor, arm, latest⟩, bound⟩
  · exact .inl far
  have inside := (List.getElem?_eq_some_iff.mp anchor).1
  refine .inr ⟨k, e, ⟨?_, ?_, ?_⟩, same ▸ bound⟩
  · rwa [List.getElem?_append_left inside]
  · rwa [List.take_append_of_le_length inside.le]
  · intro j later v found
    by_cases old : j < tr.length
    · rw [List.take_append_of_le_length old.le]
      exact latest j later v (by rwa [List.getElem?_append_left old] at found)
    · rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at found
      exact quiet v (List.mem_of_getElem? found) _

/-- A freshly opened connection has no expiry to justify. -/
theorem Expiries.start (quiet : ∀ t, .timerExpired t ∉ tr) : Expiries p a tr :=
  fun _ t found => (quiet t (List.mem_of_getElem? found)).elim

/-- The portion of an active-open record before any input from the peer. -/
def SilentDial (inc : Inc Message) : Prop :=
  activeOpen inc.log = true ∧
    (∀ x m, .received x m ∉ entries inc.log) ∧
    (sndState inc.agreed (proj (entries inc.log))).synAcked = false

/-- Extending a record cannot recover its silence after a recorded receive
or an acknowledgment of its SYN. The active-open marker stays the same
during one incarnation. -/
theorem SilentDial.of_extension {before after : Inc Message} {suffix : List (Entry Message)}
    (silence : SilentDial after) (log : entries after.log = entries before.log ++ suffix)
    (agreed : after.agreed = before.agreed) (opened : activeOpen after.log = activeOpen before.log) :
    SilentDial before := by
  refine ⟨opened ▸ silence.1, fun x m seen => silence.2.1 x m (log ▸ List.mem_append_left _ seen), ?_⟩
  have unacked := silence.2.2
  rw [agreed, log, SendStream.proj_append] at unacked
  cases acked : (sndState before.agreed (proj (entries before.log))).synAcked
  · rfl
  · exact Bool.noConfusion (unacked.symm.trans (SendStream.sndState_synAcked_append _ _ _ acked))

/-- A receive in any part of the record ends the hypothesis of the invariant. -/
theorem not_silent_of_received {inc : Inc Message} {x : Rx} {m : RecvMore}
    (seen : .received x m ∈ entries inc.log) : ¬ SilentDial inc :=
  fun silent => silent.2.1 x m seen

theorem not_silent_of_appended_receive {inc inc' : Inc Message} {x : Rx} {m : RecvMore}
    {rest : List (Entry Message)}
    (log : entries inc'.log = entries inc.log ++ .received x m :: rest) : ¬ SilentDial inc' :=
  not_silent_of_received (log ▸ List.mem_append_right _ List.mem_cons_self)

theorem unheard {log : List (Entry Message)} (shape : ShapeOk log)
    (quiet : ∀ x m, .received x m ∉ log) : rxs (proj log) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x seen
  obtain ⟨received, member, isRx⟩ := List.mem_filterMap.mp seen
  cases received <;> cases isRx
  obtain ⟨entry, inside, isEntry⟩ := List.mem_filterMap.mp member
  cases entry with
  | wire event =>
      obtain rfl := Option.some.inj isEntry
      exact shape _ inside
  | received r more =>
      cases isEntry
      exact quiet _ more inside
  | user _ call => cases call <;> cases isEntry
  | _ => cases isEntry

theorem peerSyn_none_of_unheard {p : List Event} (quiet : rxs p = []) : peerSyn p = none := by
  cases found : peerSyn p with
  | none => rfl
  | some x => simpa [quiet] using (TcpProtoSpec.Handshake.peerSyn_mem found).1

theorem SilentDial.peerSyn_none {inc : Inc Message} (silent : SilentDial inc)
    (shape : ShapeOk (entries inc.log)) : peerSyn (proj (entries inc.log)) = none :=
  peerSyn_none_of_unheard (unheard shape silent.2.1)

/-- A suffix with no OPEN call leaves the active-open marker fixed. -/
theorem activeOpen_frame {inc inc' : Inc Message} {suffix : List (Entry Message)}
    (log : entries inc'.log = entries inc.log ++ suffix)
    (noOpen : lastCall suffix (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) = none) : activeOpen inc'.log = activeOpen inc.log := by
  let opens : UserCall → Option Bool := fun c => match c with
    | .openActive .. => some true
    | .openPassive _ => some false
    | _ => none
  change lastCall suffix opens = none at noOpen
  change (lastCall (entries inc'.log) opens == some true) =
    (lastCall (entries inc.log) opens == some true)
  rw [log, lastCall_append, noOpen]
  rfl

/-- A live silent dial has both its expiry history and its deadline. -/
def Row {B E : Type} (row : conn.Conn B E) (inc : Inc Message) : Prop :=
  SilentDial inc → row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen →
    Expiries tcpEndpointConfig.rto inc.agreed (entries inc.log) ∧
      Deadline tcpEndpointConfig.rto inc.agreed (entries inc.log) row.incarnation.timers.retransmit

theorem Row.of_not_silent {B E : Type} {row : conn.Conn B E} {inc : Inc Message}
    (ended : ¬ SilentDial inc) : Row row inc :=
  fun silent _ _ => (ended silent).elim

theorem Row.start {B E : Type} {row : conn.Conn B E} {inc : Inc Message}
    (noExpiry : ∀ t, .timerExpired t ∉ entries inc.log)
    (unarmed : row.incarnation.timers.retransmit = seq.FAR) : Row row inc :=
  fun _ _ _ => ⟨Expiries.start noExpiry, .inl unarmed⟩

/-- A timer step over the entries of a silent dial gives the row invariant
for the extended reading. -/
theorem Row.extend {B E : Type} {row next : conn.Conn B E} {inc inc' : Inc Message}
    {suffix : List (Entry Message)} (before : Row row inc)
    (live : row.incarnation.state ≠ .Closed) (connected : row.incarnation.state ≠ .Listen)
    (log : entries inc'.log = entries inc.log ++ suffix)
    (agreed : inc'.agreed = inc.agreed) (opened : activeOpen inc'.log = activeOpen inc.log)
    (carry : SilentDial inc → Expiries tcpEndpointConfig.rto inc.agreed (entries inc.log) →
      Deadline tcpEndpointConfig.rto inc.agreed (entries inc.log) row.incarnation.timers.retransmit →
      Expiries tcpEndpointConfig.rto inc.agreed (entries inc.log ++ suffix) ∧
        Deadline tcpEndpointConfig.rto inc.agreed (entries inc.log ++ suffix)
          next.incarnation.timers.retransmit) :
    Row next inc' := by
  intro silent _ _
  have prior := silent.of_extension log agreed opened
  obtain ⟨expiries, deadline⟩ := before prior live connected
  simpa only [agreed, log] using carry prior expiries deadline

theorem Row.frame {B E : Type} {row next : conn.Conn B E} {inc nextInc : Inc Message}
    (before : Row row inc) (log : nextInc.log = inc.log) (agreed : nextInc.agreed = inc.agreed)
    (state : next.incarnation.state = row.incarnation.state)
    (timer : next.incarnation.timers.retransmit = row.incarnation.timers.retransmit) :
    Row next nextInc := by
  simpa only [Row, SilentDial, log, agreed, state, timer] using before

/-- The row frame for entries that do not arm or expire the timer and leave
the record's RTO alone. -/
theorem Row.frame_entries {B E : Type} {row next : conn.Conn B E} {inc inc' : Inc Message}
    {suffix : List (Entry Message)} (before : Row row inc)
    (state : next.incarnation.state = row.incarnation.state)
    (timer : next.incarnation.timers.retransmit = row.incarnation.timers.retransmit)
    (log : entries inc'.log = entries inc.log ++ suffix)
    (agreed : inc'.agreed = inc.agreed) (opened : activeOpen inc'.log = activeOpen inc.log)
    (quiet : ∀ e ∈ suffix, ∀ pre, ¬ Arm inc.agreed pre e)
    (same : (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ suffix)).rto =
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).rto) :
    Row next inc' := by
  intro silent closed listening
  obtain ⟨expiries, deadline⟩ := before (silent.of_extension log agreed opened)
    (state ▸ closed) (state ▸ listening)
  rw [agreed, log, timer]
  exact ⟨expiries.append_nonexpiries (fun e member t eq => quiet e member [] (eq ▸ trivial)),
    deadline.append_frame quiet same⟩

end TcpLayerSynExpiry
