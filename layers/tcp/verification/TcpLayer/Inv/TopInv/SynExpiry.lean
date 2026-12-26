import RfcFormTcpReading
import TcpLayer.Effect.Seq.Constants

/-! # Deadlines and recorded expiries of a silent dial

A sent SYN arms or extends the timer. A first lower deferral can arm it
before a send, and an expiry rearms it if the connection stays open.
The entry bound stays with the record even when the row closes. -/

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

/-- A freshly opened connection has no expiry to justify. -/
theorem Expiries.start (quiet : ∀ t, .timerExpired t ∉ tr) : Expiries p a tr :=
  fun _ t found => (quiet t (List.mem_of_getElem? found)).elim

/-- The portion of an active-open record before any input from the peer. -/
def SilentDial (inc : Inc Message) : Prop :=
  activeOpen inc.log = true ∧
    (∀ x m, .received x m ∉ entries inc.log) ∧
    (sndState inc.agreed (proj (entries inc.log))).synAcked = false

/-- The expiry timestamps belong to the record even after the native row is gone. -/
def Record (inc : Inc Message) : Prop :=
  SilentDial inc → Expiries tcpEndpointConfig.rto inc.agreed (entries inc.log)

/-- The record of the live row also reads the armed deadline. -/
def Row {B E : Type} (row : conn.Conn B E) (inc : Inc Message) : Prop :=
  Record inc ∧ (SilentDial inc → row.incarnation.state ≠ .Closed → row.incarnation.state ≠ .Listen →
    Deadline tcpEndpointConfig.rto inc.agreed (entries inc.log) row.incarnation.timers.retransmit)

theorem Row.start {B E : Type} {row : conn.Conn B E} {inc : Inc Message}
    (noExpiry : ∀ t, .timerExpired t ∉ entries inc.log)
    (unarmed : row.incarnation.timers.retransmit = seq.FAR) : Row row inc :=
  ⟨fun _ => Expiries.start noExpiry, fun _ _ _ => .inl unarmed⟩

theorem Row.frame {B E : Type} {row next : conn.Conn B E} {inc nextInc : Inc Message}
    (before : Row row inc) (log : nextInc.log = inc.log) (agreed : nextInc.agreed = inc.agreed)
    (state : next.incarnation.state = row.incarnation.state)
    (timer : next.incarnation.timers.retransmit = row.incarnation.timers.retransmit) :
    Row next nextInc := by
  simpa only [Row, Record, SilentDial, log, agreed, state, timer] using before

end TcpLayerSynExpiry
