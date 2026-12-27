import RfcFormTcpAborted
import RfcFormTcpHeldRebuilt
import TcpLayer.Lemmas.Recoverable.Extend

/-! # The calls of its user in a connection log

`user_told`: a call in a connection log of a record is an event of the record. What a log carries over from the one
before it was in that one.
`no_active_open`: a log that has not ended and whose last OPEN is passive has no active OPEN (RFC 9293 3.10.1:
an OPEN of a connection that exists is refused).
`current_is_last`: after all its events a record is in its last log. -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerRowAsLog

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

theorem user_told (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {t : Nat} {c : UserCall} :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → Entry.user t c ∈ entries z.log →
      ∃ x ∈ tl, x.ev = .entry (.user t c) := by
  intro k
  induction k with
  | zero =>
    intro z atZ member
    have inLog := user_entry_mem (rebuilt_call_not_mem reads atZ) member
    unfold Conn.log at inLog
    rw [(first_of_recReads reads atZ).2, List.nil_append] at inLog
    exact own_told reads atZ inLog
  | succ k ih =>
    intro z atZ member
    have inLog := user_entry_mem (rebuilt_call_not_mem reads atZ) member
    rcases List.mem_append.mp inLog with old | own
    · have inside := (List.getElem?_eq_some_iff.mp atZ).1
      have atY : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
      refine ih _ atY (mem_entries_of_entry ?_)
      obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none zs k zs[k] z reads.2.1 atY atZ
      change (match z.start with
        | .fresh => z.carried = []
        | .listen => z.carried = listenCarried zs[k].agreed zs[k].toConn.log
        | .reopened => ∃ x y m', zs[k].toConn.log.getLast? = some (.entry (.received x m')) ∧
            y.d.action = .process ∧ z.carried = reopenCarried zs[k].toConn.log y m'
        | .resumed _ => False) at carried
      cases start : z.start <;> rw [start] at carried
      case fresh => rw [carried] at old; cases old
      case listen =>
        rw [carried, listenCarried] at old
        rcases List.mem_append.mp old with front | set
        · exact (startPrefix_prefix _ _).subset front
        · exact List.mem_of_mem_drop (List.mem_filter.mp set).1
      case reopened =>
        obtain ⟨_, y, m, -, -, is⟩ := carried
        rw [is, reopenCarried] at old
        rcases List.mem_append.mp old with set | last
        · exact (List.mem_filter.mp set).1
        · cases List.mem_singleton.mp last
      case resumed => exact carried.elim
    · exact own_told reads atZ own
where
  own_told (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {t : Nat} {c : UserCall} {k : Nat} {z : Inc Message}
      (atZ : zs[k]? = some z) (own : Ev.entry (.user t c) ∈ z.own) : ∃ x ∈ tl, x.ev = .entry (.user t c) := by
    have events : Ev.entry (.user t c) ∈ (zs.map fun z => z.own).flatten :=
      List.mem_flatten.mpr ⟨z.own, List.mem_map.mpr ⟨z, List.mem_of_getElem? atZ, rfl⟩, own⟩
    rw [← reads.2.2.2.2.2.1] at events
    obtain ⟨x, inside, is⟩ := List.mem_map.mp events
    exact ⟨x, inside, is⟩
  mem_entries_of_entry {l : List (Ev Message)} {e : Entry Message} (listed : Ev.entry e ∈ l) : e ∈ entries l := by
    obtain ⟨a, b, split⟩ := List.append_of_mem listed
    rw [split, entries_append]
    simp [entries]

/-- The log a record is in after all its events is the last one, whole. -/
theorem current_is_last (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {c : Inc Message} {log : List (Ev Message)}
    (now : current zs tl.length = some (c, log)) : c ∈ zs ∧ log = c.log := by
  have length : tl.length = ((zs.map fun z => z.own).flatten).length := by
    simpa using congrArg List.length reads.2.2.2.2.2.1
  obtain ⟨last, is⟩ : ∃ last, zs.getLast? = some last := by
    cases zs with
    | nil => cases now
    | cons z rest => exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)⟩
  rw [length, current_last _ _ is] at now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj now)
  exact ⟨List.mem_of_getLast? is, rfl⟩

/-- An active OPEN in a log. -/
def activeCall : Entry Message → Bool
  | .user _ (.openActive _ _ _) => true
  | _ => false

theorem no_active_open {a : Agreed} {log : List (Ev Message)} {reopened : Bool}
    (calls : UserCallsStateOk a (entries log) reopened) (going : ended (proj (entries log)) = false)
    (listens_ : listens log = true) : (entries log).any activeCall = false := by
  unfold listens at listens_
  generalize entries log = whole at calls going listens_
  suffices all : ∀ tr after, whole = tr ++ after → (lastCall tr fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) = some true → tr.any activeCall = false from
    all whole [] (List.append_nil _).symm (eq_of_beq listens_)
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ _ _; rfl
  | append_singleton tr e ih =>
    intro after split last
    rw [List.append_assoc, List.singleton_append] at split
    rw [lastCall_append] at last
    rw [List.any_append]
    have quiet (none_ : activeCall e = false) (before : tr.any activeCall = false) :
        (tr.any activeCall || [e].any activeCall) = false := by simp [none_, before]
    cases e with
    | user t c =>
      cases c with
      | openActive => cases last
      | openPassive la =>
        refine quiet rfl ?_
        have rule := calls (tr, .user t (.openPassive la)) (by rw [split]; exact mem_prefixes_split _ _ _)
        have before : ended (proj tr) = false := by
          rw [split, proj_append] at going
          exact TcpLayerTopRecoverable.ended_prefix_false _ _ going
        change ¬ connectionLive a tr reopened = true at rule
        unfold connectionLive at rule
        rw [before] at rule
        simp only [Bool.not_false, Bool.and_true, Bool.or_eq_true, not_or] at rule
        refine List.any_eq_false.mpr fun x member isActive => rule.1 (List.any_eq_true.mpr ⟨x, member, ?_⟩)
        cases x with
        | user t c => cases c <;> first | rfl | cases isActive
        | _ => cases isActive
      | _ => exact quiet rfl (ih _ split last)
    | _ => exact quiet rfl (ih _ split last)

end TcpLayerRowAsLog
