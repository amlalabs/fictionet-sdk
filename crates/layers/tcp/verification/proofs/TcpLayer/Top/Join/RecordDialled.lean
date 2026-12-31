import TcpLayer.Lemmas.ReceiveGives.Told
import TcpLayer.Lemmas.Recoverable.ListenStart
import TcpLayer.Lemmas.RowAsLog.UserCalls
import TcpLayer.Top.Join.RecordHeld
import TcpLayer.Top.Join.RecordPeer

/-! # A record with no passive OPEN sends where an active OPEN told it

"In the case of an active OPEN ... the remote socket" is given by the call (RFC 9293 3.10.1), and only a passive OPEN takes it
from the segment that comes. So each segment sent on a record with no passive OPEN goes to a remote socket that an active OPEN on
the record names (`dialled_of_sent`), however many connections the record has had. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- What a log has before any segment, and with no active OPEN. -/
private def Bare (evs : List (Ev Message)) : Prop :=
  NoSegments (proj (entries evs)) ∧ ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries evs

private theorem Bare.of_prefix {evs early : List (Ev Message)} (bare : Bare evs) (front : early <+: evs) : Bare early := by
  obtain ⟨_, rfl⟩ := front
  unfold Bare at bare
  rw [entries_append, proj_append] at bare
  exact ⟨fun w there => bare.1 w (List.mem_append_left _ there), fun _ _ _ _ there => bare.2 _ _ _ _ (List.mem_append_left _ there)⟩

/-- The settings that a log hands on have no OPEN. -/
theorem undialled_settings (evs : List (Ev Message)) (t : Nat) (here : Option Address) (b : Bool) (route : Option (List Nat)) :
    Entry.user t (.openActive here b route) ∉ entries (settingsCarried evs) := fun there => by
  obtain ⟨e, inside, is⟩ := TcpLayerReceiveGives.mem_entries.mp there
  have kept := (List.mem_filter.mp inside).2
  cases e <;> simp [entries] at is <;> subst is <;> cases kept

private theorem Bare.settings (evs : List (Ev Message)) : Bare (settingsCarried evs) :=
  ⟨by rw [settingsCarried_proj]; exact fun _ no => (nomatch no), undialled_settings evs⟩

private theorem Bare.nil : Bare ([] : List (Ev Message)) := ⟨fun _ no => (nomatch no), fun _ _ _ _ no => (nomatch no)⟩

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
include reads inside

/-- What a reopened connection log has before its first segment. -/
private theorem bare_of_reopened {k : Nat} {c : Inc Message} (place : (cs nm)[k]? = some c) (again : c.start = .reopened)
    {evs : List (Ev Message)} (early : evs <+: c.log) (begins : phase c.agreed (proj (entries evs)) = .start) : Bare evs := by
  have record := reads.1 nm inside
  cases k with
  | zero => cases again.symm.trans (first_of_recReads record place).1
  | succ k =>
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)
    obtain ⟨_, ⟨-, -, carried⟩, -⟩ := follows_at none _ k _ c record.2.1 before place
    simp only [again] at carried
    obtain ⟨_, y, m, -, taken, carried⟩ := carried
    have long : ¬ c.carried <+: evs := fun ⟨more, whole⟩ => by
      have syn := peerSyn_isSome_mono _ (proj (entries more)) (carries_syn record (List.mem_of_getElem? place) carried taken)
      rw [← proj_append, ← Uniq.entries_append, whole] at syn
      have none_ := phase_eq_start_iff c.agreed (proj (entries evs))
      simp [begins, isStartPhase] at none_
      simp [none_.1] at syn
    have short := (List.prefix_or_prefix_of_prefix early (List.prefix_append c.carried c.own)).resolve_right long
    rw [carried, reopenCarried, List.prefix_concat_iff] at short
    exact short.elim (fun whole => (long (by rw [whole, carried, reopenCarried])).elim) (Bare.settings _).of_prefix

variable (dials : ∀ x ∈ subLog nm log, ∀ t w, x.ev ≠ .entry (.user t (.openPassive w)))
include dials

/-- No connection log of the record has a passive OPEN. -/
private theorem unlistened {k : Nat} {c : Inc Message} (place : (cs nm)[k]? = some c) (t : Nat) (w : Option Address) :
    Entry.user t (.openPassive w) ∉ entries c.log := fun there =>
  let ⟨x, onRecord, is⟩ := TcpLayerRowAsLog.user_told (reads.1 nm inside) k c place there
  dials x onRecord t w is

/-- While it has no active OPEN, a connection log that starts bare has no segment. -/
private theorem bare_of_undialled {k : Nat} {c : Inc Message} (place : (cs nm)[k]? = some c) (bare : Bare c.carried) (n : Nat)
    (undialled : ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries (c.carried ++ c.own.take n)) :
    Bare (c.carried ++ c.own.take n) := by
  refine ⟨noSegments_of_unheard reads inside (List.mem_of_getElem? place) bare.1 n undialled fun opened => ?_, undialled⟩
  obtain ⟨e, there, opens⟩ := List.any_eq_true.mp opened
  have whole : c.log = (c.carried ++ c.own.take n) ++ c.own.drop n := by rw [List.append_assoc, List.take_append_drop]; rfl
  cases e with
  | user t call =>
    cases call with
    | openActive => exact (undialled _ _ _ _ there).elim
    | openPassive w =>
      exact (unlistened reads inside dials place t w (by rw [whole, entries_append]; exact List.mem_append_left _ there)).elim
    | _ => cases opens
  | _ => cases opens

/-- A connection log that did not reopen starts bare. -/
private theorem bare_of_start : ∀ (k : Nat) (c : Inc Message), (cs nm)[k]? = some c → c.start ≠ .reopened → Bare c.carried := by
  have record := reads.1 nm inside
  intro k
  induction k with
  | zero => intro c place _; rw [(first_of_recReads record place).2]; exact .nil
  | succ k ih =>
    intro c place other
    obtain ⟨d, before⟩ : ∃ d, (cs nm)[k]? = some d :=
      ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)⟩
    obtain ⟨b, ⟨-, next, carried⟩, -⟩ := follows_at none _ k d c record.2.1 before place
    cases start : c.start with
    | fresh => simp only [start] at carried; exact carried ▸ .nil
    | resumed => simp only [start] at carried
    | reopened => exact (other start).elim
    | listen =>
      simp only [start] at carried next
      have member := List.mem_of_getElem? before
      obtain ⟨_, _, split⟩ := List.append_of_mem member
      obtain ⟨begins, passive, -⟩ := TcpLayerTopRecoverable.listen_start_facts reads inside split
        (TcpLayerTopRecoverable.carried_not_ended reads inside d member) (next.resolve_right nofun).symm
      change phase d.agreed (proj (entries (startPrefix d.agreed d.log))) = .start at begins
      change activeOpen (startPrefix d.agreed d.log) = false at passive
      have early := startPrefix_prefix d.agreed d.log
      have bare : Bare (startPrefix d.agreed d.log) := by
        generalize startPrefix d.agreed d.log = evs at begins passive early
        by_cases again : d.start = .reopened
        · exact bare_of_reopened reads inside before again early begins
        have old := ih d before again
        refine (List.prefix_or_prefix_of_prefix early (List.prefix_append d.carried d.own)).elim old.of_prefix fun long => ?_
        obtain ⟨more, rfl⟩ := long
        have undialled : ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries (d.carried ++ more) :=
          fun _ _ _ _ there => Bool.false_ne_true (passive.symm.trans (active_of_opened there fun t w opened =>
            unlistened reads inside dials before t w (by
              obtain ⟨_, whole⟩ := early
              rw [← whole, entries_append]; exact List.mem_append_left _ opened)).2)
        rw [List.prefix_iff_eq_take.mp ((List.prefix_append_right_inj _).mp early)] at undialled ⊢
        exact bare_of_undialled reads inside dials before old _ undialled
      have settings := Bare.settings (d.log.drop (startPrefix d.agreed d.log).length)
      rw [show c.carried = _ from carried, listenCarried_eq]
      unfold Bare
      rw [entries_append, proj_append, settingsCarried_proj, List.append_nil]
      exact ⟨bare.1, fun _ _ _ _ there => (List.mem_append.mp there).elim (bare.2 _ _ _ _) (settings.2 _ _ _ _)⟩

/-- The far end of a connection log that has a segment is one that an active OPEN names. -/
private theorem dialled_of_log : ∀ (k : Nat) (c : Inc Message), (cs nm)[k]? = some c → ¬ NoSegments c.proto →
    Dialled (subLog nm log) c.pair := by
  have record := reads.1 nm inside
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c place some_
    by_cases again : c.start = .reopened
    · cases k with
      | zero => cases again.symm.trans (first_of_recReads record place).1
      | succ k =>
        have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp place).1)
        obtain ⟨b, ⟨-, next, -⟩, -⟩ := follows_at none _ k _ c record.2.1 before place
        rw [show c.toConn.start = .reopened from again] at next
        obtain ⟨r, last, -⟩ := nextStart_reopened _ b (next.resolve_right nofun).symm
        rw [(pairsLinked_at _ k _ c record.2.2.1 before place).resolve_right (by simp [again])]
        exact ih k (Nat.lt_succ_self k) _ before fun none_ => none_ _ (List.mem_of_getLast? last) (.inr ⟨r, rfl⟩)
    · by_contra undialled
      have bare := bare_of_start reads inside dials k c place again
      have := bare_of_undialled reads inside dials place bare c.own.length
      rw [List.take_length] at this
      refine some_ (this fun t here b route there => ?_).1
      rcases List.mem_append.mp (entries_append .. ▸ there) with old | own
      · exact bare.2 _ _ _ _ old
      · exact undialled (dialled_of_own reads inside (List.mem_of_getElem? place)
          (user_entry_mem (fun rebuilt => rebuilt_call_not_mem record place (List.mem_append_right _ rebuilt)) own))

/-- **Where a record with no passive OPEN sends.** -/
theorem dialled_of_sent {x : Tagged Message} (member : x ∈ subLog nm log) {tx : Tx} {more : SendMore}
    (sent : x.ev = .entry (.sent tx more)) : ∃ pair, x.pair = some pair ∧ Dialled (subLog nm log) pair := by
  obtain ⟨_, place⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨k, c, atC, own, tag⟩ := log_at (reads.1 nm inside) place
  refine ⟨c.pair, tag.2.1 (by rw [sent]; rfl), dialled_of_log reads inside dials k c atC fun none_ => none_ (.sent tx) ?_
      (.inl ⟨tx, rfl⟩)⟩
  exact List.mem_filterMap.mpr ⟨.sent tx more, mem_entries (.inl sent) (List.mem_append_right _ own), rfl⟩

#print axioms dialled_of_sent

end TcpLayerTopJoin
