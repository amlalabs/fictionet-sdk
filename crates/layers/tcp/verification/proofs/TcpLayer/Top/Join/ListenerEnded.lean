import RfcFormTcpTimerFront
import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Lemmas.Late.SameEvents
import TcpLayer.Lemmas.ReceiveGives.Told
import TcpLayer.Top.Join.RecordOpened

/-! # What ends the connection of a listener

RFC 9293 3.10.7.2: in LISTEN a segment opens a connection or changes nothing, and no timer runs. So a connection that never
took a SYN, and that no active OPEN began, is over only when its user closed, aborted or released it (`ended_by_user`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- The entries of a connection log that took no SYN are of no segment. -/
theorem noSegments_of_synless (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) {c : Inc Msg} (member : c ∈ cs nm) (carried : proj (entries c.carried) = [])
    (synless : peerSyn c.proto = none) (passive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries c.log) :
    NoSegments c.proto := by
  have whole : c.carried ++ c.own.take c.own.length = c.log := by rw [List.take_length]; rfl
  have none_ := noSegments_until reads inside member (by rw [carried]; exact fun _ no => nomatch no) c.own.length (whole ▸ passive)
    fun _ r there taken syn => by
      rw [whole] at there
      have := List.find?_eq_none.mp synless r (List.mem_filterMap.mpr ⟨_, there, rfl⟩)
      simp [syn, taken] at this
  rwa [whole] at none_

/-- An entry that a listener's log may have: none of a timer, of a broken segment or of memory that was taken back. -/
def Listening : Entry Msg → Prop
  | .lowerDeferred .. | .timerExpired _ | .optionReset .. | .reclaimed _ => False
  | _ => True

section reading

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
  (clean : AllListenStartClean (cs nm)) (logged : OnlyLogged log) (opened : OpenedLog log)
include reads inside clean logged opened

/-- With no segment, no end and no active OPEN before it, an event of a log gives no other entry. -/
theorem listening_of_own {k : Nat} {c : Inc Msg} (at_ : (cs nm)[k]? = some c) {front rest : List (Ev Msg)}
    {ev : Ev Msg} (split : c.own = front ++ ev :: rest) (still : Unmoved (proj (entries (c.carried ++ front))))
    (passive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries (c.carried ++ front)) :
    ∀ e ∈ entries [ev], Listening e := by
  have record := reads.1 nm inside
  have member := List.mem_of_getElem? at_
  have timer := no_timer_in_own record clean (opened.timer nm) at_ split still passive
  obtain ⟨_, -, fits, -⟩ := record.2.2.2.2.2.2.2.2 c member
  have fits := fits ev (by simp [split])
  obtain ⟨i, x, atLog, is, -, ⟨-, paired, -⟩, now_⟩ := place_of_own reads inside member (k := front.length) (e := ev) (by simp [split])
  rw [split, List.take_left] at now_
  intro e gives
  cases ev with
  | entry =>
    obtain rfl := List.mem_singleton.mp gives
    cases e with
    | lowerDeferred | timerExpired => cases timer
    | reclaimed t => exact logged.nothing_reclaimed nm x t (List.mem_of_getElem? atLog) is
    | optionReset => exact fits
    | _ => trivial
  | rebuilt =>
    obtain rfl := List.mem_singleton.mp gives
    cases e <;> trivial
  | dropped => cases gives
  | reset =>
    have rule := reads.2.1 i _ atLog
    have pair := paired (by rw [is]; rfl)
    simp only [EvOk, is, pair] at rule
    have inactive : activeOpen (c.carried ++ front) = false := Bool.eq_false_iff.mpr fun active =>
      let ⟨_, _, _, _, there⟩ := active_mem active
      passive _ _ _ _ there
    cases (holds_no_pair now_ (.of_unmoved still) inactive).symm.trans rule

/-- So the log of a listener has no other entry. -/
theorem listening_of_still {k : Nat} {c : Inc Msg} (at_ : (cs nm)[k]? = some c) {front rest : List (Ev Msg)}
    (split : c.own = front ++ rest) (still : Unmoved (proj (entries (c.carried ++ front))))
    (passive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries (c.carried ++ front)) :
    ∀ e ∈ entries (c.carried ++ front), Listening e := by
  have openFirst := opened.first nm
  intro e there
  obtain ⟨ev, there, gives⟩ := TcpLayerReceiveGives.mem_entries.mp there
  rcases List.mem_append.mp there with old | new
  · refine carried_of_own (Q := fun ev => ∀ e ∈ entries [ev], Listening e) (reads.1 nm inside) clean openFirst
      (passiveFirst_of_hostRules reads.2 nm) (activeNoPassiveIcmp_of_hostReads reads inside openFirst)
      (fun ev setting e gives => ?_) (fun _ _ e gives => ?_)
      (fun at_ split quiet => listening_of_own reads inside clean logged opened at_ split (.of_nil quiet)) k c at_ ev old e gives
    · cases ev with
      | entry | rebuilt => obtain rfl := List.mem_singleton.mp gives; cases e <;> trivial
      | _ => cases setting
    · obtain rfl := List.mem_singleton.mp gives; trivial
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem new
    rw [← List.append_assoc, entries_append, SendStream.proj_append, Unmoved, List.filter_append] at still
    refine listening_of_own reads inside clean logged opened at_ (rest := b ++ rest) (by simp [split])
      (List.append_eq_nil_iff.mp still).1 (fun t la b' r there => ?_) e gives
    exact passive t la b' r (by rw [← List.append_assoc, entries_append]; exact List.mem_append_left _ there)

/-- The connection of a listener that took no SYN is over only when its user closed, aborted or released it. -/
theorem ended_by_user {c : Inc Msg} (member : c ∈ cs nm) (over : ended c.proto = true) (synless : peerSyn c.proto = none)
    (passive : ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries c.log) :
    ∃ t call, .user t call ∈ entries c.log ∧ (call = .close ∨ call = .abort ∨ call = .release) := by
  have record := reads.1 nm inside
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  have carried := TcpLayerLate.carried_quiet record (TcpLayerReceiveGives.stays_of_logged reads logged nm) clean at_
  have quiet := noSegments_of_synless reads inside member carried synless passive
  obtain ⟨t, cause, closed⟩ := closed_of_ended quiet over
  rw [proto_split, carried, List.nil_append] at closed
  obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp closed
  obtain ⟨ev, own, gives⟩ := TcpLayerReceiveGives.mem_entries.mp listed
  obtain ⟨front, rest, split⟩ := List.append_of_mem own
  have whole : entries c.log = entries (c.carried ++ front) ++ e :: entries rest := by
    unfold Conn.log
    rw [split, ← List.append_assoc, entries_append, show entries (ev :: rest) = entries [ev] ++ entries rest from
      entries_append [ev] rest, show entries [ev] = [e] by cases ev <;> first | rw [List.mem_singleton.mp gives]; rfl | cases gives]
    rfl
  obtain ⟨_, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c member
  have proto : c.proto = proj (entries (c.carried ++ front)) ++ .closed t cause :: proj (entries rest) := by
    rw [Conn.proto, whole, SendStream.proj_append]; simp [proj, is]
  rw [proto] at quiet
  have valid : ValidTraceUntimed _ _ _ _ _ c.proto := trace.valid_trace
  rw [proto] at valid
  have live := ended_prefix_false valid (List.cons_ne_nil _ _)
  rw [whole] at trace passive
  have still : Unmoved (proj (entries (c.carried ++ front))) := List.filter_eq_nil_iff.mpr fun w there moved => by
    cases w with
    | sent => exact quiet.left _ there (.inl ⟨_, rfl⟩)
    | received => exact quiet.left _ there (.inr ⟨_, rfl⟩)
    | closed =>
      obtain ⟨_, place⟩ := List.mem_iff_getElem?.mp there
      exact Bool.false_ne_true (live.symm.trans (List.any_eq_true.mpr ⟨_, mem_withPrefix_of_getElem? _ place, rfl⟩))
    | _ => cases moved
  have listening := listening_of_still reads inside clean logged opened at_ split still fun _ _ _ _ there =>
    passive _ _ _ _ (List.mem_append_left _ there)
  by_contra none_
  have stays {t : Nat} {call : UserCall} (there : .user t call ∈ entries (c.carried ++ front)) :
      ¬ (call = .close ∨ call = .abort ∨ call = .release) := fun left =>
    none_ ⟨t, call, whole ▸ List.mem_append_left _ there, left⟩
  refine no_close_of_noSegments trace quiet.left (fun e there => ⟨fun t => ⟨?_, ?_, ?_⟩, ?_⟩) (fun j t call => ?_)
    (fun j t _ _ expired => ?_) (fun _ _ _ _ stalled => ?_) t cause ?_
  · rintro rfl; exact stays there (.inr (.inl rfl))
  · rintro rfl; exact stays there (.inr (.inr rfl))
  · rintro rfl; exact listening _ there
  · rintro _ _ _ rfl; exact listening _ there
  · exact (stays (List.mem_of_getElem? call) (.inl rfl)).elim
  · exact (listening _ (List.mem_of_getElem? expired)).elim
  · obtain ⟨_, _, there⟩ := stall_of_noSegments quiet.left stalled
    exact listening _ there
  · cases e with
    | wire => exact congrArg _ (Option.some.inj is)
    | user _ call => cases call <;> cases is
    | _ => cases is

end reading

#print axioms ended_by_user

end TcpLayerTopJoin
