import RfcFormTcpEndedReadings
import RfcFormTcpHeldRebuilt
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Handshake.SynRecv.ReceiveCursor
import TcpLayer.Lemmas.ReceiveGives.NoReopen
import TcpProtoSpec.ReceiveGives

/-! # Events that neither take a segment nor answer a call

The log may have events of a name between the last one the host logged and the next RECEIVE: a timer that ran out,
a limit that changed. When none of them is an arrival or a call (`Quiet`) they leave what RECEIVE may give
(`peerOctets_quiet`), and a log that has only such events since it began has nothing to give (`octets_at_start`:
RFC 9293 3.10.7.4 takes text from arrivals alone, and a first <SYN> is not yet in the ESTABLISHED STATE). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.Received (next_receive rest)

set_option autoImplicit false

namespace TcpLayerReceiveGives

/-- None of the events is an arrival or a call of the user. -/
structure Quiet {M : Type} (es : List (Ev M)) : Prop where
  noCall : ∀ e ∈ es, e.above = []
  noArrival : ∀ r m, Ev.entry (.received r m) ∉ es ∧ Ev.rebuilt (.received r m) ∉ es

theorem Quiet.noOpen {M : Type} {es : List (Ev M)} (quiet : Quiet es) : ∀ e ∈ es, e.isOpen = false := by
  intro e member
  have none_ := quiet.noCall e member
  unfold Ev.isOpen
  split
  · cases none_
  · cases none_
  · rfl

/-- Without an arrival the peer's stream stays. -/
theorem peerOctets_quiet (a : Agreed) (p : List Event) :
    ∀ q : List Event, (∀ r, .received r ∉ q) → peerOctets a (p ++ q) = peerOctets a p := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; rw [List.append_nil]
  | append_singleton q e ih =>
    intro none_
    rw [← ih fun r member => none_ r (List.mem_append_left _ member), ← List.append_assoc]
    unfold peerOctets
    rw [Received.recvOctets_snoc]
    unfold recvOctetStep
    cases e with
    | received r => exact (none_ r (by simp)).elim
    | sent t => dsimp only; split <;> rfl
    | _ => rfl

theorem rcvdData_of_start {a : Agreed} {p : List Event} (start : isStartPhase p = true) : rcvdData a p = 0 := by
  rw [← phase_eq_start_iff a] at start
  exact TcpLayerTopHandshakeSynRecv.rcvdData_zero_of_unsynchronized (by rw [beq_iff_eq.mp start]; nofun)

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged M)} {zs : List (Inc M)}
  {s : Inc M → Nat → List (Option Bool)} {h₀ : Inc M → Bool}

/-- An event of a record is in one of its logs. -/
private theorem in_log (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {e : Ev M}
    (member : e ∈ tl.map Tagged.ev) : ∃ (z : Inc M) (k : Nat), zs[k]? = some z ∧ e ∈ z.log := by
  rw [reads.2.2.2.2.2.1] at member
  obtain ⟨_, ofZ, own⟩ := List.mem_flatten.mp member
  obtain ⟨z, inZ, rfl⟩ := List.mem_map.mp ofZ
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp inZ
  exact ⟨z, k, at_, List.mem_append_right _ own⟩

/-- A call that the log of a record reads is one of the record's events. -/
theorem call_logged {es : List (Ev M)} (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (inside : ∀ e ∈ es, e ∈ tl.map Tagged.ev) {t : Nat} {c : UserCall} (member : Entry.user t c ∈ entries es) :
    Ev.entry (.user t c) ∈ es :=
  user_entry_mem (fun rebuilt => by
    obtain ⟨z, k, at_, inLog⟩ := in_log reads (inside _ rebuilt)
    exact rebuilt_call_not_mem reads at_ inLog) member

/-- Events of a record without a RECEIVE give no octet. -/
theorem none_given {es : List (Ev M)} (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (inside : ∀ e ∈ es, e ∈ tl.map Tagged.ev) (none_ : ∀ t d, Ev.entry (.user t (.receive d)) ∉ es) :
    receivedStream (entries es) = [] :=
  receivedStream_nil fun t d member => (none_ t d (call_logged reads inside member)).elim

/-- Quiet events of a record have no arrival for the protocol and give no octet. -/
theorem Quiet.reads {es : List (Ev M)} (quiet : Quiet es) (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (inside : ∀ e ∈ es, e ∈ tl.map Tagged.ev) :
    (∀ r, .received r ∉ proj (entries es)) ∧ receivedStream (entries es) = [] := by
  refine ⟨fun r member => ?_, none_given reads inside fun t d member => nomatch quiet.noCall _ member⟩
  obtain ⟨e, listed, is⟩ := List.mem_filterMap.mp member
  have event := (of_entries listed).imp_right fun h => h.resolve_right (by rw [is]; nofun)
  cases e with
  | received x m => exact event.elim (quiet.noArrival x m).1 (quiet.noArrival x m).2
  | wire w =>
    rcases event with h | h
    · obtain ⟨z, k, at_, inLog⟩ := in_log reads (inside _ h)
      obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? at_)
      have shape := trace.1 (.wire w) (by
        obtain ⟨_, _, split⟩ := List.append_of_mem inLog
        rw [split, entries_append]
        exact List.mem_append_right _ List.mem_cons_self)
      cases is
      exact shape
    · obtain ⟨z, k, at_, inLog⟩ := in_log reads (inside _ h)
      rcases rebuilt_segment_of_reads reads at_ inLog with ⟨_, _, no⟩ | ⟨_, _, no⟩ <;> cases no
  | user t c => cases c <;> cases is
  | _ => cases is

/-- A log has nothing to give until it has an arrival of its own. -/
theorem octets_at_start (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {k : Nat} {z : Inc M}
    (atZ : zs[k]? = some z) {p : List Event} (none_ : ∀ r, .received r ∉ p) :
    peerOctets z.agreed (proj (entries z.carried) ++ p) = [] := by
  rw [peerOctets_quiet _ _ _ none_]
  refine List.eq_nil_of_length_eq_zero ((TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData _ _).trans ?_)
  cases k with
  | zero => rw [(first_of_recReads reads atZ).2]; rfl
  | succ k =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ :=
      follows_at none zs k zs[k] z reads.2.1 (List.getElem?_eq_getElem (by omega)) atZ
    change (match z.start with
      | .fresh => z.carried = []
      | .listen => z.carried = listenCarried zs[k].agreed zs[k].toConn.log
      | .reopened => ∃ x y m', zs[k].toConn.log.getLast? = some (.entry (.received x m')) ∧
          y.d.action = .process ∧ z.carried = reopenCarried zs[k].toConn.log y m'
      | .resumed _ => False) at carried
    cases hs : z.start with
    | fresh => rw [hs] at carried; rw [carried]; rfl
    | resumed _ => rw [hs] at carried; cases carried
    | listen =>
      rw [hs] at carried
      rw [carried, proj_listenCarried]
      exact rcvdData_of_start (startPrefix_start _ _)
    | reopened =>
      rw [hs] at carried
      obtain ⟨-, y, m', -, process, eq⟩ := carried
      rw [eq, reopenCarried_proj]
      exact rcvdData_first _ (.inr ⟨y, rfl⟩)

/-- A RECEIVE that comes before any arrival of its log gives nothing. -/
theorem no_octets_at_start (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {k : Nat} {z : Inc M}
    (atZ : zs[k]? = some z) {u v : List (Ev M)} {t : Nat} {d : Bytes}
    (own : z.own = u ++ .entry (.user t (.receive d)) :: v) (none_ : ∀ r, .received r ∉ proj (entries u)) :
    d = [] := by
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have next := next_receive trace.receive_data (before := entries z.carried ++ entries u) (after := entries v)
    (by unfold Conn.log; rw [own, entries_append, entries_append, List.append_assoc]; rfl)
  unfold rest at next
  rw [proj_append, octets_at_start reads atZ none_, List.drop_nil] at next
  exact List.map_eq_nil_iff.mp (List.prefix_nil.mp next)

/-- Quiet events leave what is left to give. -/
theorem rest_quiet (a : Agreed) {before after : List (Entry M)} (none_ : ∀ r, .received r ∉ proj after)
    (gave : receivedStream after = []) : rest a (before ++ after) = rest a before := by
  unfold rest
  rw [proj_append, peerOctets_quiet _ _ _ none_, SendStream.receivedStream_append, gave, List.append_nil]

end TcpLayerReceiveGives
