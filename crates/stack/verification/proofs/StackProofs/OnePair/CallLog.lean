import StackProofs.OnePair.CallOctets
import StackProofs.OnePair.Logs
import TcpLayer.Top.Calls.CallStreams

/-! # What one call does to the log of a connection

`OnRecord.call_streams`: a call of the program that wrote octets on a connection, or took some, puts them on the log of that connection
and on no other, and any other call puts none on any. The log is the one that the reading of the whole run has. -/

open Aeneas.Std fictionet_core fictionet_stack
open Machines.Calls
open Machines.Streams (Side)
open TcpLayerTopJoin (project project_append)
open TcpLayerReceiveGives (InPlace Unbegun logTo)
open TcpProtoSpec (sendStream receivedStream)
open TcpProtoSpec.HostForm (subLog)
open TcpProtoSpec.HostCalls (tcpEndpointConfig tcpNameId toHostLog toHostLog_append tcpOcts)

set_option autoImplicit false

namespace StackAccept.OnePair

/-- What TCP has on record after a replay is as its rules allow. -/
theorem kept_of_replay {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records} (replay : Replay o s steps g r) :
    Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle r.tcpLog r.tcpEvents := by
  cases replay with
  | nil =>
    exact ⟨⟨⟨TcpProtoSpec.HostCalls.form_allowed_nil, ⟨_, .empty⟩, fun _ _ _ named => nomatch named⟩, trivial⟩, rfl, rfl, .nil, .nil⟩
  | next _ _ _ _ _ hold => exact hold.crossed.tcp

variable {host : Host} {c : Conn} {i : Nat}

private theorem begins_iff {M : Type} (x : TcpProtoSpec.Entry M) :
    begins x ↔ ¬ (x.openCall = false ∧ ∀ r m, x = .received r m → r.d.action ≠ .process) := by
  cases x with
  | user _ call => cases call <;> simp [begins, TcpProtoSpec.Entry.openCall]
  | _ => simp [begins, TcpProtoSpec.Entry.openCall]

private theorem not_begun : ¬ host.Begun c i ↔ Unbegun (host.log c i) := by
  simp only [Host.Begun, begins_iff, not_exists, not_and, Classical.not_imp, not_not]
  rfl

/-- The program has the connection on `h` when it has the name there and the connection is the last of the name that has begun. -/
theorem holds_iff {h : sockets.TcpHandle} : host.Holds c h i ↔
    (host.before i).1.nm h = some c.nm ∧ InPlace (host.conns (tcpNameId c.nm)) c.place c.inc (host.events c i) := by
  refine and_congr_right fun _ => and_congr (not_not.symm.trans (not_congr not_begun)) ?_
  exact forall₂_congr fun j y => imp_congr_right fun _ => imp_congr_right fun _ => not_begun (c := ⟨c.nm, j, y⟩)

open Classical in
/-- The octets of a call that are the connection's: those on a socket where the program has it. -/
noncomputable def Host.part {α : Type} (host : Host) (c : Conn) (i : Nat) : Option (sockets.TcpHandle × List α) → List α
  | some (h, octets) => if host.Holds c h i then octets else []
  | none => []

variable {o : Offsets} {shows : ∀ p, Shows p} {run : Run} {e : Side} {ran : Ran shows (callsOf run e)}

/-- TCP's record before a call begins the one before any later call. -/
theorem OnRecord.tcp_begins (on : OnRecord o run e ran host) {j : Nat} (le : i ≤ j) (within : j ≤ run.length) :
    host.tcp i <+: host.tcp j := by
  induction j, le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact (ih (by omega)).trans (on.tcp_grows within)

private theorem log_at {l : List (TcpProtoSpec.HostForm.HostEv fictionet_interface_datagrams.IcmpMessage)} (is : host.tcp i = l) :
    host.log c i = logTo (host.conns (tcpNameId c.nm)) c.place c.inc (subLog (tcpNameId c.nm) l).length := by
  subst is; rfl

private theorem took_nothing {xs : List TcpLayerTopJoin.LayerEvSettle} (bare : ∀ x ∈ xs,
      (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer)) :
    ∀ done, tookBelow TcpLayerTopJoin.tcpReadingWithSettle done xs = [] := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih =>
    intro done
    have rest := ih (fun y here => bare y (List.mem_cons_of_mem _ here)) (done ++ [x])
    rcases bare x List.mem_cons_self with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact rest

/-- Where only calls and answers cross TCP nothing comes from below. -/
theorem nothing_below {s : Settings} {l es : List TcpLayerTopJoin.TcpSettleEv} {xs' xs : List TcpLayerTopJoin.LayerEvSettle}
    (before : Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle l xs')
    (after : Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle (l ++ es) (xs' ++ xs))
    (bare : ∀ x ∈ xs, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer)) :
    (project es).flatMap TcpProtoSpec.HostCalls.CallsEv.below = [] :=
  (TcpLayerTopJoin.base_below (config := s.tcp) (deviceMtu := s.mtu) (key := s.tcpKey) (cookieKey := none)).symm.trans
    ((before.step after).1.trans (took_nothing bare _))

open Classical in
/-- **What a call did with octets is on the log of its connection.** -/
theorem OnRecord.call_streams (on : OnRecord o run e ran host) (has : host.Has run.length c) {step : Step}
    (turn : run[i]? = some (e, step)) :
    sendStream (host.log c (i + 1)) =
        sendStream (host.log c i) ++ tcpOcts (host.part c i (wrote (host.before i).1.room step.call)) ∧
      ∃ octets, Saw (host.part c i (took step.call)) octets ∧
        receivedStream (host.log c (i + 1)) = receivedStream (host.log c i) ++ tcpOcts octets := by
  obtain ⟨more, told, now, tells, callsOnly, is⟩ := on.next i step turn
  have within : i < run.length := (List.getElem?_eq_some_iff.mp turn).1
  have before := kept_of_replay (on.replay i (Nat.le_of_lt within))
  have after := kept_of_replay (on.replay (i + 1) within)
  rw [is] at after
  obtain ⟨-, above, up, -⟩ := before.step after
  have grown : host.tcp (i + 1) = host.tcp i ++ toHostLog (project more.tcpLog) := by
    simp only [Host.tcp, is, Records.and, project_append, toHostLog_append]
  obtain ⟨_, now_, -⟩ := after.allowed.1.1.1
  rw [show toHostLog (project _) = host.tcp i ++ toHostLog (project more.tcpLog) by
    simp only [Host.tcp, Records.and, project_append, toHostLog_append]] at now_
  have reads := on.reads
  obtain ⟨later, whole⟩ := on.tcp_begins within (Nat.le_refl _)
  rw [← whole, grown] at reads
  have named := has.1
  rw [← whole, grown] at named
  rw [log_at grown, log_at (i := i) rfl]
  by_cases sets : setsTcpClock step.call = true
  · obtain ⟨none_, wroteNone, tookNone⟩ := quiet_of_sets _ sets tells.1
    have quiet := TcpTop.no_octets above (fun q here => userCalls_ne_nil here none_) (tcpNameId c.nm)
    rw [TcpTop.sent_without reads named has.2 (by rw [quiet.1]; rfl), TcpTop.received_without reads named has.2 (by rw [quiet.2]; rfl),
      wroteNone, tookNone]
    exact ⟨(List.append_nil _).symm, [], .nil, (List.append_nil _).symm⟩
  have callsOnly := callsOnly (Bool.eq_false_of_not_eq_true sets)
  have moved := Tells.moved tells
  obtain ⟨answered, sent, taken⟩ := calls_octets c.nm callsOnly moved.answered
  have still := nothing_below before after callsOnly
  cases moved with
  | nothing wroteNone tookNone bare =>
    obtain ⟨sends, takes⟩ := TcpTop.octets_in_order answered above up (tcpNameId c.nm)
    have none_ {f : UserCall → List U8} (quiet : ∀ c, Bare c → f c = []) : (userCalls more.tcpEvents).flatMap f = [] :=
      List.flatMap_eq_nil_iff.mpr fun c here => quiet c (bare c here)
    rw [none_ fun c quiet => by cases c <;> first | rfl | exact quiet.elim] at sent taken
    rw [TcpTop.sent_without reads named has.2 (sends ▸ sent), TcpTop.received_without reads named has.2 (takes ▸ taken), tookNone]
    refine ⟨?_, [], .nil, (List.append_nil _).symm⟩
    cases did : wrote (host.before i).1.room step.call with
    | none => exact (List.append_nil _).symm
    | some p => simp [Host.part, wroteNone p.1 p.2 did, tcpOcts]
  | wrote h who _ did tookNone holds sends =>
    obtain ⟨parts, calls, rfl⟩ := sends
    obtain ⟨sentTo, takenFrom⟩ := TcpTop.streams_of_call reads named has.2 now_ answered still above up
      (opens_none fun c here => .inl (by rw [calls] at here; obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; exact ⟨_, _, rfl⟩))
    rw [sent, calls, sentIn_sent] at sentTo
    rw [taken, calls, List.flatMap_eq_nil_iff.mpr (by simp [takenIn])] at takenFrom
    rw [sentTo, takenFrom, did, tookNone]
    refine ⟨?_, [], .nil, by simp [tcpOcts]⟩
    simp only [Host.part, holds_iff, holds, Option.some.injEq]
    congr 1
    by_cases there : InPlace (host.conns (tcpNameId c.nm)) c.place c.inc (host.events c i) <;> by_cases same : who = c.nm <;>
      simp_all [tcpOcts, Host.events]
  | took h who seen _ did wroteNone holds saw receives =>
    obtain ⟨parts, calls, rfl⟩ := receives
    obtain ⟨sentTo, takenFrom⟩ := TcpTop.streams_of_call reads named has.2 now_ answered still above up
      (opens_none fun c here => .inr (by rw [calls] at here; obtain ⟨_, _, rfl⟩ := List.mem_map.mp here; exact ⟨_, _, rfl⟩))
    rw [sent, calls, List.flatMap_eq_nil_iff.mpr (by simp [sentIn])] at sentTo
    rw [taken, calls, takenIn_received] at takenFrom
    rw [sentTo, takenFrom, did, wroteNone]
    refine ⟨by simp [tcpOcts, Host.part], if host.Holds c h i then parts.flatten else [], ?_, ?_⟩
    · simp only [Host.part]; split; exacts [saw, .nil]
    · simp only [holds_iff, holds, Option.some.injEq]
      congr 1
      by_cases there : InPlace (host.conns (tcpNameId c.nm)) c.place c.inc (host.events c i) <;> by_cases same : who = c.nm <;>
      simp_all [tcpOcts, Host.events]

end StackAccept.OnePair
