import RfcFormTcpHost.Alone
import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.Written.Trace

/-! # The host's record of a log of steps, and the connection it has by TCP's rules

`records` has the log as TCP's record has it. `Stands.now`: when the log `Stands`, the rules give the host this one connection,
with this log. So what a theorem says of a fixed log is then said of a record that the specification allows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg host key agreed offsets settings ipLog)

/-- The first connection of the first place. -/
def connName : TcpName := ⟨0#usize, 1#u64⟩

/-- The events of the connection. -/
def tagged (steps : List Move) : List (Tagged Msg) := (logOf steps).map (dialledEntry p1)

def tcpLog (steps : List Move) : List TcpLayerTopJoin.TcpSettleEv := (tagged steps).map fun e => .base (.host (.conn 1 e))

def hostLog (steps : List Move) : List (HostEv Msg) := (tagged steps).map (.conn 1)

/-- The host has its address, and TCP the log of the connection. -/
def records (steps : List Move) : Records := { ipLog, tcpLog := tcpLog steps }

def connection (steps : List Move) : Inc Msg := dialled p1 agreed (logOf steps)

def reading (steps : List Move) (nm : Nat) : List (Inc Msg) := if nm = 1 then [connection steps] else []

/-- The log can stand in a record of the host. Lean decides each part. -/
structure Stands (steps : List Move) : Prop where
  some_ : steps ≠ []
  follows : Follows steps
  kept : Kept (logOf steps)
  /-- A segment that comes is not discarded at once, and finds the connection. -/
  known : ∀ i < (logOf steps).length, ∀ x, cameAt (logOf steps) i = some x →
    Lookup.discardsIngress x.arrival = false ∧ (HostForm.stateOf [connection steps] i none).tcbs = [p1]
  /-- The peer's SYN has the MSS of `agreed`, and no scaling. -/
  syns : ∀ syn ∈ peerSyns (proj (logOf steps)), syn.mssValues = [1460] ∧ syn.wsValues = []

/-- Decides that a log stands. -/
macro "stands" : tactic => `(tactic| exact ⟨by decide +kernel, by decide +kernel, by constructor <;> decide +kernel,
  by decide +kernel, by decide +kernel⟩)

variable {steps : List Move}

theorem host_log : toHostLog (TcpLayerTopJoin.project (tcpLog steps)) = hostLog steps := by
  induction steps with
  | nil => rfl
  | cons _ _ rest => exact congrArg (_ :: ·) rest

theorem entries_log : entries (connection steps).log = logOf steps := dialled_log

theorem sub_log : subLog 1 (hostLog steps) = tagged steps := subLog_conn 1 _

theorem places_kept {nm : Nat} : (settings.after (tcpLog steps)).tcp.places nm = settings.tcp.places nm := by
  show ((List.filterMap _ _).getLast?).getD _ = _
  rw [List.filterMap_eq_nil_iff.mpr]
  · rfl
  · intro e mem
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ((List.takeWhile_subset _) mem)
    rfl

/-- What the settings say of the connection. -/
theorem own {l : List TcpLayerTopJoin.TcpSettleEv} (same : (settings.after l).tcp.places 1 = settings.tcp.places 1) :
    ownConfig (tcpHost offsets (settings.after l)) 1 = host := by
  have shift : tcpShiftFor 65535 = 0 := by simp [tcpShiftFor, tcpShiftFor.go]
  funext secret
  have octets : (settings.after l).tcp.receive_bytes 1 = 65535#usize := congrArg RowPlaces.receive_bytes same
  simp only [tcpHost, NamedConfig.of, octets, host]
  rw [show (65535#usize).val = 65535 from rfl, shift]
  rfl

/-- **The log of the host keeps TCP's rules**, whatever `l` says of the places, if that of the connection stays as it was. -/
theorem Stands.host_reads (ok : Stands steps) {l : List TcpLayerTopJoin.TcpSettleEv}
    (same : (settings.after l).tcp.places 1 = settings.tcp.places 1) :
    HostReads (tcpHost offsets (settings.after l)) settings.tcpKey 0 tcpEndpointConfig (hostLog steps) (reading steps)
      (settings.cookieKey.map offsets.cookie) := by
  refine hostReads_dialled network_p1 (by rw [own same]; exact allowed ok.follows ok.kept) ?_
    (fun e mem => ?_) fun i x more came => ?_
  · simpa [before] using (ok.kept.lives _ (Nat.lt_succ_self _)).1
  · obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨s, -, rfl⟩ := from_move found
    cases s
    case goes => exact ⟨goes_ports.1, goes_ports.2, rfl⟩
    case comes => exact ⟨comes_ports.2, comes_ports.1, rfl, (ok.known i (inside found) _ (came_at found)).1⟩
    all_goals trivial
  · exact (ok.known i (inside came) x (came_at came)).2

/-- The host took the peer's MSS from its SYN. -/
theorem Stands.took (ok : Stands steps) : Took offsets agreed (proj (logOf steps)) := by
  intro syn rest is
  obtain ⟨mss, scale⟩ := ok.syns syn (is ▸ List.mem_cons_self)
  rw [mss, scale]
  exact ⟨fun _ => by decide +kernel, fun no => absurd rfl no⟩

/-- **TCP's rules give the connection its log.** -/
theorem Stands.now (ok : Stands steps) {P : Inc Msg → List (TcpProtoSpec.Ev Msg) → Prop}
    (holds : P (connection steps) (connection steps).log) :
    ConnectionNow offsets settings (records steps) connName P := by
  refine ⟨reading steps, connection steps, _, ?_, ?_, ?_, entries_log ▸ ok.took, holds⟩ <;>
    rw [show (records steps).tcpLog = tcpLog steps from rfl, host_log]
  · rw [hostLog, show tcpNameId connName = 1 from rfl, mem_names_conn]
    simpa [tagged, logOf] using ok.some_
  · exact ok.host_reads places_kept
  · rw [show tcpNameId connName = 1 from rfl, sub_log]
    simp [reading, current, connection, dialled, tagged, Conn.log]

theorem path {r : Records} (none_ : r.tcpEvents = []) : connectionPath r connName (connection steps) =
    ⟨false, [10, 0, 0, 1], [10, 0, 0, 2], 0⟩ := by
  rw [connectionPath, serviceNow, none_]
  rfl

end StackAccept.Written
