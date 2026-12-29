import StackProofs.Top.Glue.PollPublicPollJoinReportsUdp
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollPublicPollJoinSocketsRooms
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful
import StackProofs.Top.Glue.SocketUdpDrains

/-! # The law of `pull_all`

Each pull is a step of `public_udp_lawful`, and the loop is a run of pulls. No pull
crosses the side between IP and UDP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- UDP since the step began, with nothing passed below it. -/
def PublicUdpAboveSince (m : PublicModel p) (h : List PublicUdpHistoryItem)
    (u : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr) : Prop :=
  PublicUdpOn m u h ∧ ∀ e ∈ h, EvAboveOnly e

/-- One native pull, whatever it answers. -/
theorem PublicUdpAboveSince.pull {m : PublicModel p} {h : List PublicUdpHistoryItem}
    {u next : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {now : U64} {report}
    (since : PublicUdpAboveSince m h u)
    (run : (udpLayerTakes p.udp.fictionet_layer_udpmemoryMemoryInst).pull u now = ok (report, next)) :
    PublicUdpAboveSince m (h ++ pulled report) next := by
  obtain ⟨answer, _, again, after⟩ := (public_udp_lawful m).pull now trivial since.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans run)
  refine ⟨after, fun e here => ?_⟩
  rcases List.mem_append.mp here with here | here
  · exact since.2 e here
  · cases answer with
    | Up _ => rcases List.mem_singleton.mp here with rfl; trivial
    | _ => cases here

/-- A run of native pulls: what they hand up comes after what was there. -/
theorem PublicUdpAboveSince.pulls {m : PublicModel p} {h : List PublicUdpHistoryItem}
    {u last : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {now : U64} {reports}
    (run : UdpPulls p.udp.fictionet_layer_udpmemoryMemoryInst now u reports last)
    (since : PublicUdpAboveSince m h u) :
    PublicUdpAboveSince m (h ++ reports.map fun report => .up (.record report)) last := by
  induction run generalizing h with
  | nil => simpa using since
  | @cons _ _ _ report _ read _ ih =>
    have after := ih (since.pull read)
    have same : pulled report = (pulledReports report).map fun r => (.up (.record r) : PublicUdpHistoryItem) := by
      cases report <;> rfl
    rwa [same, List.append_assoc, ← List.map_append] at after

theorem public_udp_pull_law (p : PublicProfile) : PublicUdpPullLaw p := by
  intro before next handed run m at_ synced
  have table : UdpSocketOccupiedTable p.udp next m.udpRows :=
    (udpPullAll_aged p.storage.udpLayer p.storage.udpEntries run).steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows
  have rooms := (udpPullAll_aged p.storage.udpLayer p.storage.udpEntries run).rooms p.storage.udpEntries at_.udp.rooms
  have start : PublicUdpAboveSince m [] before.sockets.udp.udp := ⟨⟨_, _, _, _, at_.udpSince⟩, fun _ here => nomatch here⟩
  obtain ⟨reports, pulls, noted, told⟩ := pull_all_pulled run
  obtain ⟨⟨_, _, _, _, _, _, _, on⟩, above⟩ := start.pulls pulls
  obtain ⟨_, ran, _⟩ := on.run
  have sizes := on.sizes at_ synced.2
  refine (at_.udpStep (next := next) ⟨synced.1, sizes⟩ above on ran table rooms
    (udpPullAll_aged p.storage.udpLayer p.storage.udpEntries run).sizes (Or.imp_right ?_)
    (.pulled pulls noted sizes)).weaken (fun _ h => h)
    fun _ _ _ h => ⟨h.1, h.2.1⟩
  rintro ⟨_, here⟩
  exact told (by rintro rfl; cases here)

#print axioms public_udp_pull_law

end StackGlue.Poll
