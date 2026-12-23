import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollPublicPollJoinSocketsRooms
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllNative

/-! # The law of `pull_all`

Each pull is a step of `PublicUdpLawfulSince`, and the loop is lane 185's. No pull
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
  obtain ⟨answer, _, again, after⟩ := (public_udp_lawful_since p m).1.pull now trivial since.1
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans run)
  refine ⟨after, fun e here => ?_⟩
  rcases List.mem_append.mp here with here | here
  · exact since.2 e here
  · cases answer with
    | Up _ => rcases List.mem_singleton.mp here with rfl; trivial
    | _ => cases here

theorem public_udp_pull_law (p : PublicProfile) : PublicUdpPullLaw p := by
  intro before next _ run m at_ synced
  have table : UdpSocketOccupiedTable p.udp next m.base.udpRows :=
    (udpPullAll_aged p.storage.udpLayer p.storage.udpEntries run).steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows
  have rooms := (udpPullAll_aged p.storage.udpLayer p.storage.udpEntries run).rooms p.storage.udpEntries at_.udp.rooms
  have start : PublicUdpAboveSince m [] before.sockets.udp.udp := ⟨⟨_, _, _, _, at_.udpSince⟩, fun _ here => nomatch here⟩
  have step {h} (since : PublicUdpAboveSince m h next.udp) : PublicPollRan p before (before.withUdp next) m
      (PublicNoDevice before (before.withUdp next))
      fun last => PublicSynced p (before.withUdp next) last ∧ PublicBookStill m last := by
    obtain ⟨⟨_, _, _, _, _, _, _, on⟩, above⟩ := since
    obtain ⟨_, ran⟩ := on.run
    exact (at_.udpStep synced above on ran table rooms).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.1⟩
  rcases udp_pull_all_drain (L := Unit) (At := fun h u => PublicUdpAboveSince m h u) (Did := fun _ _ _ _ _ _ => True)
      (fun since read => ⟨[], _, trivial, since.pull read⟩) start run with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, done⟩
  · exact step start
  · exact step done

#print axioms public_udp_pull_law

end StackGlue.Poll
