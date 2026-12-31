import StackProofs.Top.Glue.PollPublicPollJoinNoCall
import LayerJoin.Pair.Silent
import StackProofs.Top.Glue.PollPublicPollJoinReports
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTcp
import StackProofs.Top.Glue.SocketMarks

/-! # What the entries got of the reports of the joined transports

While a poll takes frames and hears of failed lookups, UDP alone reports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open UdpLayerSim (Ab)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {A N : Type} {mtu : Nat}

/-- What the pair of the transports hands up when UDP makes these reports. -/
def udpTold (reports : List Ab) : List (Told (layer.Either TcpNotice Ab) A N) :=
  reports.map fun report => .record (.Second report)

/-- The transports handed up `told`: reports of UDP, each with its error in the entry of its row. -/
def EntriesTold (mtu : Nat) (before after : p.Sockets) (told : List (Told (layer.Either TcpNotice Ab) A N)) : Prop :=
  after.tcp.entries = before.tcp.entries ∧ ∃ reports, told = udpTold reports ∧
    UdpErrorsKept mtu before.udp after.udp (reports.map fun report => .up (.record report))

namespace EntriesTold

variable {a b c : p.Sockets} {one two : List (Told (layer.Either TcpNotice Ab) A N)}

theorem none (kept : SocketsKept a b) : EntriesTold (A := A) (N := N) mtu a b [] :=
  ⟨kept.tcpEntries, [], rfl, .of_entries kept.udpEntries fun _ => rfl⟩

theorem trans (first : EntriesTold mtu a b one) (second : EntriesTold mtu b c two) :
    EntriesTold mtu a c (one ++ two) := by
  obtain ⟨tcp₁, reports₁, rfl, udp₁⟩ := first
  obtain ⟨tcp₂, reports₂, rfl, udp₂⟩ := second
  exact ⟨tcp₂.trans tcp₁, reports₁ ++ reports₂, List.map_append.symm, by rw [List.map_append]; exact udp₁.trans udp₂⟩

end EntriesTold

private theorem tcpEntryTold_silent {events : List TcpLayerTopJoin.LayerEvSettle} (silent : ups events = [])
    (slot : Usize) (e : sockets.TcpEntry) : tcpEntryTold slot events e = e := by
  induction events with
  | nil => rfl
  | cons event rest ih => cases event <;> first | exact ih silent | cases silent

/-- The errors of a run are those of what UDP handed up in it. -/
private theorem errorsOn_ups (slot : Usize) (items : List PublicUdpHistoryItem) :
    StackAccept.errorsOn mtu slot items = StackAccept.errorsOn mtu slot ((ups items).map .up) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | up t => exact (errorsOn_append mtu slot [_] rest).trans ((congrArg _ ih).trans (errorsOn_append mtu slot [_] _).symm)
    | _ => exact ih

/-- What the entries got, read in the run of each transport. -/
theorem EntriesTold.merged {before after : p.Sockets} {num n₁ n₂ pair} {tcp : List TcpLayerTopJoin.LayerEvSettle}
    {udp : List PublicUdpHistoryItem} (told : EntriesTold mtu before after (ups pair))
    (merged : Merge num n₁ n₂ pair tcp udp) (noCall : NoCallAbove tcp) :
    TcpReportsKept before.tcp after.tcp tcp ∧ UdpErrorsKept mtu before.udp after.udp udp := by
  obtain ⟨entries, reports, same, errors⟩ := told
  obtain ⟨silent, ofUdp⟩ := merged.ups_second same
  have same_ slot : StackAccept.errorsOn mtu slot udp =
      StackAccept.errorsOn mtu slot (reports.map fun report => .up (.record report)) := by
    rw [errorsOn_ups, ofUdp, List.map_map]; rfl
  exact ⟨(TcpReportsKept.of_entries entries).silent (tcpEntryTold_silent silent)
      fun _ _ brings => noCall.1 _ brings,
    fun old read => by simpa only [same_] using errors old read⟩

end StackGlue.Poll
