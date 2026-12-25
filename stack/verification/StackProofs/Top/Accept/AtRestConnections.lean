import StackProofs.Top.Accept.EcnHeldOfHold
import StackProofs.Top.Accept.LastMoved
import StackProofs.Top.Accept.FinalOpenPutOff
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.NothingLeftData
import TcpLayer.Top.Calls.NothingLeftFin
import TcpLayer.Top.Calls.NothingLeftSyn
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.OpenWindowSizes

/-! # At rest, a connection that may send is held

`connections_at_rest`: the field `connections` of `NothingLeft` with no frame refused, in a stack that stood between two calls.
A SYN,ACK, text or a FIN that may go before TCP's wake was put off by the layer below, or it waits for the timestamp clock or
for the hold after an ECN-Echo.

NOT PROVED: that what was put off is held (`put_off_held`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int}

/-- With no window to fill, nothing may go. -/
private theorem no_room {c : Inc fictionet_interface_datagrams.IcmpMessage}
    {log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)} {mss : Nat} (segment : 0 < mss)
    (wide : 0 < (sndState c.agreed (proj (entries log))).maxWnd) : ¬ MaySend c log mss 0
  | .data waits rule => by omega
  | .fin _ room _ _ => by omega

theorem connections_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ nm, ¬ ConnectionNow codeOffsets s r nm fun c log => MayGo c log ∧
      ¬ (0 < queued c.agreed (entries log) ∧ AwaitsTick c.agreed (entries log) (msOf clock)) ∧
      ¬ EcnHeld c.agreed (entries log) (msOf clock) ∧ ¬ Held s r False (msOf clock) (connectionPath r nm c) := by
  rintro nm ⟨cs, c, log, named, reads, now_, took, ⟨live, may⟩, noTick, noHold, free⟩
  have notPut := fun put => free (put_off_held stood rest ⟨cs, c, log, named, reads, now_, took, rfl⟩ put)
  obtain ⟨named, reads, now_⟩ := reads_at_model stood.with_.holds stood.with_.records named reads now_
  obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  have rel := stood.with_.reached.tcp.1
  rcases may with ⟨asked, unsent⟩ | ⟨open_, idle, net, base, window, on, unheld, offered, send⟩
  · exact notPut (TcpTop.nothing_left_syn rel run later reads named now_ live (.inl (by simp [asked])) unsent)
  have room : 0 < window := Nat.pos_of_ne_zero fun zero => unheld (.inl ⟨base, zero ▸ offered⟩)
  obtain ⟨member, rfl⟩ := TcpTop.open_now reads named now_
  obtain ⟨wide, segment⟩ := TcpTop.open_window_sizes reads named member on offered room
  unfold announced at send
  split at send
  case isFalse => exact no_room segment wide send
  case isTrue ahead =>
    cases send with
    | data waits rule =>
      have clock_ := stood.tcp.inTime.host_clock stood.with_.program stood.with_.reached stood.with_.holds
        stood.with_.records
      rcases TcpTop.nothing_left_data_but_text_left rel run (clock_.trans rest.clock) later reads named now_ live open_ idle on
        unheld offered waits codeOffsets.option (fun _ _ => rfl) took rule with put | ⟨highest, reached⟩ | hold | ⟨stamps, full⟩
      · exact notPut put
      · change maxOfferedEdge c.agreed (proj (entries c.log)) = _ at highest
        rw [highest, Option.all_some] at ahead
        exact Bool.false_ne_true (reached.symm.trans ahead)
      · exact noHold (ecnHeld_of_hold hold)
      · exact noTick ⟨waits, stamps, full⟩
    | fin none_ _ asked unsent =>
      exact (TcpTop.nothing_left_fin rel run later reads named now_ live open_ idle none_ (closeCall_eq ▸ asked) unsent
        (option := codeOffsets.option) (fun _ _ => rfl) (fun syn more is => (took syn more is).2) offered room ahead).elim
        notPut fun hold => noHold (ecnHeld_of_hold hold)

end StackAccept
