import IpLayer.Lemmas.ReportRoomPost
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Top.Routed.Frame

/-! # The state and event record that an ICMP report leaves before sending -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerTop IpLayerSend IpLayerQueue Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q left : Whole.State}
  {now : U64} {t : Nat} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {drops : List StackBoundary.Frame}

theorem ReportPrefix.state
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops) :
    left = { q with owed := left.owed } := by
  cases prefix_ with
  | unneeded => cases q; rfl
  | checked room => exact room.state_eq

theorem ReportPrefix.went
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops) :
    WholeDrops (outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths ·) q.owed drops left.owed := by
  cases prefix_ with
  | unneeded => exact .nil
  | checked room => exact room.went

theorem ReportPrefix.runs
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops) :
    Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (drops.map (Whole.Ev.outTooBig t)) left := by
  cases prefix_ with
  | unneeded => exact .nil rfl
  | checked room => exact room.events

theorem ReportPrefix.routed_inv {r4 : List routes.Route4} {r6 : List routes.Route6}
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now t ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { s.host with icmp := ring } } left := by
  cases prefix_ with
  | unneeded => exact inv
  | @checked ring left drops room checked =>
    have suffix : left.owed <:+ q.owed := checked.went.suffix
    rw [checked.state_eq]
    refine routedInv_frame inv [.icmp] [.owed]
      (by ip_frame_same [checked.sameQueue.count_eq, checked.sameQueue.most_eq]) (by ip_frame_same) ?_
    routed_frame_rest
    case owed => exact checked.owes
    case icmpRoom => exact inv.icmpRoom.same checked.sameQueue
    case owedWire => exact fun f member => inv.owedWire f (suffix.subset member)
    case waits => exact (taken_kept (q := q) (q' := { q with owed := left.owed }) (suffix.sublist.map _)).trans inv.waits

theorem ReportPrefix.ip_inv
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now t ring left drops)
    (inv : IpInv mem c e4 e6 g4 g6 s q) :
    IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring } } left := by
  cases prefix_ with
  | unneeded => exact inv
  | @checked ring left drops room checked =>
    have suffix : left.owed <:+ q.owed := checked.went.suffix
    rw [checked.state_eq]
    refine IpInvFrame.inv_frame inv [.icmp] [.owed]
      (by ip_frame_same [checked.sameQueue.count_eq, checked.sameQueue.most_eq]) (by ip_frame_same) ?_
    ip_frame_rest
    case owed => exact checked.owes
    case icmpRoom => exact inv.icmpRoom.same checked.sameQueue
    case owedOk => exact inv.owedOk.left suffix.sublist
    case waits => exact (taken_kept (q := q) (q' := { q with owed := left.owed }) (suffix.sublist.map _)).trans inv.waits

theorem ReportPrefix.sameQueue
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) host q now t ring left drops) :
    SameQueue mem [] host.icmp ring := by
  cases prefix_ with
  | unneeded => exact .rfl
  | checked room => exact room.sameQueue

end IpLayerFrontFitting
