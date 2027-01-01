import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.ReportPrefixInv
import IpLayer.Top.Routed.OwedSettled

/-! # Replaying the room check with static routes -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {now : U64}

/-- At the reached clock, reporting retains the exact suffix of the owed frames. -/
theorem RoutedInv.report_room_at_clock (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (clock : (callNow now).val ≤ s.host.now.val) (t : Nat) :
    ReportRoomAtClock mem (hostOf c e4 e6 g4 g6) s.host q now t := by
  by_cases full : s.host.icmp.len ≥ s.host.icmp.most
  · obtain ⟨host, drops, left, settled⟩ := inv.settles now
    have same : host.now = s.host.now := settled.clock.elim
      (fun ⟨_, eq⟩ => congrArg (fun r => r.now) eq)
      (fun ⟨_, eq⟩ => UScalar.eq_of_val_eq (eq.trans (Nat.max_eq_right clock)))
    have frame : host = { s.host with icmp := host.icmp } :=
      settled.rest.trans (by rw [same])
    let after : Whole.State := { q with owed := left }
    have run : Host.room_for_answer mem s.host now =
        ok (decide (host.icmp.len < host.icmp.most), host) := by
      rw [IpEffect.room_for_answer_eq, ite_eq_left full, settled.run, bind_ok]
    have events : Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (drops.map (Whole.Ev.outTooBig t)) after :=
      settled.went.run (fun owed => { q with owed }) (Whole.Ev.outTooBig t) fun f long rest =>
        outTooBig_step (q := { q with owed := f :: rest }) rfl long t
    have read : decide (host.icmp.len < host.icmp.most) = decide (after.messages < after.ring) := by
      have counts := settled.inv.ringFrozen
      have length := settled.inv.messages
      dsimp only at counts length
      rw [counts, length]
      rfl
    have size : host.icmp.size = s.host.icmp.size :=
      UScalar.eq_of_val_eq (settled.inv.icmpSizeData.trans inv.icmpSizeData.symm)
    refine ⟨host.icmp, after, drops, decide (host.icmp.len < host.icmp.most), ?_⟩
    rw [← frame]
    refine ⟨run, settled.rest, ?_, rfl, settled.went, read, settled.count, settled.most, size, settled.inv.owed, events, ?_⟩
    · rw [same]
      split
      · rfl
      · exact (Nat.max_eq_right clock).symm
    · intro none_
      rcases settled.clock with ⟨_, eq⟩ | ⟨some_, _⟩
      · exact congrArg (fun r => r.icmp) eq
      · exact (some_ none_).elim
  · have run : Host.room_for_answer mem s.host now =
        ok (decide (s.host.icmp.len < s.host.icmp.most), s.host) := by
      rw [IpEffect.room_for_answer_eq, ite_eq_right full, bind_ok]
    refine ⟨s.host.icmp, q, [], _, run, rfl, rfl, by cases q; rfl, .nil, ?_, rfl, rfl, rfl, inv.owed,
      .nil rfl, fun _ => rfl⟩
    rw [inv.ringFrozen, inv.messages]
    rfl


/-- A report that saw what the room check leaves made room as an Echo Reply does. When the check found none, the first
message that stays fits its path. -/
theorem _root_.IpLayerFrontFitting.ReportPrefix.room_left
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {drops : List StackBoundary.Frame}
    {room : Bool} (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : now = s.host.now)
    (run : Host.room_for_answer mem s.host now = ok (room, { s.host with icmp := ring })) :
    RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left.owed (room = false) := by
  obtain ⟨_, _, _, ran, kept, fit⟩ := inv.echo_room clock
  obtain ⟨answer, same⟩ := Library.ok_pair_inj (ran.symm.trans run)
  cases congrArg (·.icmp) same
  obtain rfl := kept.owed.unique (prefix_.routed_inv inv).owed
  obtain rfl := fit.went.same_goes prefix_.went
  exact fit.frame fun none_ => Nat.le_of_not_lt (of_decide_eq_false (answer.trans none_))

/-- The retained frames are those of the same room check used by Echo Reply. -/
theorem _root_.IpLayerFrontFitting.ReportPrefix.room_made
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State}
    {drops : List StackBoundary.Frame}
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : now = s.host.now) :
    RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left.owed False := by
  cases prefix_ with
  | unneeded => exact RoomMade.nil
  | checked read => exact ((ReportPrefix.checked read).room_left inv clock read.run).frame False.elim

end IpLayerTop
