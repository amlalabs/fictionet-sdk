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
  by_cases full : s.host.icmp.len ≥ s.host.icmp.count
  · obtain ⟨host, drops, left, settled⟩ := inv.settles now
    have same : host.now = s.host.now := settled.clock.elim
      (fun ⟨_, eq⟩ => congrArg (fun r => r.now) eq)
      (fun ⟨_, eq⟩ => UScalar.eq_of_val_eq (eq.trans (Nat.max_eq_right clock)))
    have frame : host = { s.host with icmp := host.icmp } :=
      settled.rest.trans (by rw [same])
    let after : Whole.State := { q with owed := left }
    have run : Host.room_for_error mem s.host now =
        ok (decide (host.icmp.len < host.icmp.count), host) := by
      unfold Host.room_for_error
      rw [ite_eq_left full, settled.run, bind_ok]
    have events : Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (drops.map (Whole.Ev.outTooBig t)) after := by
      have run := drops_run (S := Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (fun owed => { q with owed }) (Whole.Ev.outTooBig t) left drops fun f member rest => by
          exact outTooBig_step (q := { q with owed := f :: rest }) rfl (settled.long f member) t
      rwa [← settled.owed] at run
    have read : decide (host.icmp.len < host.icmp.count) = decide (after.messages < after.ring) := by
      have counts := settled.inv.ringFrozen
      have length := settled.inv.messages
      dsimp only at counts length
      rw [counts, length]
      rfl
    have size : host.icmp.size = s.host.icmp.size :=
      UScalar.eq_of_val_eq (settled.inv.icmpSizeData.trans inv.icmpSizeData.symm)
    refine ⟨host.icmp, after, drops, decide (host.icmp.len < host.icmp.count), ?_⟩
    rw [← frame]
    refine ⟨run, settled.rest, ?_, rfl, settled.owed, read, settled.count, size, settled.inv.owed, events, ?_⟩
    · rw [same]
      split
      · rfl
      · exact (Nat.max_eq_right clock).symm
    · intro none_
      rcases settled.clock with ⟨_, eq⟩ | ⟨some_, _⟩
      · exact congrArg (fun r => r.icmp) eq
      · exact (some_ none_).elim
  · have run : Host.room_for_error mem s.host now =
        ok (decide (s.host.icmp.len < s.host.icmp.count), s.host) := by
      unfold Host.room_for_error
      rw [ite_eq_right full, bind_ok]
    refine ⟨s.host.icmp, q, [], _, run, rfl, rfl, by cases q; rfl, rfl, ?_, rfl, rfl, inv.owed,
      .nil rfl, fun _ => rfl⟩
    rw [inv.ringFrozen, inv.messages]
    rfl


/-- The retained frames are those of the same room check used by Echo Reply. -/
theorem _root_.IpLayerFrontFitting.ReportPrefix.room_made
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State}
    {drops : List StackBoundary.Frame}
    (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : now = s.host.now) :
    RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left.owed False := by
  cases prefix_ with
  | unneeded => exact RoomMade.nil
  | @checked ring left drops room read =>
    obtain ⟨ring', gone, rest, ran, kept, fit⟩ := inv.echo_room clock
    have run : Host.room_for_error mem s.host now =
        ok (decide (ring'.len < ring'.count), { s.host with icmp := ring' }) := by
      unfold Host.room_for_error
      rw [ran, bind_ok]
    have same := congrArg (fun r => r.icmp) (Library.ok_pair_inj (run.symm.trans read.run)).2
    change ring' = ring at same
    have suffix := kept.owed.unique (same.symm ▸ read.owes)
    change rest = left.owed at suffix
    have order := fit.owed.symm.trans read.ordered
    rw [suffix] at order
    obtain rfl := List.append_cancel_right order
    simpa only [suffix] using fit.frame False.elim

end IpLayerTop
