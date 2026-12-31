import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.ReportRoomPost
import IpLayer.Lemmas.FrontFitting

/-! # Replay of the room check for a reply or an ICMP error -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerWire IpLayerQueue IpLayerSend Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The room check drops the outgrown heads before a new message can be queued. -/
theorem room_for_answer_replay (hinv : IpInv mem c e4 e6 g4 g6 s q) (now : U64) (t : Nat) :
    ∃ settled left drops room, ReportRoomPost mem (hostOf c e4 e6 g4 g6) s.host q now t room settled left drops ∧
      IpInv mem c e4 e6 g4 g6 { s with host := settled } left := by
  by_cases full : s.host.icmp.len ≥ s.host.icmp.most
  · obtain ⟨settled⟩ := settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
    have ran : Host.room_for_answer mem s.host now =
        ok (decide (settled.ring.len < settled.ring.most),
          { s.host with icmp := settled.ring, now := settled.clock }) := by
      rw [IpEffect.room_for_answer_eq, ite_eq_left full, settled.run, bind_ok]
    have size : settled.ring.size = s.host.icmp.size :=
      UScalar.eq_of_val_eq (settled.inv.icmpSizeData.trans hinv.icmpSizeData.symm)
    refine ⟨_, settled.state, settled.drops, _, ⟨ran, rfl, ?_, settled.settled.stateEq, settled.settled.went,
      ?_, settled.settled.count, settled.settled.most, size, settled.inv.owed, settled.settled.runs, settled.settled.same⟩, settled.inv⟩
    · split
      · rename_i none_
        exact congrArg (·.val) (settled.none_dropped none_)
      · rename_i some_
        rw [callNow_val]
        exact settled.now_eq some_
    · have count := settled.inv.ringFrozen
      have len := settled.inv.messages
      dsimp only at count len
      rw [count, len]; rfl
  · have ran : Host.room_for_answer mem s.host now =
        ok (decide (s.host.icmp.len < s.host.icmp.most), s.host) := by
      rw [IpEffect.room_for_answer_eq, ite_eq_right full, bind_ok]
    refine ⟨s.host, q, [], _, ⟨ran, rfl, rfl, by cases q; rfl, .nil, ?_, rfl, rfl, rfl, hinv.owed, .nil rfl, fun _ => rfl⟩, hinv⟩
    rw [hinv.ringFrozen, hinv.messages]; rfl

theorem ReportRoomAtClock.of_inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64}
    (inv : IpInv mem c e4 e6 g4 g6 s q) (clock : (callNow now).val ≤ s.host.now.val) (t : Nat) :
    ReportRoomAtClock mem (hostOf c e4 e6 g4 g6) s.host q now t := by
  obtain ⟨settled, left, drops, room, checked, _⟩ := room_for_answer_replay inv now t
  have now_eq : settled.now = s.host.now := UScalar.eq_of_val_eq (by
    have moved := checked.clock
    split at moved
    · exact moved
    · rw [Nat.max_eq_right clock] at moved
      exact moved)
  have eq : settled = { s.host with icmp := settled.icmp } := by
    simpa only [now_eq] using checked.host_eq
  refine ⟨settled.icmp, left, drops, room, ?_⟩
  rw [← eq]
  exact checked

end IpLayerFrontFitting
