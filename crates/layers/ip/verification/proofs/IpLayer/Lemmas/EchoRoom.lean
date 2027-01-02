import IpLayer.Effect.Host.Room
import IpLayer.Top.Join.RoomMade
import IpLayer.Lemmas.Age
import IpLayer.Lemmas.Queue.FramesOwed

/-! # Room for the Echo Reply to a reassembled request

An Echo Request that came in fragments makes room in a full ring of owed messages as one that came
whole does (`Host.place_for_answer`): the messages at the head that no longer fit their path go. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerFrontFitting

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Making room when the ring is full leaves the ring `ring`: the messages `drops` at its head,
each longer than its path allows at `now`, are gone, and `rest` is still owed. If the ring is still
full, the head of `rest` fits its path at `now`. -/
structure EchoRoom
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (drops rest : List StackBoundary.Frame) : Prop where
  run : Host.place_for_answer mem s.host now = ok (decide (ring.len < ring.most), { s.host with icmp := ring })
  stale : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops rest
    (q.ring ≤ ({ q with owed := rest } : Whole.State).messages)
  sameQueue : SameQueue mem [] s.host.icmp ring
  inv : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring } } { q with owed := rest }

/-- Room is made at the host's own clock, so the clock stays. -/
theorem echo_room_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (inv : IpInv mem c e4 e6 g4 g6 s q) (clock : now.val = s.host.now.val) :
    ∃ ring drops rest, EchoRoom mem c e4 e6 g4 g6 s q now ring drops rest := by
  by_cases full : s.host.icmp.len >= s.host.icmp.most
  · obtain ⟨settled⟩ := settle_owed_drops_spec mem c e4 e6 g4 g6 s q now now.val inv
    have kept : settled.clock = s.host.now := by
      by_cases none_ : settled.drops = []
      · exact settled.none_dropped none_
      · refine UScalar.eq_of_val_eq ?_
        have below := inv.nowBelowMax
        rw [settled.now_eq none_, clock]
        omega
    have held := inv.messages
    have size := inv.ringFrozen
    -- The same call read from the state whose estimates are aged to `now` says where the drops stop.
    obtain ⟨_, qa, aged⟩ := IpLayerAge.ip_age inv now.val (clock ▸ inv.agedLe) (Nat.le_of_eq clock)
    have shape := aged.state_eq
    obtain ⟨p4, pp, hp4, hpp⟩ : ∃ p4 pp, qa.pmtu4 = p4 ∧ qa.paths.paths = pp := ⟨_, _, rfl, rfl⟩
    rw [hp4, hpp] at shape
    subst shape
    obtain ⟨at_now⟩ := settle_owed_spec mem c e4 e6 g4 g6 s _ now now.val aged.inv
      (fun _ => by show now.val = max now.val s.host.now.val; omega)
    have ring_eq : at_now.ring = settled.ring :=
      congrArg Host.icmp (Library.ok_inj (at_now.run.symm.trans settled.run))
    have left_eq : at_now.state.owed = settled.state.owed :=
      Owes.unique (ring_eq ▸ at_now.inv.owed) settled.inv.owed
    have counts := IpLayerAge.related_later inv.pmtu aged.inv.pmtu (clock ▸ inv.agedLe)
    rw [inv.cfgEq] at counts
    have paths_eq : ({ q.paths with paths := pp } : HostPaths) =
        (countingAt now.val c.path_mtu_expiry_ms.2 q).paths := by rw [show pp = _ from counts]; rfl
    refine ⟨settled.ring, settled.drops, settled.state.owed,
      { run := by rw [IpEffect.place_for_answer_eq, ite_eq_left full, settled.run, kept, bind_ok]
        stale :=
          { went := settled.settled.went
            stops := fun _ => left_eq ▸ (at_now.settled.stateEq ▸ at_now.fitted trivial).counting paths_eq rfl
            full := fun _ => by
              have least : s.host.icmp.most.val ≤ s.host.icmp.len.val := full
              omega }
        sameQueue := settled.settled.sameQueue
        inv := ?_ }⟩
    have after := settled.inv
    rw [kept, settled.settled.stateEq] at after
    exact after
  · exact ⟨s.host.icmp, [], q.owed,
      { run := by rw [IpEffect.place_for_answer_eq, ite_eq_right full, bind_ok]
        stale := .nil fun still => full (inv.ringFrozen.symm.trans_le (still.trans inv.messages.le))
        sameQueue := .rfl
        inv := inv }⟩

end IpLayerFrontFitting

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem echo_room_moves {room : Bool} (ran : Host.place_for_answer mem h now = ok (room, h')) :
    HostMoves now h h' := by
  rw [IpEffect.place_for_answer_eq] at ran
  obtain ⟨settled, ran, done⟩ := Library.bind_ok_inv ran
  cases (Library.ok_pair_inj done).2
  split at ran
  · exact host_settle_owed_moves ran
  · cases Library.ok_inj ran; exact .refl _

theorem answer_room_moves {room : Bool} {len : Usize} (ran : Host.room_for_answer mem h now len = ok (room, h')) :
    HostMoves now h h' := by
  rw [IpEffect.room_for_answer_eq] at ran
  obtain ⟨⟨_, placed⟩, place, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    cases (Library.ok_pair_inj ran).2
    exact (echo_room_moves place).trans (.same rfl rfl ⟨rfl, rfl⟩)
  · cases (Library.ok_pair_inj ran).2
    exact echo_room_moves place

end IpLayerMoves
