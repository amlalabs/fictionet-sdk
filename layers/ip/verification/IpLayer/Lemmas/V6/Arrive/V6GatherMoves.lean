import IpLayer.Lemmas.Reassemble.SlotCalls
import CoreProofs.Lemmas.Loop.Admissible
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Lemmas.V6.Arrive.V6KeepMoves
import IpLayer.Lemmas.V6.Icmp.V6EchoWhole
import IpLayer.Lemmas.V6.Send.V6Parameter

/-! # What gathering an IPv6 fragment may do to IP

`v6.reassembled`, `v6.completed` and `v6.gather`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- The packet put together is held, ends its reassembly, or is kept as a fragment (`v6_nested_moves`). -/
theorem v6_reassembled_moves (laws : MemLaws mem) {i : Usize} {out} (clock : ip.host.now.val = now.val)
    (used : SlotUsed mem ip.reasm.slots i.val)
    (ran : v6.reassembled mem ip now i = ok out) : KeptMoves mem now ip (out.1.2, out.2) := by
  unfold v6.reassembled at ran
  obtain ⟨slot, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, back⟩, unit, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have same := reasm_unit_mut_slots unit
  have freed : ∀ {new r h}, reasm.Reassembly.free mem (back new) i = ok r → HostMoves now ip.host h →
      KeptMoves mem now ip (none, { ip with host := h, reasm := r }) := fun {new _ _} free host =>
    ⟨.of_kept host ((same new).1 ▸ (reasm_free_slots laws free).1), fun _ no => by cases no⟩
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, new⟩, _, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  split at ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · obtain ⟨_, hold, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact ⟨.of_kept (.refl _) ((same new).1 ▸ reasm_hold_slots laws ((same new).1 ▸ used) hold),
        fun _ no => by cases no⟩
    · iterate 2 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      split at ran
      · split at ran
        · split at ran
          · obtain ⟨_, host, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
            refine freed free ?_
            split at host
            · exact v6_echo_whole_moves host
            · cases Library.ok_inj host; exact .refl _
          · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran; exact freed free (.refl _)
          · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran; exact freed free (.refl _)
          · obtain ⟨⟨_, _⟩, nested, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
            have moved := v6_nested_moves laws nested clock
            have written : IpMoves mem now ip { ip with reasm := back new } := .of_host (.refl _) (same new).1
            exact ⟨written.trans moved.moves, moved.used⟩
        · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran; exact freed free (.refl _)
      · obtain ⟨_, host, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        exact freed free (.of_owed (v6_parameter_owed ..) host)
  · obtain ⟨_, free, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact freed free (.refl _)

theorem v6_completed_moves (laws : MemLaws mem) : ∀ (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) i out,
    v6.completed mem ip now i = ok out → ip.host.now.val = now.val → SlotUsed mem ip.reasm.slots i.val →
      IpMoves mem now ip out.2 := by
  apply v6.completed_loop.fixpoint_induct mem now
    (motive := fun f => ∀ ip i out, f ip i = ok out → ip.host.now.val = now.val → SlotUsed mem ip.reasm.slots i.val →
      IpMoves mem now ip out.2)
  · exact Loop.answers_admissible2 _
  · intro f ih ip i out ran clock used
    dsimp only at ran
    obtain ⟨⟨⟨_, next⟩, ip1⟩, once, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have first := v6_reassembled_moves laws clock used once
    split at ran
    · cases Library.ok_inj ran; exact first.moves
    · have low := first.moves.host.clock
      have high := first.moves.host.late
      rw [clock] at low high
      rw [Nat.max_self] at high
      exact first.moves.trans (ih _ _ _ ran (Nat.le_antisymm high low) (first.used _ rfl))

theorem v6_gather_moves (laws : MemLaws mem) {cast : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {hd : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {out}
    (ran : v6.gather mem ip now cast p hd at_f = ok out) : IpMoves mem now ip out.2 := by
  unfold v6.gather at ran
  obtain ⟨⟨o, ip1⟩, keep, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  have kept := v6_keep_moves laws keep
  split at ran
  · cases Library.ok_inj ran; exact kept.moves
  · have late := kept.moves.host.late
    exact kept.moves.trans ((v6_completed_moves laws _ _ _ ran rfl (kept.used _ rfl)).at_time (Nat.le_max_left _ _))

end IpLayerMoves
