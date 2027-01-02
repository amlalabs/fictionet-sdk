import IpWork.RoomKept
import IpWork.StoredWriteV6
import IpWork.ChecksumV6
import IpWork.DecodeProgress
import IpWork.AddressCalls
import IpWork.Loops.SourceSelect
import FictionetLayerIpCounted.v6_echo
import FictionetLayerIpCounted.v6_icmp
import FictionetLayerIpCounted.v6_echo_whole

/-! # Work of an ICMPv6 message for the host -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.v6.echo_path

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A host that owes no more messages answers an echo with the same work. -/
theorem v6.echo_work (waits : icmp.Icmp.Waits mem host.icmp) (kept : HostKept mem 0 host after) (h : fictionet_proto_ip.ipv6.Packet)
    (at_ : Usize) (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) :
    Bounded (v6.echo mem after h at_ request p)
      (40000 + 1000 * p.length + icmp.Icmp.slotBound host.icmp.len.val + 500 * (host.v6_len.val + host.routes6_len.val)) := by
  have own : Bounded (v6.echo mem after h at_ request p)
      (40000 + 1000 * p.length + icmp.Icmp.slotBound after.icmp.len.val + 500 * (after.v6_len.val + after.routes6_len.val)) := by
    have source (dst) : Bounded (Host.source_for6 mem after dst) (12 + 275 * after.v6_len.val) :=
      (Host.source_for6_work mem after dst Usize.max (fun s _ => by scalar_tac)).mono (by
        have fewer : Nat.min after.v6_len.val Usize.max * 275 ≤ after.v6_len.val * 275 := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
        omega)
    have send := fun ends message data one two => v6.send_work (kept.waits waits) ends message (Array.make 3#usize [data, one, two])
      (n := data.length + one.length + two.length) (Nat.add_assoc _ _ _).ge
    have none_ : ∀ s, lift (Array.to_slice (Std.Array.empty U8)) = ok s → s.length = 0 := fun s run => by cases Library.ok_inj run; rfl
    unfold v6.echo
    bound_walk_split
    bound_prep
    all_goals scalar_tac
  rw [kept.v6, kept.routes6] at own
  exact own.mono (by have := icmp.Icmp.slotBound_mono (m := host.icmp.len.val) kept.owed; omega)

seal v6.echo in
theorem v6.echo_whole_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (d : Slice U8) :
    Bounded (v6.echo_whole mem host now h at_ d)
      (50000 + 2000 * d.length + 500 * (host.v6_len.val + host.routes6_len.val) + roomForAnswerBound host.icmp.len.val) := by
  have echo := fun after kept => v6.echo_work (after := after) waits kept
  have both := roomForAnswerBound_slot host.icmp.len.val
  unfold v6.echo_whole
  bound_walk_split
  bound_prep
  all_goals first
    | scalar_tac
    | exact .refl
    | exact Host.room_for_answer_kept (by assumption)

seal v6.echo in
theorem v6.icmp_work (waits : icmp.Icmp.Waits mem host.icmp) (kept : HostKept mem 0 host after) (now : U64) (fragments : Bool)
    (d : Slice U8) :
    Bounded (v6.icmp mem after now fragments d)
      (50000 + 3000 * d.length + fictionet_proto_ip.Counted.decodeInputBound d.length + icmp.Icmp.slotBound host.icmp.len.val +
        500 * (host.v6_len.val + host.routes6_len.val)) := by
  have echo := v6.echo_work waits kept
  have addresses := kept.v6
  have decode := fictionet_proto_ip.Counted.ipv6.decode.work d
  unfold v6.icmp
  bound_walk_split
  bound_prep
  all_goals scalar_tac

end fictionet_layer_ip.Counted
