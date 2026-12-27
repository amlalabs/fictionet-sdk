import IpLayer.Top.Join.OwedSameLimit4
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # When `v6.echo` answers, and what it sends (`crates/layers/ip/src/v6.rs`, RFC 4443 4.2)

`v6_echo_silent`: a request from `::` or `::1`, or to a group of a host that has no address to answer
from, changes nothing. `v6_echo_sends`: any other request is answered by one `v6.send` of its data.
`v6_echo_owed`: only the messages owed change. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host answers a request from `source` to `destination` from `own`: from the address the request
was sent to, or, for one sent to a group, from the source it selects for the requester. -/
def AnswersFrom (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (source destination own : U128) : Prop :=
  (multicast6 (natBytes 16 destination.val) = true ∧ Host.source_for6 mem host source = ok (some own)) ∨
    (multicast6 (natBytes 16 destination.val) = false ∧ own = destination)

theorem v6_echo_silent (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (why : ((h.source = 0#u128) || (h.source = 1#u128)) = true ∨
      (multicast6 (natBytes 16 h.destination.val) = true ∧ Host.source_for6 mem host h.source = ok none)) :
    v6.echo mem host h at_ req p = ok host := by
  obtain ⟨_, group, rfl⟩ := ok_of_spec (multicast_spec h.destination)
  unfold v6.echo
  split
  · rfl
  · rename_i other
    obtain ⟨to_group, unselected⟩ := why.resolve_left other
    rw [group, bind_ok, v6_if_t to_group, unselected, bind_ok]

/-- The reply carries the request's data `data`, and may take `room` octets of it: what the path to the
requester takes (`limit`), less the eight of the ICMPv6 header. -/
theorem v6_echo_sends (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (header : at_.val + 8 ≤ h.end.val) (inside : h.end.val ≤ p.length)
    (source : ((h.source = 0#u128) || (h.source = 1#u128)) = false) {own : U128}
    (answers : AnswersFrom mem host h.source h.destination own) {limit : U32}
    (limited : Host.payload_max6 mem host h.source = ok limit) :
    ∃ (data : Slice U8) (room : Usize), data.val = p.val.slice (at_.val + 8) h.end.val ∧
      data.length + 8 + at_.val = h.end.val ∧ room.val = limit.val - 8 ∧
      ∀ h', v6.send mem host (h.source, own) (.V6EchoReply req)
          (Array.make 3#usize [data, Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)]) room =
            ok h' →
        v6.echo mem host h at_ req p = ok h' := by
  obtain ⟨_, group, rfl⟩ := ok_of_spec (multicast_spec h.destination)
  obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize)
    (by have := h.end.hBounds; scalar_tac))
  have hat8_val : at8.val = at_.val + 8 := hat8v
  obtain ⟨data, hdata_ok, hdata_v, hdata_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } p
      (by change at8.val ≤ h.end.val; omega) inside)
  dsimp only at hdata_v hdata_l
  let room : Usize := core.num.Usize.saturating_sub (UScalar.cast .Usize limit) 8#usize
  have hroom : room.val = limit.val - 8 := by
    simp only [room]; rw [CodecMeaning.usize_sat_sub_val, U32.cast_Usize_val_eq]; rfl
  refine ⟨data, room, by rw [hdata_v, hat8_val], by omega, hroom, fun h' sent => ?_⟩
  unfold v6.echo
  rw [v6_if_f (by rw [source]; decide)]
  rcases answers with ⟨to_group, select⟩ | ⟨to_group, same⟩
  on_goal 1 => rw [group, bind_ok, v6_if_t to_group, select, bind_ok]
  on_goal 2 => rw [group, bind_ok, v6_if_f (by rw [to_group]; decide), ← same]
  all_goals exact v6_step_bind hat8 (v6_step_bind hdata_ok (v6_step_bind limited (v6_step_bind (show lift _ = ok _ from rfl)
    (v6_step_bind (show lift _ = ok room from rfl) (v6_step_bind (show lift _ = ok _ from rfl)
      (v6_step_bind (show lift _ = ok _ from rfl) sent))))))

end IpLayerV6

/-! ### What this call may do to the host -/

namespace IpLayerMoves

open IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v6_echo_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hd : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) :
    v6.echo mem h hd at_ request p =
      Std.bind (v6.echo mem h hd at_ request p) (fun r => ok (withOwedSameLimit4 h r)) := by
  unfold v6.echo
  frame_steps closing (v6_send_same_limit4 _ _ _ _ _ _)

end IpLayerMoves
