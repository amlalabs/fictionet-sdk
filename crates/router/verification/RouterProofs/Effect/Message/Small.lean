import FictionetRouter.Groups.message_unreachable4
import FictionetRouter.Groups.message_message4
import FictionetRouter.Groups.message_message6
import FictionetRouter.Groups.message_quoted
import FictionetRouter.Groups.message_written
import FictionetRouter.Groups.message_outgoing

/-! # Pure helpers for ICMP error and redirect messages

Totality and value specifications for the leaf helpers in `router/src/message.rs`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Message

theorem unreachable4_spec (code : U8) :
    message.unreachable4 code ⦃ m =>
      m = .V4DestinationUnreachable code .Unused ⦄ := by
  unfold message.unreachable4
  simp [WP.spec_ok]

theorem message4_spec (report : message.Report) :
    message.message4 report ⦃ _ => True ⦄ := by
  unfold message.message4
  cases report with
  | NoRoute => exact WP.spec_mono (unreachable4_spec 0#u8) fun _ _ => trivial
  | OutOfHops => simp [WP.spec_ok]
  | NoAnswer => exact WP.spec_mono (unreachable4_spec 1#u8) fun _ _ => trivial
  | StaysOnLink => exact WP.spec_mono (unreachable4_spec 0#u8) fun _ _ => trivial
  | TooBig mtu =>
    dsimp only
    split
    · simp [WP.spec_ok]
    · simp only [lift, bind_ok, WP.spec_ok]
  | RouteFailed => exact WP.spec_mono (unreachable4_spec 5#u8) fun _ _ => trivial
  | Wrong _ => simp [WP.spec_ok]
  | OffRoute => simp [WP.spec_ok]
  | Refused => exact WP.spec_mono (unreachable4_spec 13#u8) fun _ _ => trivial
  | Redirect n =>
    dsimp only
    cases n.address with
    | V4 _ => simp [WP.spec_ok]
    | V6 _ => exact WP.spec_mono (unreachable4_spec 0#u8) fun _ _ => trivial

theorem message6_spec (report : message.Report) :
    message.message6 report ⦃ _ => True ⦄ := by
  unfold message.message6
  cases report <;> simp [WP.spec_ok]

theorem quoted_spec (len room : Usize) :
    message.quoted len room ⦃ q => q.val = min len.val room.val ⦄ := by
  unfold message.quoted
  split <;> (simp only [WP.spec_ok]; scalar_tac)

theorem written_spec (is_there : Bool) (len : Usize) :
    message.written is_there len ⦃ r =>
      r = if is_there then some len else none ⦄ := by
  unfold message.written
  split <;> simp [WP.spec_ok]

theorem outgoing_spec (src dst : U128) (hop_limit : U8) :
    message.outgoing src dst hop_limit ⦃ o =>
      o.traffic_class = 0#u8 ∧ o.flow_label = 0#u32 ∧
      o.next_header = fictionet_proto_ip.ipv6.ICMPV6 ∧
      o.hop_limit = hop_limit ∧ o.source = src ∧ o.destination = dst ⦄ := by
  unfold message.outgoing
  simp [WP.spec_ok]

end RouterProofs.Effect.Message
