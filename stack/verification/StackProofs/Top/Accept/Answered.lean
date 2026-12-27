import StackProofs.Top.Accept.AnsweredDatagram
import StackProofs.Top.Accept.AnsweredResetEmpty
import StackProofs.Top.Accept.AnsweredSegment
import StackProofs.Top.Accept.AnsweredSyn
import StackProofs.Top.Accept.DialsAnsweredStep
import StackProofs.Top.Accept.QuietAtMade
import StackProofs.Top.Accept.QuietResetStart
import StackProofs.Top.Accept.ResolvedBegun
import StackProofs.Top.Glue.AfterQuiet

/-! # What could go to a neighbor went before Link gave up its place

Link gives up a place in a poll only of a neighbor it knew when the sending began (`CallRan.resolved_begun`). A packet
that could go before the poll and still can was put off where the poll had nothing more to send: its hop had no link
address there (`HopLacks`). So that hop had none when the sending began either (`CallRan.unresolved_begun`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerState LinkLayerTop StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before begun mid after : p.State}
  {call : PublicCall p before after} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}

/-- **`answered`**, for a poll that sends. -/
theorem CallRan.answered (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (room : ¬ step.noRoom) (tcpNow : Nat)
    (stood : Stood codeOffsets s n after next
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) (a : _root_.Link.Nd.Ip6) (who : Sender) :
    ¬ LeftBehind codeOffsets s r
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (recordsSeen seen items) step.addressing (msOf step.now) a who := by
  intro left
  obtain rfl : told = g := tells.of_finished c.ran.shown (by
    rw [c.ran.shown.said] at sending
    revert sending; cases shownBy call <;> simp [sends, FinishesPoll])
  obtain ⟨_, mid, _, _, _, _, _, at_⟩ := c.quiet_at sending (not_not.mp room)
  have hops := at_.after_quiet.hops
  have settled := atRest_of_settled stood.with_.program c.there sending (not_not.mp room)
  have time : after.ifaceState.stack.last_now.val = msOf step.now := by
    rw [last_now_eq_msOf c.there.lower.maxTime c.there.lower.timeRead, ← c.ran.shown.clock_after]
  have ethernet := (c.gave_up_six left.gave).1
  have lacks : HopLacks mid.ifaceState.stack a := by
    cases who with
    | syn => exact syn_left_behind at_ hops stood settled time left
    | connection => exact segment_left_behind at_ hops stood settled time left
    | reset =>
      obtain empty | some_ := Nat.eq_zero_or_pos mid.sockets.tcp.host.owed_len.val
      · exact reset_empty_left_behind at_ hops stood time left empty
      · have medium := at_.reached.lower.medium.trans ((at_.received.trans at_.quiet).base ▸ ethernet)
        exact reset_left_behind_nonempty at_ stood medium some_ (time ▸ left.still)
          fun hop wants => left.noOther hop (time ▸ wants)
    | datagram => exact datagram_left_behind c at_ hops left
  obtain ⟨_, is, unknown⟩ := c.unresolved_begun sending at_ ethernet lacks
  obtain ⟨_, same, known⟩ := c.resolved_begun at_ left.gave
  exact unknown (bytes16_inj (is.trans same.symm) ▸ known)

end StackAccept
