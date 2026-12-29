import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollPublicPollJoinReportsJoined
import StackProofs.Top.Glue.PollPublicPollJoinReportsUdp
import StackProofs.Top.Glue.PollUdpConfiguredSizeStep
import StackProofs.Top.Glue.PollReportMarksFrame
import TcpLayer.Effect.Tcp.ArriveAnswer
import UdpLayer.Top.ArriveAnswer

/-! # What the entries got of a delivered frame

An ICMP error that UDP hands up is written in the entry of its socket. No other arrival writes an entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {A N : Type} {mtu : Nat} {before after : p.Sockets}
local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

private theorem finishUdpArrival_told {now : U64} {record answer next refusal}
    (arrived : (StackHeadlineJoin.udpTakes PUdp).arrive before.udp.udp now record = ok (answer, next))
    (run : finishUdpArrival p.udp before answer next = ok (refusal, after)) :
    EntriesTold (A := A) (N := N) mtu before after (udpTold (match answer with | .Up report => [report] | _ => [])) := by
  cases answer with
  | Done | Held | Refused => cases Library.ok_inj run; exact .none ⟨⟨id, id, id⟩, rfl, rfl⟩
  | Up report =>
    obtain ⟨row, _, error, _, rfl, -⟩ := UdpLayerTop.takes_arrive_up_icmp _ (udpRowsOkOfLawful p.storage.udpLayer.rows) arrived
    obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨rfl, [_], rfl, show UdpErrorsKept mtu { before.udp with udp := next } _ _ from
      .noted noted fun slot => by by_cases same_ : row = slot <;> simp [StackAccept.errorsOn, same_]⟩

/-- A record given to the sockets: what the pair of the transports hands up for it is in the entries. -/
private theorem socket_arrive_told {now : U64} {record refusal turn holder answer pair}
    (run : (socketUpper p.tcp p.udp).arrive before now record = ok (refusal, after))
    (ran : (transportsTakes PTcp PUdp).arrive (socketPair before turn holder) now record = ok (answer, pair)) :
    EntriesTold (A := A) (N := N) mtu before after (handedUp answer) := by
  have whole := run
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive p.tcp p.udp before now record = _ at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  obtain ⟨number, routed, run⟩ := Library.bind_ok_inv run
  unfold transportsTakes at ran
  simp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive,
    routed, Std.bind_ok] at ran
  split at run
  · rename_i isTcp
    rw [ite_eq_left isTcp] at ran
    obtain ⟨⟨_, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := TcpEffect.takes_arrive_answer_done arrived
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj ran
    exact .none ((socket_arrive_marks whole).2.1 (isTcp ▸ routed)).2
  · rename_i other
    rw [ite_eq_right other] at ran
    split at run
    · rename_i isUdp
      subst isUdp
      rw [ite_eq_left rfl] at ran
      obtain ⟨⟨answer, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
      have told := finishUdpArrival_told (A := A) (N := N) (mtu := mtu) (now := now) arrived
        ((socket_arrive_udp_eq p.tcp p.udp before now record _ _ routed arrived).symm.trans whole)
      cases answer <;> (obtain ⟨rfl, _⟩ := Library.ok_pair_inj ran; exact told)
    · rename_i neither
      rw [ite_eq_right neither] at ran
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj ran
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      exact .none (.refl _)

/-- What the joined layers hand up for a frame is in the entries after its delivery, and it marks the sockets. -/
theorem deliver_frame_told {s next : stackOn! p.link p.R p.MB} {mid : p.Sockets} {frame : Slice U8} {pending turn holder}
    {told : List (Told (layer.Either TcpNotice UdpLayerSim.Ab) A fictionet_interface_datagrams.SendRefusal)}
    (run : Stack.deliver_frame p.link.mem (socketUpper p.tcp p.udp) s before frame = ok (next, after))
    (first : FrameTold (socketUpper p.tcp p.udp) s frame before mid)
    (hands : HandsOn (networkTakes p.link p.R p.MB) (transportsTakes PTcp PUdp) ⟨s.link, s.ip, pending⟩
      (socketPair mid turn holder) s.last_now { bytes := frame } told) :
    (told ≠ [] → SocketsMarked after) ∧ EntriesTold mtu before after told := by
  have heard : SocketsKept before mid := first.keeps (.refl _) unblocked_kept
  rcases hands with ⟨none_, rfl⟩ | ⟨record, answer, _, handed, arrived, rfl⟩ <;>
    rcases deliver_frame_given run first pending with ⟨silent, kept⟩ | ⟨_, _, _, again, gave, kept⟩
  · exact ⟨fun up => (up rfl).elim, .none (heard.trans kept)⟩
  · exact (none_ _ again).elim
  · exact (silent _ handed).elim
  · obtain rfl := handed.unique again
    refine ⟨fun up => ?_, by
      simpa using (EntriesTold.none heard).trans ((socket_arrive_told gave arrived).trans (.none kept))⟩
    cases answer with
    | Up _ => exact (deliver_frame_tells run first handed).2 arrived
    | _ => exact (up rfl).elim

end StackGlue.Poll
