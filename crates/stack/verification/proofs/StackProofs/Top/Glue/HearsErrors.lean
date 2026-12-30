import IpLayer.Top.Inside.Arrive
import IpLayer.Top.Inside.ErrorHeard
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Effect.Stack.DrainNotice
import StackProofs.Effect.Tx.InsideRun
import StackProofs.Lemmas.HeadlineBridges
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Wake.IdleError

/-! # What the sockets hear of the messages that the host owes itself

Such a message brings the transports an ICMP error at most, and none that tells an MTU (`IpLayerTop.BringsError`). What TCP keeps
through such an error it keeps (`HearsErrors.keeps`), so an idle TCP stays idle. A packet for another transport leaves TCP alone.
When the host owes itself only errors about UDP datagrams, the transports are not told to go on. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop (BringsError)
open DatagramsEffect (TellsNoMtu)
open TcpTop (IdleUntil)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The calls above IP at `now` for messages that the host owed itself. When `only`, each brought an error. -/
inductive HearsErrors {U : Type} (above : Upper U) (now : U64) (errsOnly : Prop) : U → U → Prop
  | same {s} : HearsErrors above now errsOnly s s
  | unblock {s next} (done : ¬ errsOnly) (run : above.unblocked s = ok next) : HearsErrors above now errsOnly s next
  | error {s next protocol e refused} (quiet : TellsNoMtu e)
      (run : above.arrive s now (.Upward (.Error protocol e)) = ok (refused, next)) : HearsErrors above now errsOnly s next
  | learn {s next lesson} (run : above.too_big_taken s = ok (lesson, next)) : HearsErrors above now errsOnly s next
  | trans {s middle next} (first : HearsErrors above now errsOnly s middle) (then_ : HearsErrors above now errsOnly middle next) :
      HearsErrors above now errsOnly s next

section Packet

variable {im : IpMemory} {U : Type} {above : Upper U} {upper upper' : U} {errsOnly : Prop} {now : U64} {packet : Slice U8} {a}
  {host next last : StackDifftest.StackHost im}

/-- After an error the transports are asked for the MTU they learned. -/
private theorem taken_heard (run : tx.error_taken_local above im.mem host upper now = ok (last, upper')) : HearsErrors above now
    errsOnly upper upper' := by
  unfold tx.error_taken_local at run
  obtain ⟨⟨lesson, _⟩, tell, run⟩ := Library.bind_ok_inv run
  cases lesson with
  | none => cases Library.ok_inj run; exact .learn tell
  | some =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .learn tell

/-- One message brings them no more than that. -/
theorem BringsError.heard (brings : BringsError a) (more : errsOnly → a ≠ .Done)
    (arrives : fictionet_layer_ip.Host.arrive_local (StackEffect.Tx.ipMem im) host now packet = ok (a, next))
    (run : tx.deliver_local_packet above im.mem host upper now packet = ok (last, upper')) : HearsErrors above now errsOnly upper
        upper' := by
  unfold tx.deliver_local_packet at run
  rw [show fictionet_layer_ip.Host.arrive_local _ host now packet = _ from arrives, bind_ok, uncurry_apply_pair] at run
  cases brings with
  | nothing =>
    obtain ⟨_, unblock, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .unblock (more · rfl) unblock
  | error quiet =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, pass, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    refine .trans (.error quiet pass) ?_
    split at run
    · exact taken_heard run
    · cases Library.ok_inj run; exact .same

end Packet

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {errsOnly : Prop}

/-- A packet for another transport leaves TCP alone, but for such calls. -/
theorem deliver_local_beside_tcp {im : IpMemory} {now : U64} {packet : Slice U8} {a protocol}
    {host next last : StackDifftest.StackHost im} (other : protocol ≠ fictionet_layer_tcp.PROTOCOL)
    (goes : ∃ d, a = .Up (.Upward (.Transport protocol d))) (arrives : fictionet_layer_ip.Host.arrive_local
        (StackEffect.Tx.ipMem im) host now packet = ok (a, next))
    (run : tx.deliver_local_packet (socketUpper tcp udp) im.mem host ss now packet = ok (last, after)) :
    ∃ own, own.tcp = ss.tcp ∧ HearsErrors (socketUpper tcp udp) now errsOnly own after := by
  unfold tx.deliver_local_packet at run
  rw [show fictionet_layer_ip.Host.arrive_local _ host now packet = _ from arrives, bind_ok, uncurry_apply_pair] at run
  obtain ⟨_, rfl⟩ := goes
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, pass, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  refine ⟨_, (socket_arrive_tcp pass).resolve_right fun ⟨_, _, _, named⟩ => other (Library.ok_inj named), ?_⟩
  split at run
  · exact taken_heard run
  · cases Library.ok_inj run; exact .same

variable {now : U64}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- What TCP keeps when it is told to go on, hears of such an error and is asked for its lesson, it keeps. -/
theorem HearsErrors.keeps {Kept : fictionet_layer_tcp.Tcp TM B G C O → Prop} (heard : HearsErrors (socketUpper tcp udp) now errsOnly
    ss after)
    (unblocked : ¬ errsOnly → ∀ {a b}, Kept a → (StackHeadlineJoin.tcpTakes Mem).LayerInst.unblocked a = ok b → Kept b)
    (error : ∀ {a b protocol e answer}, Kept a → TellsNoMtu e →
      (StackHeadlineJoin.tcpTakes Mem).arrive a now (.Upward (.Error protocol e)) = ok (answer, b) → Kept b)
    (learned : ∀ {a b lesson}, Kept a → (TcpLayerTopJoin.tcpLearns Mem).learned a = ok (lesson, b) → Kept b)
    (kept : Kept ss.tcp.host) : Kept after.tcp.host := by
  induction heard with
  | same => exact kept
  | unblock done run =>
    obtain ⟨_, _, told, -, rfl⟩ := StackEffect.socket_unblocked_ran run
    exact unblocked done kept told
  | error quiet run =>
    obtain same | ⟨⟨_, took⟩, -⟩ := socket_arrive_tcp run
    · rw [same]; exact kept
    · exact error kept quiet took
  | learn run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp _ = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
    obtain ⟨⟨lesson, _⟩, asked, run⟩ := Library.bind_ok_inv run
    have kept := learned kept asked
    cases lesson with
    | some => cases Library.ok_inj run; exact kept
    | none =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact kept
  | trans _ _ first then_ => exact then_ (first kept)

/-- An idle TCP stays idle. -/
theorem HearsErrors.tcp_idle (laws : TcpLayerTopInv.TcpStorageLaws Mem) (heard : HearsErrors (socketUpper tcp udp) now errsOnly ss
    after)
    {wake : U64} (idle : IdleUntil Mem ss.tcp.host wake) : IdleUntil Mem after.tcp.host wake :=
  heard.keeps (Kept := (IdleUntil Mem · wake))
    (fun _ => fun idle told => by
      replace told := (TcpEffect.Tcp.layer_unblocked_eq ..).symm.trans told
      rw [idle.mask] at told
      cases Library.ok_inj told
      exact idle)
    (fun idle quiet hears => idle.hears_error laws quiet hears)
    (fun idle asked => by
      cases Library.ok_inj ((TcpLayerTopJoin.learned_eq Mem _).symm.trans asked)
      exact idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)) idle

#print axioms HearsErrors.keeps
#print axioms deliver_local_beside_tcp

end StackGlue.Poll
