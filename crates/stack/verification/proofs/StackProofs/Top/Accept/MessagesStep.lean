import IpLayer.Top.RingSize
import StackProofs.Top.Accept.MessagesCount
import StackProofs.Top.Accept.MessagesFrame
import StackProofs.Top.Accept.MessagesRoutes
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReceive

/-! # One plain frame of a poll

`Answering` is what stands before a frame of the poll: IP routes by what the program gave, it owes `owed`, and it has
counted no more errors than frames came that are no Echo Request. A plain frame leaves the answer to it behind `owed`
when it may have a first hop, and keeps the rest (`Answering.frame`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open RfcFormIpReading (ipWire)
open IpLayerQueue (Owes)
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g : Program} {clock : Int} {held : List (Nat × Nat)} {most : Nat} {past : List (List U8)}
  {owed : List StackBoundary.Frame}

/-- A packet that `MessagesAnswered` asks an answer to. -/
def AsksAnswer (g : Program) (held : List (Nat × Nat)) (most : Nat) (f : List U8) : Prop :=
  PlainEcho held most f ∨ NoReceiver g held most f ∨ NoProtocol held most f

/-- No socket of the program has this UDP port. -/
def NoSocket (g : Program) (port : Nat) : Prop := ∀ h ∈ g.udps, ∀ slot q, g.port h = some (slot, q) → q.val ≠ port

structure Answering (g : Program) (clock : Int) (held : List (Nat × Nat)) (most : Nat) (past : List (List U8))
    (owed : List StackBoundary.Frame) (stack : stackOn! p.link p.ip) (set : p.Sockets) : Prop where
  limit : most ≤ stack.link.receive_limit.val
  routes : RoutesByProgram (ipAdmissionView stack.ip.host) stack.last_now g clock
  nets : netsOf (ipAdmissionView stack.ip.host).addresses4 = held
  owes : Owes (ipMem p.ip) stack.ip.host.icmp owed
  short : ∀ a ∈ owed, ShortMessage a
  /-- No report of a group goes before them. -/
  quiet : stack.ip.host.reports.len = 0#usize
  errors : ErrorsWithin stack.ip.host.limit4 (past.filter notEcho).length
  ports : ∀ port, NoSocket g port → PortFree p.udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp.rows port

/-- `a` is owed for the packet `f`: it answers it, and goes to an IPv4 hop. -/
def OwedFor (f : List U8) (a : StackBoundary.Frame) : Prop := (∀ b, a.bytes = ipWire b → Answers4 f b) ∧ a.nextHop.length = 4

/-- `owed'` is `owed` with the answer to `f` behind it, which it lacks only when `f` surely has no hop back. -/
def Adds (g : Program) (held : List (Nat × Nat)) (clock : Int) (f : List U8) (owed owed' : List StackBoundary.Frame) : Prop :=
  (∃ a, owed' = owed ++ [a] ∧ OwedFor f a ∧ MayHaveHop g held clock f) ∨
    owed' = owed ∧ ¬ HasHop g held clock f

theorem AsksAnswer.packet {f : List U8} (plain : AsksAnswer g held most f) : PlainPacket held most f := by
  rcases plain with ⟨⟨a, b, c, d, short, rest⟩, -⟩ | none_ | none_
  · exact ⟨a, b, c, d, short.trans (Nat.min_le_right ..), rest⟩
  · exact none_.1
  · exact none_.1

/-- The reply to it has its length. -/
theorem AsksAnswer.echo {f : List U8} (plain : AsksAnswer g held most f) (icmp : octet f 9 = 1) : f.length ≤ 576 := by
  rcases plain with echo | none_ | none_
  · have := echo.1.2.2.2.2.1; omega
  · rw [none_.2.1] at icmp; cases icmp
  · exact absurd (by simp [icmp]) none_.2

/-- IP has the places for replies that it started with. -/
theorem owed_places {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (starts : ∀ q, m.base.ipStart q → 4 ≤ q.ring) : 4 ≤ state.ifaceState.stack.ip.host.icmp.most.val := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached.lower.lower.ip
  obtain ⟨_, start, same⟩ := routedRuns_ring at_.runs.runs
  rw [← at_.inv.ringFrozen, same]
  exact starts _ start.2.2.2.2.2.2.2.2

theorem Answering.frame {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (bare : state.ifaceState.stack.link.medium = .Ip) (ring : ∀ q, m.base.ipStart q → 4 ≤ q.ring)
    (at_ : Answering g clock held most past owed state.ifaceState.stack state.sockets) (few : owed.length < 4) {frame : Slice U8}
    (plain : AsksAnswer g held most frame.val)
    (errors : ¬ PlainEcho held most frame.val → ((past ++ [frame.val]).filter notEcho).length ≤ 10)
    {stack : stackOn! p.link p.ip} {set : p.Sockets}
    (ran : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) state.ifaceState.stack state.sockets frame = ok (stack, set))
    (limit : stack.link.receive_limit = state.ifaceState.stack.link.receive_limit) :
    OwesNoMore state.ifaceState.stack.last_now state.sockets set ∧
      ∃ owed', Answering g clock held most (past ++ [frame.val]) owed' stack set ∧ Adds g held clock frame.val owed owed' := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := reached.lower.lower.ip
  have packet := plain.packet
  obtain rfl : netsOf e4 = held := atSt.inv.reading.2.2.1 ▸ at_.nets
  obtain ⟨-, -, time⟩ := callTime_eq_val_of_le_max_instant reached.lower.maxTime
  obtain ⟨tcp, owed', left⟩ := frame_left (s := state.ifaceState.stack) atSt ⟨_, _, _, _, PublicPollAt.udpSince reached⟩ bare (packet.2.2.2.2.1.trans at_.limit) at_.owes
    (by rw [← at_.owes.messages]; exact ((List.length_filter_le ..).trans_lt few).trans_le (owed_places reached ring))
    ⟨few, at_.short⟩
    (plain.imp_right fun none_ => by
      have echo : octet frame.val 9 ≠ 1 := by
        rcases none_ with udp | other
        · rw [udp.2.1]; decide
        · exact fun one => other.2 (by simp [one])
      have counts := errors fun is => echo is.2.1
      rw [List.filter_append, List.length_append, List.filter_singleton, show notEcho frame.val = true by simp [notEcho, echo]] at counts
      refine ⟨⟨packet, ?_⟩, at_.errors.1, at_.errors.2.trans (Nat.add_le_add_left (Nat.le_of_succ_le_succ counts) _)⟩
      exact none_.imp (fun udp => ⟨udp.2.1, udp.2.2.1, udp.2.2.2.1, udp.2.2.2.2.1, at_.ports _ udp.2.2.2.2.2⟩) (·.2)) ran
  obtain ⟨kept, owes, reports, leaves⟩ := left
  have routes := at_.routes.kept kept.settings
  have nets : netsOf (ipAdmissionView stack.ip.host).addresses4 = netsOf e4 :=
    (congrArg (fun h => netsOf (h.1.1.1.val.take h.1.1.2.val)) kept.settings).trans at_.nets
  have now : stack.ip.host.now = state.ifaceState.stack.last_now :=
    UScalar.eq_of_val_eq (by rw [kept.clock, time, Nat.max_eq_left reached.lower.ready.ipClock])
  refine ⟨tcp, owed', ⟨limit ▸ at_.limit, ?_, nets, owes, leaves.short plain.echo at_.short, by rw [reports]; exact at_.quiet, ?_, fun port none_ => ?_⟩, ?_⟩
  · rw [(deliver_frame_keeps_fields _ ran).1]; exact routes
  · have whole : word frame.val 6 % 16384 = 0 := by rcases packet.2.2.2.2.2.1 with zero | zero <;> rw [zero]
    rw [List.filter_append, List.length_append]
    rcases frame_counts bare whole ran at_.errors with same | ⟨more, other⟩
    · exact ⟨same.1, same.2.trans (by omega)⟩
    · simpa [other] using more
  · exact (at_.ports port none_).aged p.storage.udpLayer.rows (udpDeliverFrame_aged p.storage.udpLayer p.storage.udpEntries ran).rows
  · rw [← now] at routes
    rw [← nets] at packet ⊢
    rcases leaves with ⟨f, rfl, answers, _, _, hop, to_⟩ | ⟨rfl, _, none_⟩
    · exact .inl ⟨f, rfl, ⟨answers, by simp [to_, FictionetSpec.Ip.natBytes]⟩, mayHaveHop_of_hop routes packet hop⟩
    · exact .inr ⟨rfl, fun has => hop_of_hasHop routes packet has none_⟩

#print axioms Answering.frame

end StackAccept
