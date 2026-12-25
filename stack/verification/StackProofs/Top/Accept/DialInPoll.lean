import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Accept.IntactArrives
import StackProofs.Top.Accept.PollFrames
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.TcpNamesKept
import StackProofs.Top.Accept.TcpReadable
import TcpLayer.Top.Calls.AnswerArrives

/-! # A dial while a poll takes its frames

`StandsWith.dial_on`: TCP's log has the OPEN of a dial and the SYN that went, and what came for it is no more than the
frames since. `StandsWith.brought`: a frame of the dial's flow brings TCP its segment. `StandsWith.answer_taken`: so
the first frame, the answer to the SYN, leaves the row of the dial as `NameAnswered` says, and what follows without a
frame keeps it (`answered_on`, `PollEnds.answered`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open TcpTop (Heard DialOn NameAnswered NameKept)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before at_ after : p.State} {call : PublicCall p before after} {o : Offsets}
  {s : Settings} {n k : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records}
  {step : Step} {d : Dial} {time : Int} {seq window theirs : Nat} {nm : fictionet_interface_streams.tcp.TcpName}
  {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}

local notation "Memory" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The host that a poll routes for holds the addresses that the interface shows. -/
theorem InPoll.nets (here : InPoll before m k at_ next) :
    netsOf (ipAdmissionView at_.ifaceState.stack.ip.host).addresses4 =
      heldBy before.ifaceState.cx.addressing false := by
  have held := here.reached.lower.held
  have addresses := held.addrs4
  rw [← held.addressing_of_clear here.applied, here.context] at addresses
  exact congrArg netsOf addresses

/-- A finished poll leaves the context of the interface. -/
private theorem polled_context (call : PublicCall p before after) (finished : FinishesPoll (shownBy call)) :
    after.ifaceState.cx = before.ifaceState.cx := by
  have kept := call.context_kept
  cases call <;> first | exact kept | cases finished

/-- A SYN that went among the first frames went. -/
theorem SynOf.of_take {medium : fictionet_layer_link.Medium} {early : Nat}
    (went : SynOf medium { g with sent := g.sent.take early } d time seq window) :
    SynOf medium g d time seq window := by
  obtain ⟨frame, inside, carries⟩ := went
  rw [List.drop_take] at inside
  exact ⟨frame, List.mem_of_mem_take inside, carries⟩

/-- **What TCP's log has of a dial** whose SYN went. -/
theorem StandsWith.dial_on (stands : StandsWith o s n before m g r) (dialled : d ∈ g.dials)
    (went : SynOf s.medium g d time seq window) (few : (g.got.drop d.got).length ≤ k) :
    DialOn Memory before.sockets.tcp.host m.tcpLog d.nm d.toFlow.pair k seq window := by
  obtain ⟨past, later, split, quiet, syns⟩ := stands.syns d dialled
  obtain ⟨frame, inside, carries, rfl⟩ := went
  obtain ⟨⟨_, among, whole, sent, down, syn, rfl, offered⟩, -⟩ := syns _ inside seq carries
  have rel := stands.reached.tcp.1
  have heard := stands.heard d dialled
  rw [recordOf, stands.records.tcpLog] at heard
  rw [stands.records.tcpLog] at split
  rw [List.length_drop] at few
  rw [split] at rel
  refine ⟨?_, by omega, ?_⟩ <;> rw [split]
  · obtain ⟨ends, t, b, route, opened⟩ := quiet.opened
    refine ⟨ends, t, b, route, ?_⟩
    rw [TcpLayerTopJoin.project_append, toHostLog_append]
    exact List.mem_append_left _ opened
  · rcases TcpTop.dial_syn rel quiet among whole down syn with ⟨y, tx, more, entry, ev, header⟩ | over
    · exact .inr ⟨y, tx, more, entry, ev, header ▸ syn.syn, by simp [header], by rw [header, offered]⟩
    · obtain ⟨cs, c, log, -, reads, now, -, over⟩ := over
      have closed := TcpTop.NameClosed.of_reading rel reads now over
      exact .inl closed

/-- In a poll the frames that it took so far came for the dial too. -/
theorem InPoll.dial_on (here : InPoll before m k at_ next) (reached : PublicReached p before m)
    (on : DialOn Memory before.sockets.tcp.host m.tcpLog nm pair n seq window) :
    DialOn Memory at_.sockets.tcp.host next.tcpLog nm pair (n + k) seq window := by
  obtain ⟨seen, follows, few⟩ := here.follows
  rw [follows.tcpLog]
  exact on.step (.of_holders here.rows.holders) ((heard_le_frames reached here.reached follows _).trans few)

/-- **A frame of a dial's flow that a poll takes** brings TCP its segment. -/
theorem StandsWith.brought (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (ip : s.medium = .Ip) (dialled : d ∈ g.dials)
    (went : SynOf s.medium g d time seq window) (takes : TakesFrom step.addressing d) {frame : Slice U8}
    (fits : frame.val.length ≤ min g.limit.val s.mtu.val) (intact : Intact d.toFlow frame.val)
    (header : octet frame.val 32 = 0x50) (here : InPoll before m k at_ next)
    {stack : Stack p.R p.MB} {set : p.Sockets}
    (run : Stack.deliver_frame (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame = ok (stack, set)) :
    ∃ x, TcpTop.Brought Memory next.base.mtu at_.sockets.tcp.host set.tcp.host d.toFlow.pair x ∧
      x.bytes = segmentOf frame.val := by
  obtain ⟨_, inside, carries, -⟩ := went
  obtain ⟨away, single⟩ := stands.syns.to_host dialled inside carries intact.2.1
  obtain ⟨_, follows, -⟩ := here.follows
  refine intact_brought here.reached ?_ ?_ ?_ intact header away run
  · rw [here.reached.lower.medium, follows.base, ← stands.holds.medium, ip]
  · rw [here.limit, ← stands.settings.limit]
    exact fits.trans (Nat.min_le_left ..)
  · rw [here.nets, ← polled_context call finished, ← ran.shown.addressing_eq]
    exact intact_taken intact takes single

/-- **The first frame since a dial, the answer to its SYN.** -/
theorem StandsWith.answer_taken (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (ip : s.medium = .Ip) (dialled : d ∈ g.dials) (none_ : g.got.drop d.got = [])
    (went : SynOf s.medium g d time seq window) (takes : TakesFrom step.addressing d) {frame : Slice U8}
    (fits : frame.val.length ≤ min g.limit.val s.mtu.val) (answers : AnswersSyn d.toFlow seq theirs frame.val)
    (here : InPoll before m 0 at_ next) (synced : PublicSynced p at_ next) {stack : Stack p.R p.MB} {set : p.Sockets}
    (run : Stack.deliver_frame (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame = ok (stack, set)) :
    NameAnswered Memory set.tcp.host d.nm (2 ^ 32 + theirs) (2 ^ 32 + theirs + 1 + window) := by
  obtain ⟨intact, length, header, flags, rfl, acks⟩ := answers
  obtain ⟨x, brought, bytes⟩ := stands.brought finished ran ip dialled went takes fits intact header here run
  obtain ⟨flagsIs, seqIs, ackIs⟩ := header_segmentOf frame.val
  rw [flags] at flagsIs
  rw [acks, ofNat_next] at ackIs
  rw [← bytes] at flagsIs seqIs ackIs
  have answered := TcpTop.answer_arrives (tcp_synced here.reached synced)
    (here.dial_on stands.reached (stands.dial_on dialled went (none_ ▸ Nat.le_refl 0))) brought
    (by rw [bytes]; simp [length]) flagsIs ackIs
  rwa [seqIs, UInt32.toNat_ofNat_of_lt' (long_lt ..)] at answered

/-- Without a further frame it stays so. -/
theorem answered_on {a b : p.State} {irs edge : Nat} (reached : PublicReached p a m) (there : PublicReached p b next)
    (follows : m.Follows seen next)
    (quiet : (subLog (tcpNameId nm) (toHostLog (project (PublicObservation.tcpSteps seen)))).countP (Heard ·.ev) ≤ 0)
    (kept : NameKept Memory a.sockets.tcp.host b.sockets.tcp.host nm)
    (on : DialOn Memory a.sockets.tcp.host m.tcpLog nm pair 1 seq window)
    (answered : NameAnswered Memory a.sockets.tcp.host nm irs edge) :
    NameAnswered Memory b.sockets.tcp.host nm irs edge := by
  have rel := there.tcp.1
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
  exact NameAnswered.still (s := tcpAtMtu a.sockets.tcp.host m.base.mtu) (s' := tcpAtMtu b.sockets.tcp.host m.base.mtu)
    answered kept reached.tcp.1 rel ⟨on.opened, on.heard, on.syn⟩ (Nat.le_zero.mp quiet)

/-- So it is after a poll that ends without another frame. -/
theorem PollEnds.answered {irs edge : Nat} (ends : PollEnds at_ after) (reached : PublicReached p at_ next)
    (synced : PublicSynced p at_ next)
    (on : DialOn Memory at_.sockets.tcp.host next.tcpLog nm pair 1 seq window)
    (answered : NameAnswered Memory at_.sockets.tcp.host nm irs edge) :
    NameAnswered Memory after.sockets.tcp.host nm irs edge := by
  obtain ⟨_, _, follows, none_, -, there, _, moved⟩ := ends _ reached synced
  obtain ⟨numbered, -, counted⟩ := TcpTop.named_number (tcp_synced reached synced) on.named
  refine answered_on reached there follows ?_ (moved.name_kept numbered counted) on answered
  exact (heard_le_frames reached there follows _).trans (none_ ▸ Nat.le_refl 0)

end StackAccept
