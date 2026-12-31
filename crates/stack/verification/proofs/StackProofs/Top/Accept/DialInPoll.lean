import LayerLinkAcceptance.InUse.Unwraps
import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Accept.IntactArrives
import StackProofs.Top.Accept.PollFrames
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.TcpNamesKept
import StackProofs.Top.Accept.TcpReadable
import StackProofs.Effect.Sockets.Unblocked
import TcpLayer.Top.Calls.AnswerArrives
import TcpLayer.Top.Join.HoldersSteps

/-! # A dial while a poll takes its frames

`StandsWith.dial_on`: TCP's log has the OPEN of a dial and the SYN that went, and what came for it is no more than the
frames since. `StandsWith.brought`: a frame of the dial's flow brings TCP its segment. `StandsWith.answer_taken`: so
the first frame, the answer to the SYN, leaves the row of the dial as `NameAnswered` says, on Ethernet too
(`StandsWith.known_taken`), and what follows without a frame keeps it (`answered_on`, `PollEnds.answered`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open TcpTop (Heard DialOn NameAnswered NameKept)
open StackGlue StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before at_ after : p.State} {call : PublicCall p before after} {o : Offsets}
  {s : Settings} {n k : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g : Program} {r : Records}
  {step : Step} {d : Dial} {time : Int} {seq window theirs : Nat} {nm : fictionet_interface_streams.tcp.TcpName}
  {pair : TcpProtoSpec.Lookup.Pair AddressesRoutes.Address}

local notation "Memory" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The host that a poll routes for holds the addresses that the interface shows. -/
theorem InPoll.nets (here : InPoll before m seen k at_ next) :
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

/-- **What TCP's log has of a dial** whose SYN went, whatever came for it. -/
theorem StandsWith.dial_logged (stands : StandsWith o s n before m g r) (dialled : d ∈ g.dials)
    (went : SynOf s.medium g d time seq window) :
    DialOn Memory before.sockets.tcp.host m.tcpLog d.nm d.toFlow.pair
      ((subLog (tcpNameId d.nm) (toHostLog (project m.tcpLog))).countP (Heard ·.ev)) seq window := by
  obtain ⟨past, later, split, quiet, syns⟩ := stands.syns d dialled
  obtain ⟨frame, inside, carries, rfl⟩ := went
  obtain ⟨⟨_, among, whole, sent, down, syn, rfl, offered⟩, -⟩ := syns _ inside seq carries
  have rel := stands.reached.tcp.1
  rw [stands.records.tcpLog] at split
  rw [split] at rel
  refine ⟨?_, Nat.le_refl _, ?_⟩ <;> rw [split]
  · obtain ⟨ends, t, b, route, opened⟩ := quiet.opened
    refine ⟨ends, t, b, route, ?_⟩
    rw [TcpLayerTopJoin.project_append, toHostLog_append]
    exact List.mem_append_left _ opened
  · rcases TcpTop.dial_syn rel quiet among whole down syn with ⟨y, tx, more, entry, ev, header⟩ | over
    · exact .inr ⟨y, tx, more, entry, ev, header ▸ syn.syn, by simp [header], by rw [header, offered]⟩
    · obtain ⟨cs, c, log, -, reads, now, -, over⟩ := over
      have closed := TcpTop.NameClosed.of_reading rel reads now over
      exact .inl closed

/-- What came for it is no more than the frames since, when nothing came inside the host. -/
theorem StandsWith.dial_on (stands : StandsWith o s n before m g r) (dialled : d ∈ g.dials)
    (went : SynOf s.medium g d time seq window) (few : (g.got.drop d.got).length ≤ k)
    (outside : Outside s r d) : DialOn Memory before.sockets.tcp.host m.tcpLog d.nm d.toFlow.pair k seq window :=
  { stands.dial_logged dialled went with
    heard := by
      have heard := stands.heard d dialled outside
      rw [recordOf, stands.records.tcpLog] at heard
      rw [List.length_drop] at few
      omega }

/-- An active OPEN stays on TCP's log. -/
theorem _root_.TcpTop.DialOn.opened_after {host} (on : DialOn Memory host m.tcpLog nm pair n seq window)
    (follows : m.Follows seen next) : ∃ ends t b route, .conn (tcpNameId nm)
      ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
        .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈ toHostLog (project next.tcpLog) := by
  obtain ⟨ends, t, b, route, opened⟩ := on.opened
  refine ⟨ends, t, b, route, ?_⟩
  rw [follows.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append]
  exact List.mem_append_left _ opened

/-- In a poll the frames that it took so far came for the dial too, when nothing came for it inside the host. -/
theorem InPoll.dial_on (here : InPoll before m seen k at_ next) (reached : PublicReached p before m)
    (on : DialOn Memory before.sockets.tcp.host m.tcpLog nm pair n seq window)
    (apart : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) pair) :
    DialOn Memory at_.sockets.tcp.host next.tcpLog nm pair (n + k) seq window := by
  obtain ⟨_, among, follows, few⟩ := here.follows
  obtain ⟨_, _, _, _, opened⟩ := on.opened_after follows
  have heard := heard_le_frames reached here.reached follows opened fun inside => apart (inside.mono among.subset)
  rw [follows.tcpLog]
  exact on.step (.of_holders here.rows.holders) (heard.trans few)

/-- TCP as a segment in a poll finds it in the sockets `told`: that of `set`, or that told that it may try again. Its log is
the same and it keeps its rows. -/
structure Found (next : PublicModel p) (set told : p.Sockets) : Prop where
  rel : TcpTop.TcpRel Memory p.storage.tcpLayer next.base.tcpCfg next.base.tcpKey next.base.cookieKey next.base.mtu
    told.tcp.host next.tcpLog next.tcpEvents
  rows : TcpLayerTopJoin.RunsKept Memory set.tcp.host told.tcp.host

/-- So a frame's segment finds it. -/
theorem InPoll.found (here : InPoll before m seen k at_ next) (synced : PublicSynced p at_ next) {frame : Slice U8}
    {told : p.Sockets} (first : FrameTold (socketUpper p.tcp p.udp) at_.ifaceState.stack frame at_.sockets told) :
    Found next at_.sockets told := by
  have rel := tcp_synced here.reached synced
  refine first.keeps ⟨rel, .refl _⟩ fun heard => ?_
  obtain ⟨_, _, ran, -, rfl⟩ := StackEffect.socket_unblocked_ran heard
  obtain ⟨_, again, after⟩ := (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (memoryOf := fun _ => none)).unblocked rel
  obtain rfl := Library.ok_inj (again.symm.trans ran)
  exact ⟨after, .of_unblocked p.storage.tcpLayer ran⟩

theorem Found.dial_on {set told : p.Sockets} (found : Found next set told)
    (on : DialOn Memory set.tcp.host next.tcpLog nm pair n seq window) :
    DialOn Memory told.tcp.host next.tcpLog nm pair n seq window := by
  simpa using on.step (es := []) (k := 0) (.of_holders found.rows.holders) (by simp [project, toHostLog, subLog])

/-- On bare IP Link hands up a packet in a poll that is no longer than the limits. -/
theorem StandsWith.hands_bare (stands : StandsWith o s n before m g r) (ip : s.medium = .Ip) {frame : Slice U8}
    (fits : frame.val.length ≤ min g.limit.val s.mtu.val) (first : octet frame.val 0 = 0x45)
    (here : InPoll before m seen k at_ next) : LinkHands at_.ifaceState.stack frame frame := by
  obtain ⟨_, -, follows, -⟩ := here.follows
  refine link_hands_plain ?_ ?_ first
  · rw [here.reached.lower.medium, follows.base, ← stands.holds.medium, ip]
  · rw [here.limit, ← stands.settings.limit]
    exact fits.trans (Nat.min_le_left ..)

/-- On Ethernet it hands up the packet of a whole IPv4 frame to the station. -/
private theorem StandsWith.hands_ethernet (stands : StandsWith o s n before m g r) (ethernet : s.medium = .Ethernet)
    {frame : Slice U8} (fits : frame.length ≤ g.limit.val) (length : frame.length = 60) (typed : word frame.val 12 = 0x0800)
    (own : frame.val.take 6 = before.ifaceState.stack.link.address.val) (here : InPoll before m seen k at_ next) :
    ∃ packet, packet.val = frame.val.drop 14 ∧ LinkHands at_.ifaceState.stack frame packet := by
  obtain ⟨_, -, follows, -⟩ := here.follows
  have medium : m.base.medium = .Ethernet := stands.holds.medium ▸ ethernet
  have native := here.reached.lower.medium.trans (follows.base ▸ medium)
  obtain ⟨_, packet, -, is, up⟩ := LinkInUse.arrive_ethernet_four (now := at_.ifaceState.stack.last_now)
    (frame := { bytes := frame }) native (by rw [here.limit, ← stands.settings.limit]; exact fits)
    ((here.reached.station_at native).2 ▸ (LinkLayerForm.linkAddress ..).individual) length.ge (by simp [length])
    (by rw [own, here.station medium]) (pair_of_word (a := 0x08#u8) (b := 0x00#u8)
      (typed.trans (by simp)) (by change 13 < frame.length; omega))
  exact ⟨packet, is, _, up⟩

/-- **A frame of a dial's flow that a poll takes** brings TCP its segment, when Link hands up its packet. -/
theorem StandsWith.brought (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (dialled : d ∈ g.dials) (went : SynOf s.medium g d time seq window)
    (takes : TakesFrom step.addressing d) {frame packet : Slice U8} (up : LinkHands at_.ifaceState.stack frame packet)
    {whole : List U8} (cut : whole <+: packet.val) (intact : Intact d.toFlow whole) (header : octet whole 32 = 0x50)
    (here : InPoll before m seen k at_ next) (synced : PublicSynced p at_ next) {stack : stackOn! p.link p.ip} {set : p.Sockets}
    (run : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame
      = ok (stack, set)) :
    ∃ told x, Found next at_.sockets told ∧
      TcpTop.Brought Memory next.base.mtu told.tcp.host set.tcp.host d.toFlow.pair x ∧ x.bytes = segmentOf whole := by
  obtain ⟨_, inside, carries, -⟩ := went
  obtain ⟨away, single⟩ := stands.syns.to_host dialled inside carries intact.2.1
  obtain ⟨told, first⟩ := FrameTold.of_run run
  refine ⟨told, (intact_brought here.reached up cut ?_ intact header away first run).imp fun _ there =>
    ⟨here.found synced first, there⟩⟩
  rw [here.nets, ← polled_context call finished, ← ran.shown.addressing_eq]
  exact intact_taken intact takes single

/-- The answer to the SYN of a dial, as TCP gets it. -/
theorem StandsWith.answer_brought (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (dialled : d ∈ g.dials)
    (went : SynOf s.medium g d time seq window) (takes : TakesFrom step.addressing d) {frame packet : Slice U8}
    (up : LinkHands at_.ifaceState.stack frame packet) {whole : List U8} (cut : whole <+: packet.val)
    (answers : AnswersSyn d.toFlow seq theirs whole) (here : InPoll before m seen k at_ next) (synced : PublicSynced p at_ next)
    {stack : stackOn! p.link p.ip} {set : p.Sockets}
    (run : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame
      = ok (stack, set)) :
    ∃ told x, Found next at_.sockets told ∧
      TcpTop.Brought Memory next.base.mtu told.tcp.host set.tcp.host d.toFlow.pair x ∧ x.bytes = segmentOf whole ∧
      (TcpProtoSpec.parseHeader x.bytes).flags = .ofNat 18 ∧ (TcpProtoSpec.parseHeader x.bytes).ack = UInt32.ofNat seq + 1 := by
  obtain ⟨intact, -, header, flags, -, acks⟩ := answers
  obtain ⟨told, x, found, brought, bytes⟩ := stands.brought finished ran dialled went takes up cut intact header here synced run
  obtain ⟨flagsIs, -, ackIs, -⟩ := header_segmentOf whole
  rw [flags] at flagsIs
  rw [acks, ofNat_next] at ackIs
  exact ⟨told, x, found, brought, bytes, bytes ▸ flagsIs, bytes ▸ ackIs⟩

/-- **The first frame since a dial, the answer to its SYN.** -/
theorem StandsWith.answer_taken (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (dialled : d ∈ g.dials) (none_ : g.got.drop d.got = []) (outside : Outside s r d)
    (apart : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) d.toFlow.pair)
    (went : SynOf s.medium g d time seq window) (takes : TakesFrom step.addressing d) {frame packet : Slice U8}
    (up : LinkHands at_.ifaceState.stack frame packet) {whole : List U8} (cut : whole <+: packet.val)
    (answers : AnswersSyn d.toFlow seq theirs whole) (here : InPoll before m seen 0 at_ next) (synced : PublicSynced p at_ next)
    {stack : stackOn! p.link p.ip} {set : p.Sockets}
    (run : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame
      = ok (stack, set)) :
    NameAnswered Memory set.tcp.host d.nm (2 ^ 32 + theirs) (2 ^ 32 + theirs + 1 + window) (word whole 34) := by
  obtain ⟨_, x, found, brought, bytes, flags, acks⟩ :=
    stands.answer_brought finished ran dialled went takes up cut answers here synced run
  obtain ⟨-, length, -, -, rfl, -⟩ := answers
  obtain ⟨-, seqIs, -, windowIs⟩ := header_segmentOf whole
  rw [← bytes] at seqIs windowIs
  have answered := TcpTop.answer_arrives found.rel
    (found.dial_on (here.dial_on stands.reached (stands.dial_on dialled went (none_ ▸ Nat.le_refl 0) outside) apart)) brought
    (by rw [bytes]; simp [length]) flags acks
  rwa [seqIs, UInt32.toNat_ofNat_of_lt' (long_lt ..), windowIs, UInt16.toNat_ofNat_of_lt' (word_lt ..)] at answered

/-- The frame of an answer that the program knows of: Link hands up the packet of the peer's answer to a SYN that went. -/
theorem StandsWith.known_came (stands : StandsWith o s n before m g r) (came : AnswerCame s g step d) {frame : Slice U8}
    (read : step.read = [frame.val]) (here : InPoll before m seen k at_ next) :
    ∃ time seq window theirs, SynOf s.medium g d time seq window ∧ TakesFrom step.addressing d ∧
      ∃ (packet : Slice U8) (whole : List U8), LinkHands at_.ifaceState.stack frame packet ∧ whole <+: packet.val ∧
        AnswersSyn d.toFlow seq theirs whole ∧
        word whole 34 = word (segmentIn false (packetIn s.medium frame.val)) 14 := by
  obtain ⟨holds, -, other, one, -, -, -, syn, inside, seq, theirs, _, carries, is, length, fits, wire, answers⟩ := came
  cases read.symm.trans is
  have moved := (List.drop_sublist_drop_left _ (Nat.le_max_right ..)).subset inside
  have first : octet (packetIn s.medium frame.val) 0 = 0x45 := by
    simpa [octet, List.getElem?_take] using answers.1.2.2.1
  obtain ⟨packet, same, up⟩ : ∃ packet, packet.val = packetIn s.medium frame.val ∧
      LinkHands at_.ifaceState.stack frame packet := by
    cases medium : s.medium with
    | Ip => rw [medium] at fits first; exact ⟨frame, rfl, stands.hands_bare medium (by simpa [linkHeader] using fits) first here⟩
    | Ethernet =>
      obtain ⟨typed, to_, -⟩ := wire medium
      rw [medium] at length
      exact stands.hands_ethernet medium (fits.trans (Nat.min_le_left ..)) length typed
        (to_.trans (stands.from_ medium syn moved _ _ carries)) here
  refine ⟨syn.1, seq, _, theirs, ⟨syn.2, (List.drop_sublist_drop_left _ (Nat.le_max_left ..)).subset inside, carries, rfl⟩,
    ⟨holds, other, one⟩, packet, _, up, by rw [same]; exact List.take_prefix .., answers, ?_⟩
  rw [show segmentIn false (packetIn s.medium frame.val) = (packetIn s.medium frame.val).drop 20 by simp [segmentIn, first]]
  simp [word, octet]

/-- **The answer that the program knows of**, when the poll takes its frame. -/
theorem StandsWith.known_taken (stands : StandsWith o s n before m g r) (finished : FinishesPoll (shownBy call))
    (ran : RunStepOf call step) (dialled : d ∈ g.dials) (came : AnswerCame s g step d) (outside : Outside s r d)
    (apart : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) d.toFlow.pair) {frame : Slice U8}
    (read : step.read = [frame.val]) (here : InPoll before m seen 0 at_ next) (synced : PublicSynced p at_ next)
    {stack : stackOn! p.link p.ip} {set : p.Sockets}
    (run : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame
      = ok (stack, set)) :
    ∃ at_ seq window irs edge, SynOf s.medium g d at_ seq window ∧
      NameAnswered Memory set.tcp.host d.nm irs edge (word (segmentIn false (packetIn s.medium frame.val)) 14) := by
  obtain ⟨_, _, _, _, went, takes, _, _, up, cut, answers, offers⟩ := stands.known_came came read here
  exact ⟨_, _, _, _, _, went,
    offers ▸ stands.answer_taken finished ran dialled came.2.2.2.2.2.2.1 outside apart went takes up cut answers here synced run⟩

/-- Without a further frame it stays so. -/
theorem answered_on {a b : p.State} {irs edge offered : Nat} (reached : PublicReached p a m) (there : PublicReached p b next)
    (follows : m.Follows seen next)
    (quiet : (subLog (tcpNameId nm) (toHostLog (project (PublicObservation.tcpSteps seen)))).countP (Heard ·.ev) ≤ 0)
    (kept : NameKept Memory a.sockets.tcp.host b.sockets.tcp.host nm)
    (on : DialOn Memory a.sockets.tcp.host m.tcpLog nm pair 1 seq window)
    (answered : NameAnswered Memory a.sockets.tcp.host nm irs edge offered) :
    NameAnswered Memory b.sockets.tcp.host nm irs edge offered := by
  have rel := there.tcp.1
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel
  exact NameAnswered.still (s := tcpAtMtu a.sockets.tcp.host m.base.mtu) (s' := tcpAtMtu b.sockets.tcp.host m.base.mtu)
    answered kept reached.tcp.1 rel ⟨on.opened, on.heard, on.syn⟩ (Nat.le_zero.mp quiet)

/-- So it is after a poll that ends without another frame. -/
theorem PollEnds.answered {last : PublicModel p} {irs edge offered : Nat} (ends : PollEnds seen at_ after next last)
    (here : InPoll before m seen k at_ next) (synced : PublicSynced p at_ next) (there : PublicReached p after last)
    (apart : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) pair)
    (on : DialOn Memory at_.sockets.tcp.host next.tcpLog nm pair 1 seq window)
    (answered : NameAnswered Memory at_.sockets.tcp.host nm irs edge offered) :
    NameAnswered Memory after.sockets.tcp.host nm irs edge offered := by
  obtain ⟨_, -, first, -⟩ := here.follows
  obtain ⟨_, among, follows, none_⟩ := ends.rest
  obtain ⟨numbered, -, counted⟩ := TcpTop.named_number (tcp_synced here.reached synced) on.named
  obtain ⟨_, _, _, _, opened⟩ := on.opened_after follows
  refine answered_on here.reached there follows ?_ (ends.moved.name_kept numbered counted) on answered
  exact (heard_le_frames here.reached there follows opened fun inside => apart ((first.base ▸ inside).mono among.subset)).trans
    (none_ ▸ Nat.le_refl 0)

end StackAccept
