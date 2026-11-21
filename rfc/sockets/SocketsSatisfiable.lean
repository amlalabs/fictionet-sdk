import SocketsSpec

/-!
# The socket spec can be met

Three runs from the start, each allowed by `Step` and each ending in a state
with nothing owed (`Finished`): a passive open that is accepted, carries a
report and closes; an active open with STATUS, room to write and an ABORT;
a UDP port that is bound, takes a datagram, answers a send and closes. Each
run shows the rules it uses can all be met together, and that a log the
user's calls start can be finished.
-/

namespace Sockets.Examples

open ByteStream

/-- Small types: names, slots, endpoints, peers, buffers and receive ports
are numbers; STATUS answers nothing more than that it answered. -/
abbrev T : Types where
  Name := Nat
  Endpoint := Nat
  Peer := Nat
  Buffer := Nat
  Slot := Nat
  Info := Unit
  Params := Unit
  Report := Nat
  Error := Nat
  UdpBind := Nat
  UdpCall := Nat
  UdpResult := Nat
  UdpPort := Nat
  decName := inferInstanceAs (DecidableEq Nat)
  decSlot := inferInstanceAs (DecidableEq Nat)
  decUdpPort := inferInstanceAs (DecidableEq Nat)

/-- UDP's results here: 0 binds receive port 5, 1 is a datagram for it, 2
answers a send, 3 answers a close. -/
def kind : Nat → UdpKind T
  | 0 => .bound (5 : Nat)
  | 1 => .forPort (5 : Nat)
  | 2 => .answer
  | 3 => .closed
  | _ => .other

/-- Room for two TCP records and one UDP port; endpoint 0 names no remote
socket. -/
def cfg : Config T where
  records := 2
  udpPorts := 1
  remoteSpecified := fun (e : Nat) => e != 0
  udpKind := kind

/-- A passive open: bind with backlog one, TCP names the record's slot and
opens it, the user
accepts it, TCP reports two octets ready to read, which goes up when
stepped, and
TCP closes it and hands back its buffers. -/
def passiveLog : List (Ev T) :=
  [] ++
    [.call (.bind (0 : Nat) 1 (10 : Nat) (11 : Nat)) [.bound (100 : Nat)]
      [.tcp (.listen (0 : Nat) (10 : Nat) (11 : Nat))]] ++
    [.below (.tcp (.named (0 : Nat))) [] []] ++
    [.below (.tcp (.opened (0 : Nat) (7 : Nat))) [.newConnection (100 : Nat) (7 : Nat)] []] ++
    [.call (.accept (100 : Nat)) [.accepted (100 : Nat) (101 : Nat) (7 : Nat)] []] ++
    [.below (.tcp (.stream (0 : Nat) (.readable 2))) [] []] ++
    [.deliver (0 : Nat) (.stream (101 : Nat) (.readable 2))] ++
    [.below (.tcp (.closed (0 : Nat) (10 : Nat) (11 : Nat))) [] []] ++
    [.deliver (0 : Nat) (.closed (101 : Nat) (10 : Nat) (11 : Nat))]

theorem passive_finished : Finished cfg passiveLog := by
  refine ⟨_, .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil
    (Step.bindOk (by decide) (by decide) (by simp [State.Room, cfg, State.init])))
    (Step.namedListen rfl rfl (by decide)))
    (Step.openedWaiting rfl rfl rfl))
    (Step.acceptNow rfl rfl rfl (by decide)))
    (Step.tcpEvent rfl))
    (Step.deliverEvent rfl))
    (Step.tcpClosed rfl))
    (Step.deliverClosed rfl), ?_⟩
  intro s c w held h
  by_cases hs : s = (1 : Nat) <;> simp_all [State.freeSlot, upd, State.init, State.give]

/-- An active open: refused once for naming no remote socket, then given to
TCP, which names its slot, and the user has its name; it opens;
STATUS is asked and answered; TCP reports room to write, which goes up when
stepped; the user aborts, a later CLOSE is refused, and TCP closes it. -/
def activeLog : List (Ev T) :=
  [] ++
    [.call (.open (0 : Nat) (1 : Nat) (2 : Nat))
      [.refused (.open (0 : Nat) (1 : Nat) (2 : Nat)) .remoteSocketUnspecified] []] ++
    [.call (.open (9 : Nat) (1 : Nat) (2 : Nat)) []
      [.tcp (.open (9 : Nat) (1 : Nat) (2 : Nat))]] ++
    [.below (.tcp (.named (1 : Nat))) [.opening (200 : Nat)] []] ++
    [.below (.tcp (.opened (1 : Nat) (3 : Nat))) [] []] ++
    [.deliver (1 : Nat) (.opened (200 : Nat) (3 : Nat))] ++
    [.call (.status (200 : Nat)) [] [.tcp (.status (1 : Nat))]] ++
    [.below (.tcp (.status (1 : Nat) ())) [.status (200 : Nat) ()] []] ++
    [.below (.tcp (.writable (1 : Nat) 64)) [] []] ++
    [.deliver (1 : Nat) (.writable (200 : Nat) 64)] ++
    [.call (.stream (200 : Nat) .abort) [] [.tcp (.stream (1 : Nat) .abort)]] ++
    [.call (.stream (200 : Nat) .close)
      [.refused (.stream (200 : Nat) .close) .connectionDoesNotExist] []] ++
    [.below (.tcp (.closed (1 : Nat) (1 : Nat) (2 : Nat))) [] []] ++
    [.deliver (1 : Nat) (.closed (200 : Nat) (1 : Nat) (2 : Nat))]

theorem active_finished : Finished cfg activeLog := by
  refine ⟨_, .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc
    (.snoc (.snoc .nil
    (Step.openUnspecified rfl))
    (Step.openOk rfl (by simp [State.Room, cfg, State.init])))
    (Step.namedOpen rfl (by decide) (by decide)))
    (Step.tcpOpened rfl))
    (Step.deliverOpened rfl))
    (Step.statusOk ⟨rfl, rfl⟩ (by simp)))
    (Step.statusAnswer rfl))
    (Step.tcpWritable rfl))
    (Step.deliverWritable rfl))
    (Step.streamOk ⟨rfl, rfl⟩ rfl))
    (Step.streamGone ?gone))
    (Step.tcpClosed rfl))
    (Step.deliverClosed rfl), ?_⟩
  case gone =>
    rintro ⟨s, w, held, ⟨hc, hr⟩, hw⟩
    simp only [upd] at hc hr
    simp at hc
    subst hc
    simp at hr
    exact hw hr.1.symm
  intro s c w held h
  by_cases hs : s = (1 : Nat) <;> simp_all [State.freeSlot, upd, State.init, State.give]

/-- A UDP port: bound, UDP binds receive port 5, a datagram for it goes up,
a send is answered, the port is closed and UDP answers the close. -/
def udpLog : List (Ev T) :=
  [] ++
    [.call (.udpBind (53 : Nat)) [.udpBound (300 : Nat)] [.udpBind (53 : Nat)]] ++
    [.below (.udp (0 : Nat)) [.udp (300 : Nat) (0 : Nat)] []] ++
    [.below (.udp (1 : Nat)) [.udp (300 : Nat) (1 : Nat)] []] ++
    [.call (.udp (300 : Nat) (8 : Nat)) [] [.udpCall (8 : Nat)]] ++
    [.below (.udp (2 : Nat)) [.udp (300 : Nat) (2 : Nat)] []] ++
    [.call (.udpClose (300 : Nat)) [] [.udpClose (5 : Nat)]] ++
    [.below (.udp (3 : Nat)) [.udpClosed (300 : Nat)] []]

theorem udp_finished : Finished cfg udpLog := by
  refine ⟨_, .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil
    (Step.udpBindOk (by decide) (by decide)))
    (Step.udpBound rfl rfl rfl))
    (Step.udpForPort rfl rfl))
    (Step.udpOk ⟨_, rfl⟩))
    (Step.udpAnswer rfl rfl))
    (Step.udpCloseBound rfl))
    (Step.udpClosedAnswer rfl rfl rfl), ?_⟩
  intro s c w held h
  simp [State.dropPort, State.give, State.init] at h

end Sockets.Examples
