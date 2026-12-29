import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import StackProofs.Top.Glue.PollReturnsWhole
import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleRuns

/-! # A device with a peer, for the wrong stacks

`peer` is a device that takes every frame. Once, to the first frame for which `answer` says
something, it gives back what `answer` says. The networks here have the sockets of the constructed
loopback run and this device, on bare IP or on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

noncomputable section

/-- The frames on their way to the stack, whether the peer has answered, and the frame in the room
that was lent. -/
structure PeerState where
  queue : List (Slice U8)
  answered : Bool
  pending : Option (Slice U8)

def blank (len : Usize) : Slice U8 := Slice.from (List.replicate len.val 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem blank_length (len : Usize) : (blank len).length = len.val := by simp [blank, Slice.length]

theorem blank_len (len : Usize) : (blank len).len = len := UScalar.eq_of_val_eq (blank_length len)

/-- The peer took `frame`. -/
def PeerState.took (answer : List U8 → List (Slice U8)) (s : PeerState) (frame : List U8) : PeerState :=
  if s.answered = true ∨ answer frame = [] then { s with pending := none }
  else { queue := s.queue ++ answer frame, answered := true, pending := none }

def peer (caps : device.DeviceCapabilities) (answer : List U8 → List (Slice U8)) : device.Device PeerState where
  capabilities := fun _ => ok caps
  receive := fun s _ => ok (s.queue.head?, s)
  release := fun s => ok { s with queue := s.queue.tail }
  transmit := fun s _ len => ok (some (blank len), fun frame => { s with pending := frame })
  send := fun s => match s.pending with
    | none => ok s
    | some frame => ok (s.took answer frame.val)

variable {caps : device.DeviceCapabilities} {answer : List U8 → List (Slice U8)}

theorem peer_receives : DeviceReceives (peer caps answer) (fun _ => True) (·.queue.length) where
  receive := by
    intro dev _ _
    refine ⟨_, _, rfl, fun _ => trivial, fun some_ => ⟨_, rfl, trivial, ?_⟩⟩
    cases queue : dev.queue with
    | nil => rw [queue] at some_; exact (some_ rfl).elim
    | cons _ rest => simp

theorem peer_sends (most : Nat) : DeviceSends (peer caps answer) (fun _ => True) most where
  transmit := fun _ _ _ _ => ⟨_, _, rfl, fun _ => trivial, fun _ _ _ _ _ => ⟨_, rfl, trivial⟩⟩

/-- What a poll reads is what was on its way. -/
theorem peer_read {now : time.Instant} {dev after : PeerState} {read : List (List U8)}
    (run : Receives (peer caps answer) now dev read after) :
    read = dev.queue.map (·.val) ∧ after = { dev with queue := [] } := by
  induction run with
  | none asked =>
    rename_i dev after
    obtain ⟨none_, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    have empty : dev.queue = [] := List.head?_eq_none_iff.mp none_
    exact ⟨by rw [empty]; rfl, by cases dev; cases empty; rfl⟩
  | frame asked released _ ih =>
    rename_i dev lent freed after frame more
    obtain ⟨some_, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    obtain rfl := Result.ok_injective released
    obtain ⟨rest, queue⟩ := List.head?_eq_some_iff.mp some_
    obtain ⟨rfl, rfl⟩ := ih
    exact ⟨by rw [queue]; rfl, rfl⟩

/-- The peer after it took the frames, in order. -/
def PeerState.tookAll (answer : List U8 → List (Slice U8)) (s : PeerState) (frames : List (List U8)) : PeerState :=
  frames.foldl (PeerState.took answer) s

/-- It refuses nothing, and gets each frame as it was sent. -/
theorem peer_wrote {now : time.Instant} {dev after : PeerState} {refused : List Nat} {wrote : List (List U8)}
    (run : Sends (peer caps answer) now dev refused wrote after) :
    refused = [] ∧ after = dev.tookAll answer wrote := by
  induction run with
  | nothing => exact ⟨rfl, rfl⟩
  | refused asked less _ _ =>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective asked)
    have short := less _ rfl
    rw [blank_len] at short
    exact absurd short (by scalar_tac)
  | sent asked _ _ filled gave _ ih =>
    obtain ⟨lent, rfl⟩ := Prod.mk.inj (Result.ok_injective asked)
    obtain rfl := Option.some.inj lent
    obtain rfl := Result.ok_injective gave
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq (blank_length _)), List.append_nil] at filled
    obtain ⟨rfl, rfl⟩ := ih
    refine ⟨rfl, ?_⟩
    simp only [PeerState.tookAll, List.foldl_cons]
    rw [filled]
    rfl

/-- Once it answered, it says no more. -/
theorem tookAll_answered (s : PeerState) (done : s.answered = true) (frames : List (List U8)) :
    (s.tookAll answer frames).queue = s.queue := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame _ ih =>
    have same : s.took answer frame = { s with pending := none } := by simp [PeerState.took, done]
    rw [PeerState.tookAll, List.foldl_cons, same]
    exact ih { s with pending := none } done

/-- It answers the first frame it has an answer for. -/
theorem tookAll_first (s : PeerState) (fresh : s.answered = false) (frames : List (List U8))
    (some_ : ∃ f ∈ frames, answer f ≠ []) :
    ∃ f ∈ frames, answer f ≠ [] ∧ (s.tookAll answer frames).queue = s.queue ++ answer f := by
  induction frames generalizing s with
  | nil => obtain ⟨_, no, _⟩ := some_; cases no
  | cons frame rest ih =>
    rw [PeerState.tookAll, List.foldl_cons]
    by_cases none_ : answer frame = []
    · have same : s.took answer frame = { s with pending := none } := by simp [PeerState.took, none_]
      obtain ⟨f, mem, has⟩ := some_
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd none_ has
      · obtain ⟨f, mem, has, queue⟩ := ih { s with pending := none } fresh ⟨f, mem, has⟩
        rw [same]
        exact ⟨f, List.mem_cons_of_mem _ mem, has, queue⟩
    · have same : s.took answer frame = ⟨s.queue ++ answer frame, true, none⟩ := by simp [PeerState.took, none_, fresh]
      rw [same]
      exact ⟨frame, List.mem_cons_self, none_, tookAll_answered _ rfl rest⟩

theorem tookAll_silent (s : PeerState) (idle : s.pending = none) (frames : List (List U8)) :
    s.tookAll (fun _ => []) frames = s := by
  induction frames with
  | nil => rfl
  | cons _ _ ih =>
    have same : s.took (fun _ => []) ‹_› = s := by cases s; cases idle; simp [PeerState.took]
    rw [PeerState.tookAll, List.foldl_cons, same]
    exact ih

/-! ## Networks -/

/-- A network of the crate's own memories on a device. -/
abbrev OnNet {D : Type} (driver : device.Device D) : PublicProfile := .owned .owned driver .Off

abbrev PeerNet (caps : device.DeviceCapabilities) (answer : List U8 → List (Slice U8)) : PublicProfile := OnNet (peer caps answer)

/-- A device of bare IP, and one of Ethernet, both of 1500 octets of IP. -/
abbrev bareIp : device.DeviceCapabilities := ⟨.Ip, 1500#usize, false⟩
abbrev ethernet : device.DeviceCapabilities := ⟨.Ethernet, 1514#usize, false⟩

abbrev atNet {D : Type} {driver : device.Device D} (i : (OnNet driver).Iface) (dev : D) (ss : Net.Sockets) : (OnNet driver).State :=
  ⟨i, dev, ss⟩

/-- A start of the loopback run is one on another device, with that device's interface, which takes
frames of 1514 octets. -/
def onNet {arenas : _root_.Link.Calls.LinkMemory.owned.Arenas} {D : Type} {driver : device.Device D} {i : Net.Iface}
    {ss : Net.Sockets} (start : PublicNetStart Net (rest i ss)) (dev : D)
    (address : Option (Std.Array U8 6#usize)) {fresh : (OnNet driver).Iface}
    (made : iface.InterfaceOf.new _root_.Link.Calls.LinkMemory.owned.mem IpMemory.owned.mem driver arenas StackEffect.sampleIp address start.linkSources start.ports start.ipv4Ids 1500#usize dev start.now =
      ok (some fresh, dev)) : PublicNetStart (OnNet driver) (atNet (withReceiveLimit fresh 1514#usize) dev ss) where
  address := address
  linkArenas := arenas
  ipArenas := StackEffect.sampleIp
  linkSources := start.linkSources
  ports := start.ports
  ipv4Ids := start.ipv4Ids
  packetBytes := 1500#usize
  device := dev
  now := start.now
  fresh := fresh
  receiveLimit := 1514#usize
  id := start.id
  tcpCfg := start.tcpCfg
  tcpArenas := start.tcpArenas
  tcpKey := start.tcpKey
  cookieKey := start.cookieKey
  tcpFresh := start.tcpFresh
  tcpHost := start.tcpHost
  tcpEntries := start.tcpEntries
  udpCfg := start.udpCfg
  udpHost := start.udpHost
  udpArenas := start.udpArenas
  udp := start.udp
  udpEntries := start.udpEntries
  caps := start.caps
  ifaceNew := made
  waiting := StackEffect.sampleIp_waiting
  limited := interface_set_receive_limit _ _
  tcpNew := start.tcpNew
  installed := start.installed
  udpNew := start.udpNew
  socketsNew := start.socketsNew

/-- A poll returns on this device, after any calls. -/
theorem peer_poll_returns {initial final : (PeerNet caps answer).State} (start : PublicNetStart _ initial)
    (calls : PublicTrace _ initial final) (timestamp : time.Instant) :
    (PublicAsk.poll timestamp : PublicAsk (PeerNet caps answer)).Returns final :=
  public_net_calls_return start calls _
    ⟨addressesSet_owned _ _ .Off, _, _, peer_receives, peer_sends _, trivial⟩

end

end StackAccept
