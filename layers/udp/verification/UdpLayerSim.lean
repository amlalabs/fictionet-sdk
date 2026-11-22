import UdpQueue
import UdpLayerCalls
import RfcFormUdp
import LayerRfc

/-! # The UDP layer's state read as `rfc/udp`'s host

The pieces of the top theorem's relation (`Calls.MeetsRfc` against
`Udp.Host.form`), stated over the reading's own state (`Udp.Host.Run`: the
host's receive ports, the datagrams held for them, and the sends taken and not
yet given to IP).

* The layer's items read as `rfc/udp`'s: `callOf` (the application's calls,
  each receive port named by the handle the layer gave for it), `answerUp`
  (each answer as the result `rfc/udp` gives), `portOfSock` (the receive port a
  bound socket is), `heldOf` (a received datagram copied out), `heldOfEntry` (a
  received datagram in a receive queue), `SendOf` (a queued send as the send
  the application asked for).
* `Sim`: the layer's state stands for the reading's: each bound socket is one
  receive port, no two overlapping, and no other receive port exists; each
  receive queue holds, oldest first, the datagrams `rfc/udp` holds for its
  port (an unbound socket holds none); the send queues together hold the sends
  taken (`Run.sending`), each entry standing for one send; each handle names
  the receive port of its socket, or none.
* `bind_sim`: a bind the layer admits (a socket is free) is `rfc/udp`'s bind
  rule, and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-! ## The layer's items -/

/-- The ICMP message type of the errors IP hands up. -/
abbrev Msg := fictionet_interface_datagrams.IcmpMessage
/-- What IP hands UDP. -/
abbrev Bl := fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
  (fictionet_interface_datagrams.TransportError (Slice U8) Msg)
/-- What UDP hands up at an arrival. -/
abbrev Ab := fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) Msg
/-- UDP's refusal of an arrival: Port Unreachable. -/
abbrev Rf := fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8))
/-- A refusal from above. -/
abbrev Ur := fictionet_interface_datagrams_with_ports.RecvError
/-- What UDP asks of IP. -/
abbrev Rd := fictionet_interface_datagrams.IpSend Unit Unit
/-- A call of the API, with the buffer a receive copies into. -/
abbrev Qy := fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8
/-- The answer to a call, with the buffer after it. -/
abbrev An := Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg) × Slice U8
/-- What UDP hands up. -/
abbrev Up' := Told Ab An

/-! ## Reading the items as `rfc/udp`'s -/

/-- The receive port no socket is: port zero, which no socket is bound to. -/
def nullPort : Udp.Host.ReceivePort := ⟨none, 0, none⟩

/-- The receive port a record of the shared interface names. -/
def portOfRec (p : fictionet_interface_datagrams_with_ports.ReceivePort) : Udp.Host.ReceivePort :=
  ⟨p.address.map toAddress, p.port.val, remoteOf p.remote⟩

/-- The receive port a socket is. -/
def portOfSock {M P : Type} (s : Socket M P) : Udp.Host.ReceivePort :=
  ⟨s.address.map toAddress, s.port.val, remoteOf s.remote⟩

/-- The receive port a handle names, read off what was handed up: the one
the last bind answered with that handle, unless a close of it answered later;
otherwise none. -/
def handlePort (ups : List Up') (hd : Usize) : Udp.Host.ReceivePort :=
  ups.foldl (fun acc t => match t with
    | .answer (some (.Bound (.Bound p) (some h')), _) => if h' = hd then portOfRec p else acc
    | .answer (some (.Closed h'), _) => if h' = hd then nullPort else acc
    | _ => acc) nullPort

theorem handlePort_append (ups : List Up') (t : Up') (hd : Usize) :
    handlePort (ups ++ [t]) hd = (match t with
      | .answer (some (.Bound (.Bound p) (some h')), _) =>
        if h' = hd then portOfRec p else handlePort ups hd
      | .answer (some (.Closed h'), _) => if h' = hd then nullPort else handlePort ups hd
      | _ => handlePort ups hd) := by
  simp only [handlePort, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The bind request a record names. -/
def bindOf (r : fictionet_interface_datagrams_with_ports.BindRequest) : Udp.Host.BindRequest :=
  ⟨r.address.map toAddress, r.port.val, remoteOf r.remote⟩

/-- The send a record asks for. -/
def sendOf (r : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) :
    Udp.Host.SendRequest :=
  { srcPort := r.src_port.val
    source := r.source.map toAddress
    destination := toAddress r.destination
    dstPort := r.dst_port.val
    data := octs r.data.val
    options := octs r.options.val
    ttl := r.ttl.map (fun t => ⟨t.bv⟩)
    tos := r.tos.map (fun t => ⟨t.bv⟩)
    checksumOff := r.checksum_off }

/-- The query a record asks. -/
def queryOf : fictionet_interface_datagrams.Query fictionet_core.addresses.Address → Udp.Host.Query
  | .SrcAddr r t => .srcAddr (toAddress r) ⟨t.bv⟩
  | .MaxSizes l r t => .maxSizes (toAddress l) (toAddress r) ⟨t.bv⟩
  | .Advise p l r t => .advise p (toAddress l) (toAddress r) ⟨t.bv⟩

/-- The reply a record gives. -/
def replyOf : fictionet_interface_datagrams.Reply fictionet_core.addresses.Address → Udp.Host.Reply
  | .SrcAddr l => .srcAddr (l.map toAddress)
  | .MaxSizes r s => .maxSizes r.val s.val
  | .Advise p l r t => .advise p (toAddress l) (toAddress r) ⟨t.bv⟩

/-- The application's call, each receive port named by its handle. -/
def callOf (ups : List Up') : Qy → Udp.Host.Call
  | (.Bind r, _) => .bind (bindOf r)
  | (.Close hd, _) => .close (handlePort ups hd)
  | (.Send r, _) => .send (sendOf r)
  | (.Query q, _) => .query (queryOf q)
  | (.Receive hd, _) => .receive (handlePort ups hd)

/-- The bind outcome a record gives. -/
def outcomeOf : fictionet_interface_datagrams_with_ports.BindOutcome → Udp.Host.BindOutcome
  | .Bound p => .bound (portOfRec p)
  | .Refused r => .refused (match r with
    | .PortRange => .portRange
    | .PortZero => .portZero
    | .NotLocal => .notLocal
    | .InUse => .inUse
    | .NoEphemeralPort => .noEphemeralPort)

/-- The IP addresses of a datagram from `s` to `d` (both of one family; a
datagram of mixed families has none, and reads as the zero IPv4 pair). -/
def ipPair (s d : fictionet_core.addresses.Address) : Udp.IpAddrs :=
  match s, d with
  | .V4 x, .V4 y => .v4 (octs x.val) (octs y.val) (by simp) (by simp)
  | .V6 x, .V6 y => .v6 (octs x.val) (octs y.val) (by simp) (by simp)
  | _, _ => .v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl

/-- A received datagram copied out by a receive operation: its record, and
the buffer holding its data then its IP options. -/
def heldOf (hl : fictionet_interface_datagrams_with_ports.Held Usize) (out : List U8) :
    Udp.Host.Held :=
  { port := portOfRec hl.port
    datagram :=
      { srcPort := hl.datagram.src_port.map (·.val)
        dstPort := hl.datagram.dst_port.val
        data := octs (out.take hl.datagram.data.val)
        addrs := ipPair hl.datagram.addrs.src hl.datagram.addrs.dst
        checksummed := hl.datagram.checksummed
        specificDestination := hl.datagram.specific_destination.map addrOcts }
    options := octs ((out.drop hl.datagram.data.val).take hl.options.val)
    tos := hl.tos.map (fun t => ⟨t.bv⟩) }

/-- An answer to a call stands for this result of `rfc/udp`. -/
def answerUp : An → Udp.Host.Up Msg → Prop
  | (some (.Bound o _), _), u => u = .result (.bind (outcomeOf o))
  | (some (.Closed _), _), u => u = .result .closed
  | (some (.Sent (.Sent o _)), _), u => ∃ req, u = .taken req ∧
      toAddress o.destination = req.destination ∧ o.tos.val = Udp.Host.sendTos req.tos ∧
      o.hop_limit.map (·.val) = req.ttl.map UInt8.toNat
  | (some (.Reply r), _), u => u = .result (.reply (replyOf r))
  | (some (.Received _ none), _), u => u = .result (.received none)
  | (some (.Received _ (some hl)), out), u => u = .result (.received (some (heldOf hl out.val)))
  | _, _ => False

/-! ## The queues read as `rfc/udp`'s -/

/-- The octets of IP options in front of a received datagram's data. -/
def optLen (m : Meta) : Nat :=
  match m.entry with
  | .Datagram _ _ k => k.val
  | .Outbound .. => 0

/-- The datagram a receive queue's entry holds, for the socket `s`, its run
in `pay` holding its IP options then its data. -/
def heldOfEntry {M P : Type} (s : Socket M P) (pay : List U8) (m : Meta) : Udp.Host.Held :=
  { port := portOfSock s
    datagram :=
      { srcPort := if m.port.val = 0 then none else some m.port.val
        dstPort := s.port.val
        data := octs ((octetsOf pay m).drop (optLen m))
        addrs := ipPair m.remote m.local
        checksummed := (match m.entry with
          | .Datagram _ .Checked _ => true
          | _ => false)
        specificDestination := (match m.entry with
          | .Datagram sp _ _ => sp.map addrOcts
          | _ => none) }
    options := octs ((octetsOf pay m).take (optLen m))
    tos := none }


/-- The address a send leaves for IP to choose: the unspecified address of
the destination's family. -/
def Unspec : fictionet_core.addresses.Address → fictionet_core.addresses.Address → Prop
  | .V4 x, .V4 _ => x.val = List.replicate 4 0#u8
  | .V6 x, .V6 _ => x.val = List.replicate 16 0#u8
  | _, _ => False

/-- A send queue's entry, its run in `pay`, stands for the send `req` the
application asked for: its Source Port, TOS and TTL, destination and its
port, data, and source (named, or left to IP); the send names no IP options
(the layer's SEND carries none). -/
def SendOf (pay : List U8) (m : Meta) (req : Udp.Host.SendRequest) : Prop :=
  (∃ sp tos hl, m.entry = .Outbound sp tos hl ∧ sp.val = req.srcPort ∧
    tos.val = Udp.Host.sendTos req.tos ∧ hl.map (fun t => (⟨t.bv⟩ : UInt8)) = req.ttl) ∧
  toAddress m.remote = req.destination ∧ m.port.val = req.dstPort ∧
  octs (octetsOf pay m) = req.data ∧ req.options = [] ∧
  (req.source = none → Unspec m.local m.remote) ∧ (∀ a, req.source = some a → toAddress m.local = a)

/-- The configuration: the interface's addresses and sizes (`source4`,
`source6`, `MMS_S` of each family), and the octets each receive queue holds
at least. -/
structure Cfg where
  s4 : U32
  s6 : U128
  z4 : Usize
  z6 : Usize
  cap : Nat

/-- One socket stands for its part of the reading's state: its handle names
its receive port (none when unbound); its receive queue holds, oldest first,
the datagrams `rfc/udp` holds for that port (none when unbound), in at least
`c.cap` octets; its send queue holds the sends `g`, one entry each. -/
structure Row {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
    (i : Usize) (s : Socket M P) (g : List Udp.Host.SendRequest) : Prop where
  handle : handlePort ups i = if s.port = 0#u16 then nullPort else portOfSock s
  rx : ∃ es met pay, View refM refP s.rx es met pay ∧ c.cap ≤ pay.length ∧
    (s.port = 0#u16 → es = []) ∧
    (s.port ≠ 0#u16 →
      q.host.held.filter (fun h => decide (h.port = portOfSock s)) = es.map (heldOfEntry s pay.val))
  tx : ∃ es met pay, View refM refP s.tx es met pay ∧ List.Forall₂ (SendOf pay.val) es g

/-- The layer's state `s`, with its `n` rows, stands for the reading's state
`q`, what it handed up so far being `ups`: the configuration's addresses and
sizes; each bound socket is one receive port, no two overlapping, and no
other receive port exists; every held datagram is for a receive port; each
row stands for its part (`Row`), the sends of all rows together being the
sends taken; a handle past the rows, or of a place with no row, names none. -/
structure Sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (c : Cfg) (s : Udp X M P R) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : s.source4 = c.s4 ∧ s.source6 = c.s6 ∧ s.size4_max = c.z4 ∧ s.size6_max = c.z6
  count : rowsI.count s.rows = ok n
  ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', i.val < n.val ∧ rowsI.row s.rows i = ok (some s') ∧
    s'.port ≠ 0#u16 ∧ p = portOfSock s'
  nodup : q.host.ports.Nodup
  apart : ∀ i j si sj, i.val < n.val → j.val < n.val → rowsI.row s.rows i = ok (some si) →
    rowsI.row s.rows j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 → i ≠ j →
    ¬ (portOfSock si).Overlaps (portOfSock sj)
  heldPorts : ∀ h ∈ q.host.held, h.port ∈ q.host.ports
  rows : ∃ g : Nat → List Udp.Host.SendRequest,
    (∀ i s', i.val < n.val → rowsI.row s.rows i = ok (some s') → Row refM refP c q ups i s' (g i.val)) ∧
    (∀ i, i.val < n.val → rowsI.row s.rows i = ok none → g i.val = [] ∧ handlePort ups i = nullPort) ∧
    ((List.range n.val).flatMap g).Perm q.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort

/-- The rows read back what is written back (`RowsLaw`), and a place past
the count holds no row (core's `Rows`: "a place that holds no row of this
kind answers `None`"). -/
def RowsOk {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) : Prop :=
  RowsLaw rowsI ∧ ∀ t n i, rowsI.count t = ok n → n.val ≤ i.val → rowsI.row t i = ok none

/-! ## Facts about the readings -/

theorem toAddress_octets' (x : fictionet_core.addresses.Address) :
    (toAddress x).octets = addrOcts x := by
  cases x <;> rfl

theorem toAddress_inj {x y : fictionet_core.addresses.Address} (h : toAddress x = toAddress y) :
    x = y := by
  apply addrOcts_inj
  rw [← toAddress_octets', ← toAddress_octets', h]

theorem map_toAddress_inj {x y : Option fictionet_core.addresses.Address}
    (h : x.map toAddress = y.map toAddress) : x = y := by
  rcases x with _ | x <;> rcases y with _ | y <;> simp at h ⊢
  exact toAddress_inj h

theorem remoteOf_inj {x y : Option (fictionet_core.addresses.Address × U16)}
    (h : remoteOf x = remoteOf y) : x = y := by
  rcases x with _ | ⟨a, p⟩ <;> rcases y with _ | ⟨b, r⟩ <;> simp [remoteOf] at h ⊢
  exact ⟨toAddress_inj h.1, UScalar.eq_of_val_eq h.2⟩

theorem bound_to_some (a d : fictionet_core.addresses.Address) :
    ∃ b, bound_to (some a) d = ok b ∧ (b = true ↔ a = d) := by
  obtain ⟨b, hb, hbv⟩ := bound_to_spec (some a) d
  refine ⟨b, hb, ?_⟩
  simp only [localOcts, Option.map_some, Option.some.injEq, reduceCtorEq, false_or] at hbv
  rw [hbv]
  exact ⟨addrOcts_inj, fun e => by rw [e]⟩

@[simp] theorem toAddress_inj_iff {x y : fictionet_core.addresses.Address} :
    toAddress x = toAddress y ↔ x = y :=
  ⟨toAddress_inj, fun e => by rw [e]⟩

theorem u16_val_inj {x y : U16} : x.val = y.val ↔ x = y :=
  ⟨fun h => UScalar.eq_of_val_eq h, fun e => by rw [e]⟩

open Classical in
theorem bound_to_some_eq (a d : fictionet_core.addresses.Address) :
    bound_to (some a) d = ok (decide (a = d)) := by
  obtain ⟨b, hb, hbv⟩ := bound_to_some a d
  rw [hb]
  cases b
  · have : ¬ a = d := fun e => absurd (hbv.2 e) (by simp)
    simp [this]
  · simp [hbv.1 rfl]

/-- `overlaps` is `rfc/udp`'s `ReceivePort.Overlaps`. -/
theorem overlaps_spec (rp : fictionet_interface_datagrams_with_ports.ReceivePort)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ b, overlaps rp req = ok b ∧
      (b = true ↔ (portOfRec rp).Overlaps (bindOf req).receivePort) := by
  rcases rp with ⟨ra, rport, rr⟩
  rcases req with ⟨qa, qport, qr⟩
  unfold overlaps
  rcases ra with _ | a <;> rcases qa with _ | b <;> rcases rr with _ | ⟨x, xp⟩ <;>
    rcases qr with _ | ⟨y, yp⟩ <;>
    simp [bound_to_some_eq, portOfRec, bindOf, Udp.Host.BindRequest.receivePort,
      Udp.Host.ReceivePort.Overlaps, remoteOf, u16_val_inj] <;>
    tauto


/-! ## Bind -/

/-- A free socket: one bound to no port. -/
def Free {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R) (j : Usize) :
    Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port = 0#u16

/-- A bound socket whose receive port overlaps the one `req` asks for. -/
def Clash {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (j : Usize) : Prop :=
  ∃ s, rowsI.row t j = ok (some s) ∧ s.port ≠ 0#u16 ∧
    (portOfSock s).Overlaps (bindOf req).receivePort

theorem max_val : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _

theorem socket_bind_ok {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∃ o s', Socket.bind refM mutM refP mutP s req = ok (o, s') := by
  unfold Socket.bind
  split <;> simp [Socket.receive_port]

theorem usize_succ (at' count : Usize) (h : at'.val < count.val) :
    ∃ at1 : Usize, at' + 1#usize = ok at1 ∧ at1.val = at'.val + 1 := by
  have := Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac)
  obtain ⟨v, hv, hvv⟩ := ok_of_spec this
  exact ⟨v, hv, by simpa using hvv⟩

/-- `bind`'s walk over the rows: it refuses at the first bound socket that
overlaps the request; with none, it binds the first free socket. -/
theorem bind_loop_spec {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (t : R) (req : fictionet_interface_datagrams_with_ports.BindRequest) (count : Usize)
    (hR : ∀ i, ∃ o back, rowsI.row t i = ok o ∧ rowsI.row_mut t i = ok (o, back)) :
    ∀ (k : Nat) (at' free : Usize), count.val - at'.val = k → at'.val ≤ count.val →
      ((free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at'.val → ¬ Free rowsI t j) ∨
        (free.val < at'.val ∧ Free rowsI t free ∧
          ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j)) →
      ∃ r, Udp.bind_loop (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) t req.address
          req.port req.remote count free at' = ok r ∧
        ((∃ j : Usize, at'.val ≤ j.val ∧ j.val < count.val ∧ Clash rowsI t req j ∧
            r = (some (.Bound (.Refused .InUse) none), t)) ∨
         ((∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j) ∧
          ∀ F : Usize, F.val < count.val → Free rowsI t F →
            (∀ j : Usize, j.val < F.val → ¬ Free rowsI t j) →
            ∃ s back, rowsI.row_mut t F = ok (some s, back) ∧ ∃ o s1,
              Socket.bind refM mutM refP mutP s req = ok (o, s1) ∧
              r = (some (.Bound o (some F)), back (some s1)))) := by
  intro k
  induction k with
  | zero =>
    intro at' free hk hle hfree
    have hat : ¬ at' < count := by scalar_tac
    obtain ⟨o, back, hro, hrm⟩ := hR free
    -- The walk is over: `free` is bound, if it is a socket.
    have hbody : ∃ r, Udp.bind_loop (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) t
        req.address req.port req.remote count free at' = ok r ∧
        ∀ s, o = some s → ∃ ob s1, Socket.bind refM mutM refP mutP s req = ok (ob, s1) ∧
          r = (some (.Bound ob (some free)), back (some s1)) := by
      rcases o with _ | s
      · refine ⟨(none, back none), ?_, fun s h => by cases h⟩
        rw [Udp.bind_loop]
        simp [hat, hrm]
      · obtain ⟨ob, s1, hb⟩ := socket_bind_ok refM mutM refP mutP s req
        have hb' : Socket.bind refM mutM refP mutP s
            { address := req.address, port := req.port, remote := req.remote } = ok (ob, s1) := hb
        refine ⟨(some (.Bound ob (some free)), back (some s1)), ?_, fun s' h => ?_⟩
        · rw [Udp.bind_loop]
          simp [hat, hrm, hb']
        · cases h
          exact ⟨ob, s1, hb, rfl⟩
    obtain ⟨r, hr, hrs⟩ := hbody
    refine ⟨r, hr, Or.inr ⟨fun j hj hj' => by omega, fun F hF hFree hfirst => ?_⟩⟩
    rcases hfree with ⟨-, hnone⟩ | ⟨hlt, hfr, hfirst'⟩
    · exact absurd hFree (hnone F (by omega))
    · have hFe : F = free := by
        apply UScalar.eq_of_val_eq
        rcases Nat.lt_trichotomy F.val free.val with h | h | h
        · exact absurd hFree (hfirst' F h)
        · exact h
        · exact absurd hfr (hfirst free h)
      subst hFe
      obtain ⟨s, hs, -⟩ := hFree
      rw [hs, Result.ok.injEq] at hro
      subst hro
      obtain ⟨ob, s1, hb, hr'⟩ := hrs s rfl
      exact ⟨s, back, hrm, ob, s1, hb, hr'⟩
  | succ k ih =>
    intro at' free hk hle hfree
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hro, -⟩ := hR at'
    have hcm : count.val ≤ Usize.max := by scalar_tac
    -- What the rest of the walk gives, from a place it has passed over.
    have step : ∀ (free1 : Usize) (nf : ¬ Clash rowsI t req at')
        (inv : (free1 = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
          (free1.val < at1.val ∧ Free rowsI t free1 ∧
            ∀ j : Usize, j.val < free1.val → ¬ Free rowsI t j)),
        ∃ r, Udp.bind_loop (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) t req.address
            req.port req.remote count free1 at1 = ok r ∧
          ((∃ j : Usize, at'.val ≤ j.val ∧ j.val < count.val ∧ Clash rowsI t req j ∧
              r = (some (.Bound (.Refused .InUse) none), t)) ∨
           ((∀ j : Usize, at'.val ≤ j.val → j.val < count.val → ¬ Clash rowsI t req j) ∧
            ∀ F : Usize, F.val < count.val → Free rowsI t F →
              (∀ j : Usize, j.val < F.val → ¬ Free rowsI t j) →
              ∃ s back, rowsI.row_mut t F = ok (some s, back) ∧ ∃ o s1,
                Socket.bind refM mutM refP mutP s req = ok (o, s1) ∧
                r = (some (.Bound o (some F)), back (some s1)))) := by
      intro free1 nf inv
      obtain ⟨r, hr, hm⟩ := ih at1 free1 (by omega) (by omega) inv
      refine ⟨r, hr, ?_⟩
      rcases hm with ⟨j, hj, hj', hc, hrj⟩ | ⟨hnc, hfin⟩
      · exact Or.inl ⟨j, by omega, hj', hc, hrj⟩
      · refine Or.inr ⟨fun j hj hj' hc => ?_, hfin⟩
        by_cases e : j.val = at'.val
        · have : j = at' := UScalar.eq_of_val_eq e
          subst this
          exact nf hc
        · exact hnc j (by omega) hj' hc
    rcases o with _ | s
    · -- No socket here.
      have nf : ¬ Clash rowsI t req at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have nfr : ¬ Free rowsI t at' := fun ⟨s, hs, _⟩ => by rw [hro] at hs; simp at hs
      have inv : (free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
          (free.val < at1.val ∧ Free rowsI t free ∧
            ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j) := by
        rcases hfree with ⟨hmax, hnone⟩ | ⟨hl, hF, hfirst⟩
        · refine Or.inl ⟨hmax, fun j hj => ?_⟩
          by_cases e : j.val = at'.val
          · have : j = at' := UScalar.eq_of_val_eq e
            subst this; exact nfr
          · exact hnone j (by omega)
        · exact Or.inr ⟨by omega, hF, hfirst⟩
      obtain ⟨r, hr, hm⟩ := step free nf inv
      refine ⟨r, ?_, hm⟩
      rw [Udp.bind_loop]
      simp only [hlt, ↓reduceIte, hro, bind_ok, hat1, hr]
    · by_cases hp0 : s.port = 0#u16
      · -- A free socket: the first one is kept.
        have nf : ¬ Clash rowsI t req at' := fun ⟨s', hs, hp, _⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp hp0
        have hfr : Free rowsI t at' := ⟨s, hro, hp0⟩
        by_cases hmx : free = core.num.Usize.MAX
        · have inv : (at' = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
              (at'.val < at1.val ∧ Free rowsI t at' ∧
                ∀ j : Usize, j.val < at'.val → ¬ Free rowsI t j) := by
            refine Or.inr ⟨by omega, hfr, fun j hj => ?_⟩
            rcases hfree with ⟨-, hnone⟩ | ⟨hl, -, -⟩
            · exact hnone j hj
            · have := max_val; rw [hmx] at hl; scalar_tac
          obtain ⟨r, hr, hm⟩ := step at' nf inv
          refine ⟨r, ?_, hm⟩
          rw [Udp.bind_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hr]
        · have inv : (free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
              (free.val < at1.val ∧ Free rowsI t free ∧
                ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j) := by
            rcases hfree with ⟨hmax, -⟩ | ⟨hl, hF, hfirst⟩
            · exact absurd hmax hmx
            · exact Or.inr ⟨by omega, hF, hfirst⟩
          obtain ⟨r, hr, hm⟩ := step free nf inv
          refine ⟨r, ?_, hm⟩
          rw [Udp.bind_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hmx, hat1, hr]
      · -- A bound socket: refused when it overlaps.
        obtain ⟨b, hb, hbv⟩ := overlaps_spec ⟨s.address, s.port, s.remote⟩ req
        have hb' : overlaps ⟨s.address, s.port, s.remote⟩
            { address := req.address, port := req.port, remote := req.remote } = ok b := hb
        have hrp : Socket.receive_port refM mutM refP mutP s = ok ⟨s.address, s.port, s.remote⟩ := rfl
        have nfr : ¬ Free rowsI t at' := fun ⟨s', hs, hp⟩ => by
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs; exact hp0 hp
        cases b
        · have nf : ¬ Clash rowsI t req at' := fun ⟨s', hs, _, ho⟩ => by
            rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
            exact absurd (hbv.2 ho) (by simp)
          have inv : (free = core.num.Usize.MAX ∧ ∀ j : Usize, j.val < at1.val → ¬ Free rowsI t j) ∨
              (free.val < at1.val ∧ Free rowsI t free ∧
                ∀ j : Usize, j.val < free.val → ¬ Free rowsI t j) := by
            rcases hfree with ⟨hmax, hnone⟩ | ⟨hl, hF, hfirst⟩
            · refine Or.inl ⟨hmax, fun j hj => ?_⟩
              by_cases e : j.val = at'.val
              · have : j = at' := UScalar.eq_of_val_eq e
                subst this; exact nfr
              · exact hnone j (by omega)
            · exact Or.inr ⟨by omega, hF, hfirst⟩
          obtain ⟨r, hr, hm⟩ := step free nf inv
          refine ⟨r, ?_, hm⟩
          rw [Udp.bind_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb', hat1, hr, Bool.false_eq_true]
        · refine ⟨_, ?_, Or.inl ⟨at', le_refl _, hltv, ⟨s, hro, hp0, hbv.1 rfl⟩, rfl⟩⟩
          rw [Udp.bind_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hp0, hrp, hb']


/-! ## `Sim` under small changes -/

theorem overlaps_refl (p : Udp.Host.ReceivePort) : p.Overlaps p :=
  ⟨rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

theorem overlaps_symm {p q : Udp.Host.ReceivePort} (h : p.Overlaps q) : q.Overlaps p := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, ?_, ?_⟩
  · rcases h2 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases h3 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

theorem row_congr {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {c : Cfg} {q q' : Udp.Host.Run} {ups ups' : List Up'}
    {i : Usize} {s : Socket M P} {g : List Udp.Host.SendRequest}
    (h : Row refM refP c q ups i s g) (hh : q'.host.held = q.host.held)
    (hu : handlePort ups' i = handlePort ups i) : Row refM refP c q' ups' i s g :=
  ⟨by rw [hu]; exact h.handle, by rw [hh]; exact h.rx, h.tx⟩

/-- An answer that names no handle leaves what every handle names. -/
theorem sim_ups {X M P R : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    (h : Sim refM refP rowsI c s q ups n) (hu : ∀ hd, handlePort ups' hd = handlePort ups hd) :
    Sim refM refP rowsI c s q ups' n := by
  obtain ⟨g, hg, hn, hp⟩ := h.rows
  exact ⟨h.config, h.count, h.ports, h.nodup, h.apart, h.heldPorts,
    ⟨g, fun i s' hi hs => row_congr (hg i s' hi hs) rfl (hu i),
      fun i hi hs => by rw [hu]; exact hn i hi hs, hp⟩, fun i hi => by rw [hu]; exact h.far i hi⟩

theorem first_free {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) (t : R)
    (n : Usize) (h : ∃ i : Usize, i.val < n.val ∧ Free rowsI t i) :
    ∃ F : Usize, F.val < n.val ∧ Free rowsI t F ∧ ∀ j : Usize, j.val < F.val → ¬ Free rowsI t j := by
  classical
  have hP : ∃ k, ∃ i : Usize, i.val = k ∧ i.val < n.val ∧ Free rowsI t i := by
    obtain ⟨i, hi, hf⟩ := h
    exact ⟨i.val, i, rfl, hi, hf⟩
  obtain ⟨F, hFk, hFn, hFf⟩ := Nat.find_spec hP
  refine ⟨F, hFn, hFf, fun j hj hjf => ?_⟩
  have := Nat.find_min hP (m := j.val) (by omega)
  exact this ⟨j, rfl, by omega, hjf⟩

theorem socket_bind_bound {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (h0 : req.port ≠ 0#u16) :
    Socket.bind refM mutM refP mutP s req =
      ok (.Bound { address := req.address, port := req.port, remote := req.remote },
        { s with port := req.port, address := req.address, remote := req.remote }) := by
  simp [Socket.bind, Socket.receive_port, h0]

end UdpLayerSim
