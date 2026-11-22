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
abbrev Rd := fictionet_interface_datagrams.IpSend U32 Unit
/-- The error IP answers a SEND it can never carry out with. -/
abbrev Nr := fictionet_interface_datagrams.SendRefusal
/-- A call of the API, with the buffer a receive copies into. -/
abbrev Qy := fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8
/-- The answer to a call, with the buffer after it. -/
abbrev An := Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg) × Slice U8
/-- What UDP hands up. -/
abbrev Up' := Told Ab An Nr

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
  (req.source = none → Unspec m.local m.remote) ∧
  (∀ a, req.source = some a → toAddress m.local = a ∧ is_unspecified m.local = ok false)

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
    (∀ m ∈ es, ∃ sp ch k, m.entry = .Datagram sp ch k ∧ k.val ≤ m.len.val) ∧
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

/-- The rows read back what is written back (`RowsLaw`); a place past the
count holds no row (core's `Rows`: "a place that holds no row of this kind
answers `None`"); and writing back no row where there was none changes
nothing. -/
def RowsOk {M P R : Type} (rowsI : fictionet_core.layer.Rows R (Socket M P)) : Prop :=
  RowsLaw rowsI ∧ (∀ t n i, rowsI.count t = ok n → n.val ≤ i.val → rowsI.row t i = ok none) ∧
    ∀ t i back, rowsI.row_mut t i = ok (none, back) → back none = t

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


/-- A bind the layer admits (some socket is free) is `rfc/udp`'s bind rule
(`Step` on `.bind`): refused for port zero (RFC 8085 5.1) or for a receive
port that overlaps one already made, otherwise the receive port asked for,
made on the first free socket; the answer is the rule's result, and the
layer's state stands for the host's after it. -/
theorem bind_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8)
    (hosts : List Udp.Host.Address) (ef : Udp.Ephemeral.Facts)
    (hfree : ∃ i : Usize, i.val < n.val ∧ Free rowsI s.rows i) :
    ∃ x s', Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now (.Bind req)
        out = ok (x, s', out) ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host (.bind hosts ef (bindOf req)) (.bind r) host' ∧
        answerUp (x, out) (.result (.bind r)) ∧
        Sim refM refP rowsI c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  have hcall : ∀ x s', Udp.bind (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s req =
      ok (x, s') → Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
        (.Bind req) out = ok (x, s', out) := by
    intro x s' h
    simp [Udp.call, h]
  have hq : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  have hh : ({ q.host with ports := q.host.ports } : Udp.Host.State) = q.host := rfl
  have hself : ({ s with rows := s.rows } : Udp X M P R) = s := rfl
  by_cases h0 : req.port = 0#u16
  · refine ⟨some (.Bound (.Refused .PortZero) none), s, hcall _ _ (by unfold Udp.bind; simp [h0]),
      .refused .portZero, q.host, ⟨?_, hh.symm⟩, rfl, ?_⟩
    · show (bindOf req).port = 0
      simp [bindOf, h0]
    · rw [hq]
      exact sim_ups hs (fun hd => by rw [handlePort_append])
  · obtain ⟨⟨ro, rt⟩, hr, hm⟩ := bind_loop_spec (X := X) refM mutM refP mutP rowsI s.rows req n
      (hRows.1.1 s.rows) n.val 0#usize core.num.Usize.MAX (by simp) (by simp)
      (Or.inl ⟨rfl, fun j hj => by simp at hj⟩)
    have hbind : Udp.bind (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s req =
        ok (ro, { s with rows := rt }) := by
      unfold Udp.bind
      simp [h0, hs.count, hr]
    rcases hm with ⟨j, -, hj, ⟨sj, hsj, hpj, hoj⟩, ⟨⟩⟩ | ⟨hnc, hfin⟩
    · -- A bound socket overlaps: refused (`inUse`).
      refine ⟨some (.Bound (.Refused .InUse) none), _, hcall _ _ hbind, .refused .inUse, q.host,
        ⟨?_, hh.symm⟩, rfl, ?_⟩
      · exact ⟨portOfSock sj, (hs.ports _).2 ⟨j, sj, hj, hsj, hpj, rfl⟩, hoj⟩
      · exact sim_ups hs (fun hd => by rw [handlePort_append])
    · -- None overlaps: the first free socket is the new receive port.
      obtain ⟨F, hFn, hFree, hfirst⟩ := first_free rowsI s.rows n hfree
      obtain ⟨s0, back, hrm, o, s1, hb, ⟨⟩⟩ := hfin F hFn hFree hfirst
      rw [socket_bind_bound refM mutM refP mutP s0 req h0, Result.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨s0', hs0, hp0⟩ := hFree
      obtain ⟨o', back', hro, hrm'⟩ := hRows.1.1 s.rows F
      rw [hrm, Result.ok.injEq, Prod.mk.injEq] at hrm'
      obtain ⟨rfl, -⟩ := hrm'
      rw [hs0, Result.ok.injEq, Option.some.injEq] at hro
      subst s0'
      set p := (bindOf req).receivePort with hpdef
      set s1 : Socket M P :=
        { s0 with port := req.port, address := req.address, remote := req.remote } with hs1
      have hp1 : portOfSock s1 = p := rfl
      have hs1p : s1.port = req.port := rfl
      obtain ⟨hcnt, hrows⟩ := hRows.1.2 s.rows F s0 back hrm s1
      have hold : ∀ j : Usize, j.val < n.val → ∀ sj, rowsI.row s.rows j = ok (some sj) →
          sj.port ≠ 0#u16 → j ≠ F := by
        intro j _ sj hsj hpj e
        subst e
        rw [hs0, Result.ok.injEq, Option.some.injEq] at hsj
        subst hsj
        exact hpj hp0
      have hnotin : p ∉ q.host.ports := by
        intro hin
        obtain ⟨j, sj, hj, hsj, hpj, he⟩ := (hs.ports p).1 hin
        exact hnc j (by simp) hj ⟨sj, hsj, hpj, by rw [← he]; exact overlaps_refl p⟩
      have hrow' : ∀ j, rowsI.row (back (some s1)) j =
          if j = F then ok (some s1) else rowsI.row s.rows j := hrows
      refine ⟨_, _, hcall _ _ hbind, .bound p, { q.host with ports := p :: q.host.ports },
        ⟨Or.inl ⟨rfl, by simp [p, bindOf, Udp.Host.BindRequest.receivePort]; scalar_tac⟩, rfl⟩,
        rfl, ?_⟩
      obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
      have hupF : handlePort (ups ++ [.answer (some (.Bound (.Bound
          { address := req.address, port := req.port, remote := req.remote }) (some F)), out)]) F = p := by
        rw [handlePort_append]
        simp only [↓reduceIte]
        rfl
      have hupj : ∀ j, j ≠ F → handlePort (ups ++ [.answer (some (.Bound (.Bound
          { address := req.address, port := req.port, remote := req.remote }) (some F)), out)]) j =
          handlePort ups j := by
        intro j hj
        rw [handlePort_append]
        simp only [show F ≠ j from fun e => hj e.symm, ↓reduceIte]
      refine ⟨hs.config, by rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows =
        back (some s1) from rfl, hcnt, hs.count], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- The receive ports: the new one, and the others as before.
        intro p'
        show p' ∈ p :: q.host.ports ↔ _
        rw [List.mem_cons, hs.ports p']
        constructor
        · rintro (rfl | ⟨j, sj, hj, hsj, hpj, rfl⟩)
          · exact ⟨F, s1, hFn, by rw [hrow']; simp, h0, hp1.symm⟩
          · refine ⟨j, sj, hj, ?_, hpj, rfl⟩
            rw [hrow', ite_eq_right (hold j hj sj hsj hpj)]
            exact hsj
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          rw [hrow'] at hsj
          by_cases e : j = F
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj
            subst hsj
            exact Or.inl hp1
          · rw [ite_eq_right e] at hsj
            exact Or.inr ⟨j, sj, hj, hsj, hpj, rfl⟩
      · exact List.nodup_cons.2 ⟨hnotin, hs.nodup⟩
      · -- No two receive ports overlap.
        intro i j si sj hi hj hsi hsj hpi hpj hij
        show ¬ (portOfSock si).Overlaps (portOfSock sj)
        rw [hrow'] at hsi hsj
        by_cases ei : i = F
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi
          subst hsi
          have ej : j ≠ F := fun e => hij (by rw [ei, e])
          rw [ite_eq_right ej] at hsj
          intro ho
          exact hnc j (by simp) hj ⟨sj, hsj, hpj, overlaps_symm ho⟩
        · rw [ite_eq_right ei] at hsi
          by_cases ej : j = F
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj
            subst hsj
            exact fun ho => hnc i (by simp) hi ⟨si, hsi, hpi, ho⟩
          · rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      · exact fun h hh' => List.mem_cons_of_mem _ (hs.heldPorts h hh')
      · refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
        · show Row refM refP c { q with host := { q.host with ports := p :: q.host.ports } } _ j sj
            (g j.val)
          rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1) from rfl,
            hrow'] at hsj
          by_cases e : j = F
          · subst e
            rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj
            subst hsj
            have h0' := hg j s0 hFn hs0
            refine ⟨by rw [hupF, hs1p]; simp [h0, hp1], ?_, h0'.tx⟩
            obtain ⟨es, met, pay, hv, hcap, hdg, hes0, -⟩ := h0'.rx
            refine ⟨es, met, pay, hv, hcap, hdg, fun e => absurd e h0, fun _ => ?_⟩
            rw [hes0 hp0, List.map_nil]
            show q.host.held.filter (fun h => decide (h.port = portOfSock s1)) = []
            rw [List.filter_eq_nil_iff]
            intro h hm e
            have := hs.heldPorts h hm
            rw [of_decide_eq_true e, hp1] at this
            exact hnotin this
          · rw [ite_eq_right e] at hsj
            exact row_congr (hg j sj hj hsj) rfl (hupj j e)
        · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1) from rfl,
            hrow'] at hsj
          by_cases e : j = F
          · rw [ite_eq_left e] at hsj; simp at hsj
          · rw [ite_eq_right e] at hsj
            obtain ⟨h1, h2⟩ := hgn j hj hsj
            exact ⟨h1, by rw [hupj j e]; exact h2⟩
      · intro i hi
        have e : i ≠ F := fun e => by rw [e] at hi; omega
        rw [hupj i e]
        exact hs.far i hi


/-! ## Close -/

theorem handle_closed (ups : List Up') (hd : Usize) (out : Slice U8) (j : Usize) :
    handlePort (ups ++ [.answer (some (.Closed hd), out)]) j =
      if hd = j then nullPort else handlePort ups j := by
  rw [handlePort_append]

/-- Every receive port is on a port other than zero. -/
theorem port_ne_zero {X M P R : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI c s q ups n) {p : Udp.Host.ReceivePort} (hp : p ∈ q.host.ports) :
    p ≠ nullPort := by
  obtain ⟨i, s', -, -, h0, rfl⟩ := (hs.ports p).1 hp
  intro e
  have : s'.port.val = 0 := congrArg Udp.Host.ReceivePort.port e
  exact h0 (UScalar.eq_of_val_eq this)

/-- Closing what is no receive port changes nothing of the host. -/
theorem close_null {X M P R : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {rowsI : fictionet_core.layer.Rows R (Socket M P)}
    {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim refM refP rowsI c s q ups n) :
    ({ ports := q.host.ports.erase nullPort,
       held := q.host.held.filter (fun h => h.port != nullPort) } : Udp.Host.State) = q.host := by
  have h1 : q.host.ports.erase nullPort = q.host.ports :=
    List.erase_of_not_mem (fun h => port_ne_zero hs h rfl)
  have h2 : q.host.held.filter (fun h => h.port != nullPort) = q.host.held := by
    rw [List.filter_eq_self]
    intro h hm
    simpa using port_ne_zero hs (hs.heldPorts h hm)
  rw [h1, h2]

/-- A close is `rfc/udp`'s close of the receive port its handle names: the
port goes, and the datagrams held for it. -/
theorem close_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x s', Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now (.Close hd)
        out = ok (x, s', out) ∧
      ∃ host', Udp.Host.Step (Message := Msg) q.host (.close (handlePort ups hd)) .closed host' ∧
        answerUp (x, out) (.result .closed) ∧
        Sim refM refP rowsI c s' { q with host := host' } (ups ++ [.answer (x, out)]) n := by
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hupj : ∀ j, j ≠ hd → handlePort (ups ++ [.answer (some (.Closed hd), out)]) j =
      handlePort ups j := fun j hj => by rw [handle_closed, ite_eq_right (Ne.symm hj)]
  have hupd : handlePort (ups ++ [.answer (some (.Closed hd), out)]) hd = nullPort := by
    rw [handle_closed, ite_eq_left rfl]
  rcases o with _ | s0
  · -- No row: nothing changes.
    have hback := hRows.2.2 s.rows hd back hrm
    have hnull : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Closed hd), s, by simp [Udp.call, hrm, hback], _, rfl, rfl, ?_⟩
    rw [hnull, close_null hs]
    exact sim_ups hs (fun j => by
      by_cases e : j = hd
      · subst e; rw [hupd, hnull]
      · exact hupj j e)
  · have hn : hd.val < n.val := by
      by_cases h : hd.val < n.val
      · exact h
      · rw [hRows.2.1 s.rows n hd hs.count (by omega)] at hro; simp at hro
    have hrows := hRows.1.2 s.rows hd s0 back hrm
    have h0 := hg hd s0 hn hro
    obtain ⟨es, met, pay, hv, hcap, hdg, hes0, hheld⟩ := h0.rx
    obtain ⟨hcl, hv'⟩ := clear_view refM mutM refP mutP hv
    set s1 : Socket M P :=
      { s0 with port := 0#u16, address := none, remote := none,
                rx := { s0.rx with start := 0#usize, len := 0#usize, tail := 0#usize } } with hs1
    have hclose : Socket.close refM mutM refP mutP s0 = ok s1 := by
      simp [Socket.close, hcl, s1]
    have hcall : Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
        (.Close hd) out = ok (some (.Closed hd), { s with rows := back (some s1) }, out) := by
      simp [Udp.call, hrm, hclose]
    have hrow' : ∀ j, rowsI.row (back (some s1)) j =
        if j = hd then ok (some s1) else rowsI.row s.rows j := (hrows s1).2
    -- The row is unbound after, its receive queue empty.
    have hrowd : ∀ q' : Udp.Host.Run,
        Row refM refP c q' (ups ++ [.answer (some (.Closed hd), out)]) hd s1 (g hd.val) := by
      intro q'
      refine ⟨by rw [hupd]; simp [s1], ⟨[], met, pay, hv', hcap, by simp, fun _ => rfl,
        fun h => absurd rfl h⟩, h0.tx⟩
    by_cases hp0 : s0.port = 0#u16
    · -- An unbound socket: the host does not change.
      have hnull : handlePort ups hd = nullPort := by rw [h0.handle]; simp [hp0]
      refine ⟨_, _, hcall, _, rfl, rfl, ?_⟩
      rw [hnull, close_null hs]
      refine ⟨hs.config, by rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows =
          back (some s1) from rfl, (hrows s1).1, hs.count], fun p' => ?_, hs.nodup, ?_,
        hs.heldPorts, ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩, fun i hi => ?_⟩
      · rw [hs.ports p']
        constructor
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          have e : j ≠ hd := by
            intro e
            subst e
            rw [hro, Result.ok.injEq, Option.some.injEq] at hsj
            subst hsj
            exact hpj hp0
          refine ⟨j, sj, hj, ?_, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
            from rfl, hrow', ite_eq_right e]
          exact hsj
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
            from rfl, hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right e] at hsj; exact ⟨j, sj, hj, hsj, hpj, rfl⟩
      · intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
          from rfl, hrow'] at hsi hsj
        by_cases ei : i = hd
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact absurd rfl hpi
        · by_cases ej : j = hd
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right ei] at hsi; rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact hrowd _
        · rw [ite_eq_right e] at hsj
          exact row_congr (hg j sj hj hsj) rfl (hupj j e)
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · rw [ite_eq_left e] at hsj; simp at hsj
        · rw [ite_eq_right e] at hsj
          obtain ⟨h1, h2⟩ := hgn j hj hsj
          exact ⟨h1, by rw [hupj j e]; exact h2⟩
      · rw [hupj i (fun e => by rw [e] at hi; omega)]
        exact hs.far i hi
    · -- A bound socket: its receive port goes, and what is held for it.
      set p := portOfSock s0 with hpdef
      have hpn : handlePort ups hd = p := by rw [h0.handle]; simp [hp0, hpdef]
      have hpin : p ∈ q.host.ports := (hs.ports p).2 ⟨hd, s0, hn, hro, hp0, rfl⟩
      have hother : ∀ j sj, j.val < n.val → rowsI.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
          j ≠ hd → portOfSock sj ≠ p := by
        intro j sj hj hsj hpj e he
        exact hs.apart j hd sj s0 hj hn hsj hro hpj hp0 e (by rw [he]; exact overlaps_refl p)
      refine ⟨_, _, hcall, _, rfl, rfl, ?_⟩
      rw [hpn]
      refine ⟨hs.config, by rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows =
          back (some s1) from rfl, (hrows s1).1, hs.count], fun p' => ?_,
        hs.nodup.erase p, ?_, ?_, ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩,
        fun i hi => ?_⟩
      · show p' ∈ q.host.ports.erase p ↔ _
        rw [hs.nodup.mem_erase_iff, hs.ports p']
        constructor
        · rintro ⟨hne, j, sj, hj, hsj, hpj, rfl⟩
          have e : j ≠ hd := fun e => by
            subst e; rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact hne rfl
          refine ⟨j, sj, hj, ?_, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
            from rfl, hrow', ite_eq_right e]
          exact hsj
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
            from rfl, hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right e] at hsj
            exact ⟨hother j sj hj hsj hpj e, j, sj, hj, hsj, hpj, rfl⟩
      · intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
          from rfl, hrow'] at hsi hsj
        by_cases ei : i = hd
        · rw [ite_eq_left ei, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact absurd rfl hpi
        · by_cases ej : j = hd
          · rw [ite_eq_left ej, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj; exact absurd rfl hpj
          · rw [ite_eq_right ei] at hsi; rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      · intro h hm
        rw [List.mem_filter] at hm
        obtain ⟨hm, hne⟩ := hm
        exact (List.mem_erase_of_ne (by simpa using hne)).2 (hs.heldPorts h hm)
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
          exact hrowd _
        · rw [ite_eq_right e] at hsj
          have hr := hg j sj hj hsj
          refine ⟨by rw [hupj j e]; exact hr.handle, ?_, hr.tx⟩
          obtain ⟨es', met', pay', hv'', hcap', hdg', hes0', hheld'⟩ := hr.rx
          refine ⟨es', met', pay', hv'', hcap', hdg', hes0', fun hpj => ?_⟩
          show (q.host.held.filter (fun h => h.port != p)).filter
            (fun h => decide (h.port = portOfSock sj)) = _
          rw [← hheld' hpj, List.filter_filter]
          apply List.filter_congr
          intro h _
          have hne := hother j sj hj hsj hpj e
          by_cases ep : h.port = portOfSock sj
          · simp [ep, hne]
          · simp [ep]
      · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1)
          from rfl, hrow'] at hsj
        by_cases e : j = hd
        · rw [ite_eq_left e] at hsj; simp at hsj
        · rw [ite_eq_right e] at hsj
          obtain ⟨h1, h2⟩ := hgn j hj hsj
          exact ⟨h1, by rw [hupj j e]; exact h2⟩
      · rw [hupj i (fun e => by rw [e] at hi; omega)]
        exact hs.far i hi


/-! ## Receive -/

theorem front_none {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) {q : Queue M P} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q [] met pay) : Queue.front refM mutM refP mutP q = ok none := by
  have h0 : q.len = 0#usize := UScalar.eq_of_val_eq (by rw [v.len]; rfl)
  unfold Queue.front
  simp [h0]

/-- The data then the options, copied to the front of a buffer at least as
long, read back. -/
theorem copy_out (A X Y : List U8) (h : X.length + Y.length ≤ A.length) :
    ((A.setSlice! 0 X).setSlice! X.length Y).take X.length = X ∧
      (((A.setSlice! 0 X).setSlice! X.length Y).drop X.length).take Y.length = Y := by
  have e := setSlice_append A X Y 0 (by omega)
  simp only [Nat.zero_add] at e
  rw [e, setSlice_eq A (X ++ Y) 0 (by simp; omega)]
  simp

/-- The first datagram held for `p`, taken out of the held list: what is
before it holds none for `p`. -/
theorem filter_head {α : Type} (P : α → Bool) :
    ∀ (l : List α) (h : α) (rest : List α), l.filter P = h :: rest →
      ∃ pre post, l = pre ++ h :: post ∧ (∀ x ∈ pre, P x = false) ∧ P h = true ∧
        post.filter P = rest
  | [], _, _, e => by simp at e
  | x :: xs, h, rest, e => by
    by_cases hx : P x = true
    · rw [List.filter_cons_of_pos hx, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      exact ⟨[], xs, rfl, by simp, hx, e⟩
    · rw [List.filter_cons_of_neg hx] at e
      obtain ⟨pre, post, rfl, hpre, hh, hpost⟩ := filter_head P xs h rest e
      refine ⟨x :: pre, post, rfl, ?_, hh, hpost⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simpa using hx
      · exact hpre y hy

/-- A receive operation on a socket whose oldest datagram fits the buffer:
the datagram's record and its data then options copied out, and the queue
without it. -/
theorem receive_spec {M P : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (s : Socket M P) (hd : Usize) (out : Slice U8)
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP s.rx (m :: rest) met pay)
    (hdg : ∃ sp ch k, m.entry = .Datagram sp ch k ∧ k.val ≤ m.len.val)
    (hout : m.len.val ≤ out.length) :
    ∃ hl q' out2, Socket.receive refM mutM refP mutP s hd out =
        ok (some (.Received hd (some hl)), { s with rx := q' }, out2) ∧
      View refM refP q' rest met pay ∧ heldOf hl out2.val = heldOfEntry s pay.val m := by
  obtain ⟨sp, ch, k, hent, hk⟩ := hdg
  have hfront := front_view refM mutM refP mutP v
  obtain ⟨run, hrun, hrunv⟩ := front_run_view refM mutM refP mutP v
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP v
  have hb : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds v.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hrl : run.length = m.len.val := by
    show run.val.length = _
    rw [hrunv, octetsOf, List.length_take, List.length_drop]
    simp only [Slice.length] at hb
    omega
  have hopt : Meta.options m = ok k := by simp [Meta.options, hent]
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (Usize.sub_spec (x := m.len) (y := k) hk)
  -- The record the answer carries.
  set hl : fictionet_interface_datagrams_with_ports.Held Usize :=
    { port := { address := s.address, port := s.port, remote := s.remote },
      datagram :=
        { src_port := (if m.port = 0#u16 then none else some m.port),
          dst_port := s.port, data := i, addrs := { src := m.remote, dst := m.local },
          checksummed := (match ch with | .Checked => true | .Absent => false),
          specific_destination := sp },
      options := k, tos := none } with hhl
  have hcopied : Socket.copied refM mutM refP mutP s hd m =
      ok (.Received hd (some hl)) := by
    unfold Socket.copied
    rcases ch <;> by_cases hp : m.port = 0#u16 <;>
      simp [Socket.receive_port, hent, hi, hp, hhl]
  -- The two copies.
  have hdl : i.val ≤ out.length := by rw [hiv]; omega
  obtain ⟨⟨s0, back0⟩, hs0, hs0v, hs0l, hback0⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := i } : core.ops.range.RangeTo Usize) out hdl)
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ({ start := k } : core.ops.range.RangeFrom Usize) run (by show k.val ≤ run.length; omega))
  obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s0 s1 (by rw [hs0l, hs1l, hrl, hiv]))
  have hout1 : (back0 s2).length = out.length := by
    show (back0 s2).val.length = out.val.length
    rw [hback0]; simp
  obtain ⟨⟨s3, back1⟩, hs3, hs3v, hs3l, hback1⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := i, «end» := Slice.len run } : core.ops.range.Range Usize) (back0 s2)
      (by show i.val ≤ (Slice.len run).val; rw [slice_len_val]; omega)
      (by show (Slice.len run).val ≤ _; rw [slice_len_val, hout1]; omega))
  obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := k } : core.ops.range.RangeTo Usize) run (by show k.val ≤ run.length; omega))
  obtain ⟨s5, hs5, hs5e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s3 s4 (by
      rw [hs3l, hs4l]; show (Slice.len run).val - i.val = k.val; rw [slice_len_val, hrl, hiv]; omega))
  have hnf : ¬ (m.len > Slice.len out) := by
    simp only [gt_iff_lt, not_lt]; show m.len.val ≤ (Slice.len out).val; rw [slice_len_val]; exact hout
  have hno : ¬ (k > Slice.len run) := by
    simp only [gt_iff_lt, not_lt]; show k.val ≤ (Slice.len run).val; rw [slice_len_val]; omega
  refine ⟨hl, q', back1 s5, ?_, hv', ?_⟩
  · unfold Socket.receive
    rw [hfront]
    simp only [bind_ok, hnf, ↓reduceIte, hcopied, hrun, hopt, hno]
    have hsub : Slice.len run - k = ok i := by
      rw [show Slice.len run = m.len from UScalar.eq_of_val_eq (by rw [slice_len_val, hrl])]
      exact hi
    simp [hsub, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs0,
      Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1, hs2,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs3,
      Slice.index_SliceIndexRangeToUsizeSliceInst, hs4, hs5, hpop]
  · -- The record read with the buffer is the held datagram.
    have hX : (run.val.drop k.val).length = i.val := by
      rw [List.length_drop, hiv]; show run.length - k.val = _; omega
    have hY : (run.val.take k.val).length = k.val := by
      rw [List.length_take]; show min k.val run.length = k.val; omega
    have hval : (back1 s5).val =
        ((out.val.setSlice! 0 (run.val.drop k.val)).setSlice! (run.val.drop k.val).length
          (run.val.take k.val)) := by
      rw [hback1, Slice.setSlice!_val, hs5e, hs4v, hX]
      have hb0 : (back0 s2).val = out.val.setSlice! 0 (run.val.drop k.val) := by
        rw [hback0, hs2e, hs1v]
      rw [hb0]
      simp [List.slice]
    obtain ⟨c1, c2⟩ := copy_out out.val (run.val.drop k.val) (run.val.take k.val) (by
      rw [hX, hY]; show _ ≤ out.val.length; simp only [Slice.length] at hout; omega)
    rw [hX] at hval c1 c2
    rw [hY] at c2
    simp only [heldOf, heldOfEntry, hhl, optLen, hent, portOfRec, portOfSock]
    rw [hval, c1, c2, hrunv]
    congr 1
    congr 1
    · by_cases hp : m.port = 0#u16
      · simp [hp]
      · have : m.port.val ≠ 0 := fun e => hp (UScalar.eq_of_val_eq e)
        simp [hp, this]
    · rcases ch <;> simp

/-- A receive operation the layer admits (the buffer fits the oldest datagram
held on that socket, if any) is `rfc/udp`'s receive rule and keeps `Sim`. -/
theorem receive_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) (now : U64) (hd : Usize) (out : Slice U8)
    (hfit : ∀ sock m, rowsI.row s.rows hd = ok (some sock) →
      Queue.front refM mutM refP mutP sock.rx = ok (some m) → m.len.val ≤ out.length) :
    ∃ x s' out', Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
        (.Receive hd) out = ok (x, s', out') ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host (.receive (handlePort ups hd))
          (.received r) host' ∧
        answerUp (x, out') (.result (.received r)) ∧
        Sim refM refP rowsI c s' { q with host := host' } (ups ++ [.answer (x, out')]) n := by
  obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 s.rows hd
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hup : ∀ x out' j,
      handlePort (ups ++ [.answer (some (.Received hd x), out')]) j = handlePort ups j :=
    fun _ _ j => by rw [handlePort_append]
  rcases o with _ | s0
  · have hback := hRows.2.2 s.rows hd back hrm
    have hnull : handlePort ups hd = nullPort := by
      by_cases hn : hd.val < n.val
      · exact (hgn hd hn hro).2
      · exact hs.far hd (by omega)
    refine ⟨some (.Received hd none), s, out, by simp [Udp.call, hrm, hback], none, q.host,
      ⟨q.host.held, ⟨fun h hm => by rw [hnull]; exact port_ne_zero hs (hs.heldPorts h hm), rfl⟩,
        rfl⟩, rfl, sim_ups hs (hup none out)⟩
  · have hn : hd.val < n.val := by
      by_cases h : hd.val < n.val
      · exact h
      · rw [hRows.2.1 s.rows n hd hs.count (by omega)] at hro; simp at hro
    have h0 := hg hd s0 hn hro
    obtain ⟨es, met, pay, hv, hcap, hdg, hes0, hheld⟩ := h0.rx
    cases es with
    | nil =>
      have hf := front_none refM mutM refP mutP hv
      have hrec : Socket.receive refM mutM refP mutP s0 hd out =
          ok (some (.Received hd none), s0, out) := by
        unfold Socket.receive; simp [hf]
      have hcall : Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
          (.Receive hd) out = ok (some (.Received hd none), { s with rows := back (some s0) }, out) := by
        simp [Udp.call, hrm, hrec]
      obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows hd s0 back hrm s0
      have hsame : ∀ j, rowsI.row (back (some s0)) j = rowsI.row s.rows j := by
        intro j; rw [hrow']; by_cases e : j = hd <;> simp [e, hro]
      have hnone : ∀ h ∈ q.host.held, h.port ≠ handlePort ups hd := by
        intro h hm
        rw [h0.handle]
        by_cases hp0 : s0.port = 0#u16
        · simp [hp0]; exact port_ne_zero hs (hs.heldPorts h hm)
        · simp only [hp0, ↓reduceIte]
          have hf0 := hheld hp0
          simp only [List.map_nil, List.filter_eq_nil_iff] at hf0
          intro ep; exact absurd (decide_eq_true ep) (hf0 h hm)
      refine ⟨_, _, _, hcall, none, q.host, ⟨q.host.held, ⟨hnone, rfl⟩, rfl⟩, rfl, ?_⟩
      refine ⟨hs.config, by rw [show ({ s with rows := back (some s0) } : Udp X M P R).rows =
          back (some s0) from rfl, hcnt, hs.count], fun p => by
          rw [hs.ports p]; simp [hsame], hs.nodup, fun i j si sj hi hj hsi hsj => by
          rw [hsame] at hsi hsj; exact hs.apart i j si sj hi hj hsi hsj, hs.heldPorts,
        ⟨g, fun j sj hj hsj => by rw [hsame] at hsj; exact row_congr (hg j sj hj hsj) rfl (hup _ _ j),
          fun j hj hsj => by rw [hsame] at hsj; rw [hup]; exact hgn j hj hsj, hperm⟩,
        fun i hi => by rw [hup]; exact hs.far i hi⟩
    | cons m rest =>
      have hp0 : s0.port ≠ 0#u16 := fun e => by have := hes0 e; cases this
      have hfr := front_view refM mutM refP mutP hv
      have hmfit := hfit s0 m hro hfr
      obtain ⟨hl, q', out2, hrec, hv', hheldEq⟩ :=
        receive_spec refM mutM refP mutP s0 hd out hv (hdg m List.mem_cons_self) hmfit
      have hcall : Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
          (.Receive hd) out =
          ok (some (.Received hd (some hl)), { s with rows := back (some { s0 with rx := q' }) },
            out2) := by
        simp [Udp.call, hrm, hrec]
      set s1 : Socket M P := { s0 with rx := q' } with hs1def
      obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows hd s0 back hrm s1
      have hpn : handlePort ups hd = portOfSock s0 := by rw [h0.handle]; simp [hp0]
      have hfil := hheld hp0
      rw [List.map_cons] at hfil
      obtain ⟨pre, post, hheldSplit, hpre, hhead, hpost⟩ :=
        filter_head (fun h => decide (h.port = portOfSock s0)) q.host.held
          (heldOfEntry s0 pay.val m) (rest.map (heldOfEntry s0 pay.val)) hfil
      have hheadp : (heldOfEntry s0 pay.val m).port = handlePort ups hd := by
        rw [hpn]; exact of_decide_eq_true hhead
      have hother : ∀ j sj, j.val < n.val → rowsI.row s.rows j = ok (some sj) → sj.port ≠ 0#u16 →
          j ≠ hd → portOfSock sj ≠ portOfSock s0 := by
        intro j sj hj hsj hpj e he
        exact hs.apart j hd sj s0 hj hn hsj hro hpj hp0 e (by rw [he]; exact overlaps_refl _)
      refine ⟨_, _, _, hcall, some (heldOf hl out2.val), { q.host with held := pre ++ post },
        ⟨pre ++ post, ⟨pre, post, by rw [hheldEq]; exact hheldSplit, by rw [hheldEq]; exact hheadp,
          rfl⟩, rfl⟩, rfl, ?_⟩
      refine ⟨hs.config, by rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows =
          back (some s1) from rfl, hcnt, hs.count], ?_, hs.nodup, ?_, ?_, ?_, ?_⟩
      · intro p
        rw [hs.ports p]
        constructor
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          by_cases e : j = hd
          · subst e
            rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            exact ⟨j, s1, hn, by rw [hrow']; simp, hp0, rfl⟩
          · exact ⟨j, sj, hj, by rw [hrow', ite_eq_right e]; exact hsj, hpj, rfl⟩
        · rintro ⟨j, sj, hj, hsj, hpj, rfl⟩
          rw [hrow'] at hsj
          by_cases e : j = hd
          · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            exact ⟨j, s0, hn, hro, hp0, rfl⟩
          · rw [ite_eq_right e] at hsj
            exact ⟨j, sj, hj, hsj, hpj, rfl⟩
      · intro i j si sj hi hj hsi hsj hpi hpj hij
        rw [hrow'] at hsi hsj
        by_cases ei : i = hd
        · subst ei; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          rw [ite_eq_right (Ne.symm hij)] at hsj
          exact hs.apart i j s0 sj hi hj hro hsj hp0 hpj hij
        · rw [ite_eq_right ei] at hsi
          by_cases ej : j = hd
          · subst ej; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            exact hs.apart i j si s0 hi hj hsi hro hpi hp0 hij
          · rw [ite_eq_right ej] at hsj
            exact hs.apart i j si sj hi hj hsi hsj hpi hpj hij
      · intro h hm
        apply hs.heldPorts h
        rw [hheldSplit]
        rcases List.mem_append.1 hm with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      · refine ⟨g, fun j sj hj hsj => ?_, fun j hj hsj => ?_, hperm⟩
        · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1) from rfl,
            hrow'] at hsj
          by_cases e : j = hd
          · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
            refine ⟨by rw [hup]; exact h0.handle, ⟨rest, met, pay, hv', hcap,
              fun m' hm' => hdg m' (List.mem_cons_of_mem _ hm'), fun h => absurd h hp0, fun _ => ?_⟩,
              h0.tx⟩
            show (pre ++ post).filter (fun h => decide (h.port = portOfSock s0)) =
              rest.map (heldOfEntry s0 pay.val)
            rw [List.filter_append, List.filter_eq_nil_iff.2 (fun x hx => by
              simp [hpre x hx]), List.nil_append, hpost]
          · rw [ite_eq_right e] at hsj
            have hr := hg j sj hj hsj
            refine ⟨by rw [hup]; exact hr.handle, ?_, hr.tx⟩
            obtain ⟨es', met', pay', hv'', hcap', hdg', hes0', hheld'⟩ := hr.rx
            refine ⟨es', met', pay', hv'', hcap', hdg', hes0', fun hpj => ?_⟩
            show (pre ++ post).filter (fun h => decide (h.port = portOfSock sj)) = _
            have h1 := hheld' hpj
            rw [hheldSplit, List.filter_append, List.filter_cons_of_neg (by
              have hne := hother j sj hj hsj hpj e
              show ¬ (decide ((heldOfEntry s0 pay.val m).port = portOfSock sj) = true)
              simp [heldOfEntry, Ne.symm hne]), ← List.filter_append] at h1
            exact h1
        · rw [show ({ s with rows := back (some s1) } : Udp X M P R).rows = back (some s1) from rfl,
            hrow'] at hsj
          by_cases e : j = hd
          · rw [ite_eq_left e] at hsj; simp at hsj
          · rw [ite_eq_right e] at hsj
            obtain ⟨h1, h2⟩ := hgn j hj hsj
            exact ⟨h1, by rw [hup]; exact h2⟩
      · intro i hi
        rw [hup]; exact hs.far i hi


/-! ## Query -/

/-- The host view configured for `c`: `GET_SRCADDR` returns `c.s4` or `c.s6`
when nonzero; `GET_MAXSIZES` returns `(65515, c.z4)` for IPv4 and
`(65535, c.z6)` for IPv6. -/
def hostAddressesOf (c : Cfg) : List Udp.Host.Address :=
  (if c.s4 = 0#u32 then [] else [toAddress (.V4 (core.num.U32.to_be_bytes c.s4))]) ++
  (if c.s6 = 0#u128 then [] else [toAddress (.V6 (core.num.U128.to_be_bytes c.s6))])

def hostViewOf (c : Cfg) : Udp.Host.HostView where
  addresses := hostAddressesOf c
  services :=
    { getSrcAddr := fun remote _ =>
        if remote.isV4 then
          if c.s4 = 0#u32 then none else some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))
        else
          if c.s6 = 0#u128 then none else some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))
      getMaxSizes := fun _ remote _ =>
        if remote.isV4 then (65515, c.z4.val) else (65535, c.z6.val) }

/-- The send facts configured for `c`: the host's addresses, `GET_SRCADDR`'s
choice, and `MMS_S` for the destination's family. -/
def sendFactsOf (c : Cfg) (req : Udp.Host.SendRequest) : Udp.Host.SendFacts where
  hostAddresses := hostAddressesOf c
  initialization := false
  thisNetworkSource := false
  ownsSourcePort := true
  chosenSource :=
    if req.destination.isV4 then
      if c.s4 = 0#u32 then none else some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))
    else
      if c.s6 = 0#u128 then none else some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))
  mmsS := if req.destination.isV4 then c.z4.val else c.z6.val
  localFragmentation := false

/-- A `GET_SRCADDR` or `GET_MAXSIZES` query is `rfc/udp`'s query rule and keeps
`Sim`. (`ADVISE_DELIVPROB` is not wired down to IP.) -/
theorem query_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) (now : U64)
    (qy : fictionet_interface_datagrams.Query fictionet_core.addresses.Address)
    (hnoAdv : ∀ p l r t, qy ≠ .Advise p l r t) (out : Slice U8) :
    ∃ x s', Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
        (.Query qy) out = ok (x, s', out) ∧
      ∃ r, Udp.Host.Step (Message := Msg) q.host (.query (hostViewOf c) (queryOf qy))
          (.reply r) q.host ∧
        answerUp (x, out) (.result (.reply r)) ∧
        Sim refM refP rowsI c s' q (ups ++ [.answer (x, out)]) n := by
  obtain ⟨hs4, hs6, hz4, hz6⟩ := hs.config
  cases qy with
  | Advise p l r t => exact absurd rfl (hnoAdv p l r t)
  | SrcAddr remote tos =>
    cases remote with
    | V4 a =>
      by_cases h0 : c.s4 = 0#u32
      · refine ⟨some (.Reply (.SrcAddr none)), s, by simp [Udp.call, Udp.query, hs4, h0],
          .srcAddr none, ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
      · refine ⟨some (.Reply (.SrcAddr (some (.V4 (core.num.U32.to_be_bytes c.s4))))), s,
          by simp [Udp.call, Udp.query, fictionet_core.addresses.Address.v4, lift, hs4, h0],
          .srcAddr (some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))),
          ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
    | V6 a =>
      by_cases h0 : c.s6 = 0#u128
      · refine ⟨some (.Reply (.SrcAddr none)), s, by simp [Udp.call, Udp.query, hs6, h0],
          .srcAddr none, ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
      · refine ⟨some (.Reply (.SrcAddr (some (.V6 (core.num.U128.to_be_bytes c.s6))))), s,
          by simp [Udp.call, Udp.query, fictionet_core.addresses.Address.v6, lift, hs6, h0],
          .srcAddr (some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))),
          ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
  | MaxSizes l remote tos =>
    cases remote with
    | V4 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH4_MAX c.z4)), s, by simp [Udp.call, Udp.query, hz4],
        .maxSizes 65515 c.z4.val,
        ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress, Udp.Host.Address.isV4],
          rfl⟩,
        by simp [answerUp, replyOf, UdpLayerSend.length4_val],
        sim_ups hs (fun j => by rw [handlePort_append])⟩
    | V6 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH6_MAX c.z6)), s, by simp [Udp.call, Udp.query, hz6],
        .maxSizes 65535 c.z6.val,
        ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress, Udp.Host.Address.isV4],
          rfl⟩,
        by simp [answerUp, replyOf, UdpLayerSend.length6_val],
        sim_ups hs (fun j => by rw [handlePort_append])⟩


/-! ## Send (queued at the call) -/

theorem perm_flatMap_set {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (hk : k < n) :
    ((List.range n).flatMap (fun i => if i = k then g i ++ [x] else g i)).Perm
      ((List.range n).flatMap g ++ [x]) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_singleton]
    by_cases e : k = m
    · subst e
      have hpre : (List.range k).flatMap (fun i => if i = k then g i ++ [x] else g i) =
          (List.range k).flatMap g := by
        apply List.flatMap_congr
        intro i hi
        rw [List.mem_range] at hi
        simp [show i ≠ k by omega]
      rw [hpre]
      simp [List.append_assoc]
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => e h.symm
      simp only [hne, ↓reduceIte]
      have h1 := (ih hlt).append_right (g m)
      have h2 : List.Perm (((List.range m).flatMap g ++ [x]) ++ g m)
          (((List.range m).flatMap g ++ g m) ++ [x]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ (List.perm_append_comm)
      exact h1.trans h2

/-- `send_loop` pushes the send onto the first row with room. -/
theorem send_loop_spec {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    (dst loc : fictionet_core.addresses.Address) (dport sport : U16) (tos : U8) (ttl : Option U8)
    (data : Slice U8) (n : Usize) :
    ∀ (k : Nat) (at' : Usize) (t : R), n.val - at'.val = k → at'.val ≤ n.val →
      rowsI.count t = ok n →
      (∀ i s, at'.val ≤ i.val → i.val < n.val → rowsI.row t i = ok (some s) →
        ∃ es met pay, View refM refP s.tx es met pay ∧ pay.length + data.length ≤ Usize.max) →
      (∃ i s at0, at'.val ≤ i.val ∧ i.val < n.val ∧ rowsI.row t i = ok (some s) ∧
        Queue.place refM mutM refP mutP s.tx (Slice.len data) = ok (some at0)) →
      ∃ t' j s0 q', Udp.send_loop (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R)
          t dst dport data loc sport tos ttl n at' = ok t' ∧
        rowsI.count t' = ok n ∧ at'.val ≤ j.val ∧ j.val < n.val ∧
        rowsI.row t j = ok (some s0) ∧
        Queue.push refM mutM refP mutP s0.tx loc dst dport (.Outbound sport tos ttl) data = ok (true, q') ∧
        (∀ i, rowsI.row t' i = if i = j then ok (some { s0 with tx := q' }) else rowsI.row t i) := by
  intro k
  induction k with
  | zero =>
    rintro at' t hk hle _ _ ⟨i, -, -, h1, h2, -⟩
    omega
  | succ k ih =>
    intro at' t hk hle hcnt hviews hroom
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 t at'
    rcases o with _ | s0
    · have hback := hRows.2.2 t at' back hrm
      obtain ⟨j, sj, at0, hj1, hj2, hjs, hjp⟩ := hroom
      have hne : j ≠ at' := fun e => by subst e; rw [hro] at hjs; simp at hjs
      have hjgt : at1.val ≤ j.val := by
        have : j.val ≠ at'.val := fun e => hne (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨t', j', s0', q', hloop, hcnt', hj'1, hj'2, hj'r, hj'p, hrows'⟩ :=
        ih at1 t (by omega) (by omega) hcnt
          (fun i s hi1 hi2 hs => hviews i s (by omega) hi2 hs)
          ⟨j, sj, at0, hjgt, hj2, hjs, hjp⟩
      refine ⟨t', j', s0', q', ?_, hcnt', by omega, hj'2, hj'r, hj'p, hrows'⟩
      rw [Udp.send_loop]
      simp [hlt, hrm, hat1, hback, hloop]
    · obtain ⟨es, met, pay, hv, hover⟩ := hviews at' s0 (le_refl _) hltv hro
      obtain ⟨b, q', hpush, hfalse, htrue⟩ :=
        push_tx_view refM mutM refP mutP hM hP hv loc dst dport (.Outbound sport tos ttl) data hover
      cases b
      · obtain ⟨rfl, hplnone⟩ := hfalse rfl
        obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 t at' s0 back hrm s0
        have hsame : ∀ i, rowsI.row (back (some s0)) i = rowsI.row t i := by
          intro i; rw [hrow1]; by_cases e : i = at' <;> simp [e, hro]
        obtain ⟨j, sj, at0, hj1, hj2, hjs, hjp⟩ := hroom
        have hne : j ≠ at' := by
          intro e; subst e
          rw [hro, Result.ok.injEq, Option.some.injEq] at hjs; subst hjs
          rw [hplnone] at hjp; simp at hjp
        have hjgt : at1.val ≤ j.val := by
          have : j.val ≠ at'.val := fun e => hne (UScalar.eq_of_val_eq e)
          omega
        obtain ⟨t', j', s0', q', hloop, hcnt', hj'1, hj'2, hj'r, hj'p, hrows'⟩ :=
          ih at1 (back (some s0)) (by omega) (by omega) (by rw [hcnt1, hcnt])
            (fun i s hi1 hi2 hs => by rw [hsame] at hs; exact hviews i s (by omega) hi2 hs)
            ⟨j, sj, at0, hjgt, hj2, by rw [hsame]; exact hjs, hjp⟩
        refine ⟨t', j', s0', q', ?_, hcnt', by omega, hj'2, by rw [← hsame]; exact hj'r, hj'p,
          fun i => by rw [hrows', hsame]⟩
        rw [Udp.send_loop]
        simp [hlt, hrm, hpush, hat1, hloop]
      · obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 t at' s0 back hrm { s0 with tx := q' }
        refine ⟨back (some { s0 with tx := q' }), at', s0, q', ?_, by rw [hcnt1, hcnt],
          le_refl _, hltv, hro, hpush, hrow1⟩
        rw [Udp.send_loop]
        simp [hlt, hrm, hpush]

/-- A send the layer admits (no IP options, and some socket's send queue has
room) is `rfc/udp`'s `take` event (followed by `.refused .sourceNotLocal` if
the application explicitly named the unspecified address) and keeps `Sim`. -/
theorem send_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (hopt : req.options.length = 0)
    (hroom : ∃ i sock at0, i.val < n.val ∧ rowsI.row s.rows i = ok (some sock) ∧
      Queue.place refM mutM refP mutP sock.tx (Slice.len req.data) = ok (some at0)) :
    ∃ x s', Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
        (.Send req) out = ok (x, s', out) ∧
      answerUp (x, out) (.taken (sendOf req)) ∧
      ((Udp.Host.RunStep (Message := Msg) q (.take (sendOf req))
          { q with sending := q.sending ++ [sendOf req] } ∧
        Sim refM refP rowsI c s' { q with sending := q.sending ++ [sendOf req] }
          (ups ++ [.answer (x, out)]) n) ∨
       (s' = s ∧
        Udp.Host.RunStep (Message := Msg) q (.take (sendOf req))
          { q with sending := q.sending ++ [sendOf req] } ∧
        Udp.Host.RunStep (Message := Msg) { q with sending := q.sending ++ [sendOf req] }
          (.send (sendFactsOf c (sendOf req)) (sendOf req) (.refused .sourceNotLocal)) q ∧
        Sim refM refP rowsI c s' q (ups ++ [.answer (x, out)]) n)) := by
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  -- `req.data.length ≤ Usize.max / 2` because some socket's `tx` queue can place it.
  have hdatalf : req.data.length + req.data.length ≤ Usize.max := by
    obtain ⟨i0, sock0, at0, hi0, hs0, hpl0⟩ := hroom
    obtain ⟨es0, met0, pay0, hv0, -⟩ := (hg i0 sock0 hi0 hs0).tx
    have hst := hv0.start
    have hsp : sock0.tx.len.val ≠ 0 → sock0.tx.start.val < met0.length ∧
        ∀ m ∈ met0.val[sock0.tx.start.val]?, m.offset.val ≤ pay0.length := by
      intro h0
      refine ⟨hst, fun m' hm' => ?_⟩
      have hne : 0 < es0.length := by have := hv0.len; omega
      have h0' := hv0.slots 0 hne
      rw [Nat.add_zero, Nat.mod_eq_of_lt hst, Option.mem_def] at *
      rw [hm', Option.some.injEq] at h0'
      have := UdpRing.layout_bounds hv0.layout (UdpQueue.run es0[0])
        (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩)
      subst h0'; simp only [UdpQueue.run] at this; omega
    -- If `req.data.length ≤ pay0.length`, `hv0.fitsP` gives `2 * req.data.length ≤ Usize.max`.
    by_cases hle : req.data.length ≤ pay0.length
    · have := hv0.fitsP; omega
    · -- Otherwise `Queue.place` on `sock0.tx` cannot return `some at0`.
      have hdl := slice_len_val req.data
      unfold Queue.place at hpl0
      rw [hv0.hpay, hv0.hmeta] at hpl0
      simp only [bind_ok] at hpl0
      split at hpl0
      · simp at hpl0
      · split at hpl0
        · split at hpl0
          · have : (Slice.len req.data).val ≤ (Slice.len pay0).val := by assumption
            rw [hdl, slice_len_val] at this; omega
          · simp at hpl0
        · rename_i hne0
          have h0' : sock0.tx.len.val ≠ 0 := fun e => hne0 (UScalar.eq_of_val_eq (by simpa using e))
          obtain ⟨hst0, hoff0⟩ := hsp h0'
          obtain ⟨m0, hm0, hm0e⟩ := ok_of_spec (Slice.index_usize_spec met0 sock0.tx.start hst0)
          have hmoff : m0.offset.val ≤ pay0.length :=
            hoff0 m0 (by rw [hm0e]; simp [List.getElem?_eq_getElem hst0])
          rw [hm0, bind_ok] at hpl0
          have uadd_split : ∀ (a b : Usize),
              (∃ c, a + b = ok c ∧ c.val = a.val + b.val) ∨ a + b = fail .integerOverflow := by
            intro a b
            by_cases hlt : a.val + b.val ≤ Usize.max
            · obtain ⟨c, hc, hcv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := b) hlt)
              exact Or.inl ⟨c, hc, hcv⟩
            · right
              have hnb : ¬ a.val + b.val < 2 ^ System.Platform.numBits := by
                have hmx : Usize.max + 1 = 2 ^ System.Platform.numBits := by scalar_tac
                omega
              show UScalar.tryMk UScalarTy.Usize (a.val + b.val) = _
              simp [UScalar.tryMk, UScalar.tryMkOpt, hnb, Result.ofOption]
          split at hpl0
          · rcases uadd_split sock0.tx.tail (Slice.len req.data) with ⟨sum, ha, hsum⟩ | ha
            · rw [ha, bind_ok] at hpl0
              split at hpl0
              · have : sum.val ≤ (Slice.len pay0).val := by assumption
                rw [hsum, hdl, slice_len_val] at this; omega
              · split at hpl0
                · have : (Slice.len req.data).val < m0.offset.val := by assumption
                  rw [hdl] at this; omega
                · simp at hpl0
            · rw [ha] at hpl0; simp at hpl0
          · rcases uadd_split sock0.tx.tail (Slice.len req.data) with ⟨sum, ha, hsum⟩ | ha
            · rw [ha, bind_ok] at hpl0
              split at hpl0
              · have : sum.val < m0.offset.val := by assumption
                rw [hsum, hdl] at this; omega
              · simp at hpl0
            · rw [ha] at hpl0; simp at hpl0
  set loc : fictionet_core.addresses.Address := match req.source with
    | some a => a
    | none => match req.destination with
      | .V4 _ => .V4 (Std.Array.repeat 4#usize 0#u8)
      | .V6 _ => .V6 (Std.Array.repeat 16#usize 0#u8) with hlocdef
  have hloc_spec : (match req.source with
      | none => do let l ← unspecified req.destination; ok (none, l)
      | some a => ok (req.source, a)) = ok (req.source, loc) := by
    cases hs' : req.source with
    | some a => simp [hlocdef, hs']
    | none => cases hd' : req.destination <;> simp [hlocdef, hs', hd', unspecified]
  set tos : U8 := match req.tos with | some t => t | none => 0#u8 with htosdef
  have htos_spec : (match req.tos with | none => ok 0#u8 | some t => ok t) = ok tos := by
    cases ht' : req.tos <;> simp [htosdef, ht']
  obtain ⟨t', j, s0, q', hloop, hcnt', -, hjn, hjs0, hpush, hrow'⟩ :=
    send_loop_spec (X := X) refM mutM refP mutP rowsI hM hP hRows req.destination loc req.dst_port
      req.src_port tos req.ttl req.data n n.val 0#usize s.rows (by simp) (by simp) hs.count
      (fun i si _ hi hsi => by
        obtain ⟨es, met, pay, hv, -⟩ := (hg i si hi hsi).tx
        have := hv.fitsP
        exact ⟨es, met, pay, hv, by omega⟩)
      (by obtain ⟨i, si, at0, hi, hsi, hpl⟩ := hroom; exact ⟨i, si, at0, by simp, hi, hsi, hpl⟩)
  set o : fictionet_interface_datagrams.IpSend Unit Unit :=
    { source := loc, destination := req.destination, protocol := PROTOCOL, tos := tos,
      hop_limit := req.ttl, dont_fragment := false, options := (), payload := (),
      receiver_limit := none, initializing := false } with hodef
  have hans : answerUp (some (.Sent (.Sent o req.source)), out) (.taken (sendOf req)) := by
    refine ⟨sendOf req, rfl, rfl, ?_, ?_⟩
    · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
    · cases h : req.ttl <;> simp [hodef, h, sendOf]
  have hup : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Sent o req.source)), out)]) i =
      handlePort ups i := fun i => by rw [handlePort_append]
  have hdu_ex : ∃ du, (match req.source with | none => ok false | some a => is_unspecified a) = ok du := by
    cases req.source with
    | none => exact ⟨false, rfl⟩
    | some a => cases a with
      | V4 x => exact ⟨core.num.U32.from_be_bytes x = 0#u32, by simp [is_unspecified, lift]⟩
      | V6 x => exact ⟨core.num.U128.from_be_bytes x = 0#u128, by simp [is_unspecified, lift]⟩
  obtain ⟨du, hdu⟩ := hdu_ex
  have hunsp : req.source = none → unspecified req.destination = ok loc := fun h => by
    cases hd' : req.destination <;> simp [hlocdef, h, hd', unspecified]
  have hloc1 : ∀ a, req.source = some a → a = loc := fun a h => by simp [hlocdef, h]
  have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
  have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
  cases du
  · -- Not an explicit unspecified source: queued normally.
    have hsend : Udp.send (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s req =
        ok (.Sent o req.source, { s with rows := t' }) := by
      unfold Udp.send
      cases hs' : req.source with
      | none =>
        cases ht' : req.tos with
        | none => simp [hunsp hs', htos0 ht', hs.count, hloop, hodef]
        | some t => simp [hunsp hs', htos1 t ht', hs.count, hloop, hodef]
      | some a =>
        rw [hs'] at hdu
        rw [hloc1 a hs'] at hdu
        cases ht' : req.tos with
        | none => simp [hloc1 a hs', htos0 ht', hdu, hs.count, hloop, hodef]
        | some t => simp [hloc1 a hs', htos1 t ht', hdu, hs.count, hloop, hodef]
    have hcall : Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
        (.Send req) out = ok (some (.Sent (.Sent o req.source)), { s with rows := t' }, out) := by
      simp [Udp.call, hsend]
    have h0 := hg j s0 hjn hjs0
    obtain ⟨es0, met0, pay0, hv0, hfa0⟩ := h0.tx
    have hover0 : pay0.length + req.data.length ≤ Usize.max := by have := hv0.fitsP; omega
    obtain ⟨b, q1, hpush1, -, htrue1⟩ :=
      push_tx_view refM mutM refP mutP hM hP hv0 loc req.destination req.dst_port
        (.Outbound req.src_port tos req.ttl) req.data hover0
    rw [hpush, Result.ok.injEq, Prod.mk.injEq] at hpush1
    obtain ⟨rfl, rfl⟩ := hpush1
    obtain ⟨at', met', pay', hv', hkeep, hread⟩ := htrue1 rfl
    have hsendOf : SendOf pay'.val ⟨loc, req.destination, req.dst_port, at', Slice.len req.data,
        .Outbound req.src_port tos req.ttl⟩ (sendOf req) := by
      refine ⟨⟨req.src_port, tos, req.ttl, rfl, rfl, ?_, ?_⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
      · cases h : req.ttl <;> simp [h, sendOf]
      · rw [hread]; rfl
      · simp [sendOf, List.eq_nil_of_length_eq_zero hopt]
      · intro hnone
        have hsrc : req.source = none := by cases hs : req.source <;> simp [sendOf, hs] at hnone ⊢
        cases hd : req.destination <;> simp [hlocdef, hsrc, hd, Unspec, Std.Array.repeat]
      · intro a hsome
        cases hs : req.source with
        | none => simp [sendOf, hs] at hsome
        | some a0 =>
          simp only [sendOf, hs, Option.map_some, Option.some.injEq] at hsome
          rw [hs] at hdu
          exact ⟨by simp [hlocdef, hs, hsome], by simp [hlocdef, hs, hdu]⟩
    refine ⟨_, _, hcall, hans, Or.inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
    refine ⟨hs.config, by rw [show ({ s with rows := t' } : Udp X M P R).rows = t' from rfl, hcnt'],
        ?_, hs.nodup, ?_, hs.heldPorts, ?_, fun i hi => by rw [hup]; exact hs.far i hi⟩
    · intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        by_cases e : i = j
        · subst e; rw [hjs0, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, { s0 with tx := q' }, hjn, by rw [hrow']; simp, hpi, rfl⟩
        · exact ⟨i, si, hi, by rw [hrow', ite_eq_right e]; exact hsi, hpi, rfl⟩
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        rw [hrow'] at hsi
        by_cases e : i = j
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, s0, hjn, hjs0, hpi, rfl⟩
        · rw [ite_eq_right e] at hsi
          exact ⟨i, si, hi, hsi, hpi, rfl⟩
    · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      rw [hrow'] at hs1 hs2
      by_cases e1 : i1 = j
      · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
        rw [ite_eq_right (Ne.symm hne)] at hs2
        exact hs.apart i1 i2 s0 s2 hi1 hi2 hjs0 hs2 hp1 hp2 hne
      · rw [ite_eq_right e1] at hs1
        by_cases e2 : i2 = j
        · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
          exact hs.apart i1 i2 s1 s0 hi1 hi2 hs1 hjs0 hp1 hp2 hne
        · rw [ite_eq_right e2] at hs2
          exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
    · refine ⟨fun i => if i = j.val then g i ++ [sendOf req] else g i, fun i si hi hsi => ?_,
        fun i hi hsi => ?_, ?_⟩
      · rw [show ({ s with rows := t' } : Udp X M P R).rows = t' from rfl, hrow'] at hsi
        by_cases e : i = j
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          simp only [↓reduceIte]
          refine ⟨by rw [hup]; exact h0.handle, h0.rx, _, met', pay', hv', ?_⟩
          have hkeep_fa : ∀ {l1 : List Meta} {l2 : List Udp.Host.SendRequest},
              List.Forall₂ (SendOf pay0.val) l1 l2 →
              (∀ e ∈ l1, octetsOf pay'.val e = octetsOf pay0.val e) →
              List.Forall₂ (SendOf pay'.val) l1 l2 := by
            intro l1 l2 hfa hk
            induction hfa with
            | nil => exact .nil
            | cons h _ ih =>
              refine .cons ?_ (ih fun e he => hk e (List.mem_cons_of_mem _ he))
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
              exact ⟨h1, h2, h3, by rw [hk _ List.mem_cons_self]; exact h4, h5, h6, h7⟩
          have hfa_app : ∀ {l1 l1' : List Meta} {l2 l2' : List Udp.Host.SendRequest},
              List.Forall₂ (SendOf pay'.val) l1 l2 → List.Forall₂ (SendOf pay'.val) l1' l2' →
              List.Forall₂ (SendOf pay'.val) (l1 ++ l1') (l2 ++ l2') := fun h1 h2 => by
            induction h1 with
            | nil => exact h2
            | cons h _ ih => exact .cons h ih
          exact hfa_app (hkeep_fa hfa0 hkeep) (List.Forall₂.cons hsendOf .nil)
        · have hev : i.val ≠ j.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact row_congr (hg i si hi hsi) rfl (hup i)
      · rw [show ({ s with rows := t' } : Udp X M P R).rows = t' from rfl, hrow'] at hsi
        by_cases e : i = j
        · rw [ite_eq_left e] at hsi; simp at hsi
        · have hev : i.val ≠ j.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hgn i hi hsi
          exact ⟨h1, by rw [hup]; exact h2⟩
      · exact (perm_flatMap_set g n.val j.val (sendOf req) hjn).trans (hperm.append_right _)
  · -- Explicit unspecified source (`Some(0.0.0.0)` or `Some(::)`): dropped immediately
    -- under `rfc/udp`'s `.refused .sourceNotLocal` (RFC 1122 3.2.1.3, 4.1.3.6).
    cases hs' : req.source with
    | none => rw [hs'] at hdu; simp at hdu
    | some a =>
      rw [hs'] at hdu
      have hsend : Udp.send (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s req =
          ok (.Sent o req.source, s) := by
        unfold Udp.send
        have hdu' : is_unspecified loc = ok true := by rw [← hloc1 a hs']; exact hdu
        cases ht' : req.tos with
        | none => simp [hs', hloc1 a hs', htos0 ht', hdu', hodef]
        | some t => simp [hs', hloc1 a hs', htos1 t ht', hdu', hodef]
      have hcall : Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
          (.Send req) out = ok (some (.Sent (.Sent o req.source)), s, out) := by
        simp [Udp.call, hsend]
      have hnotok : ¬ Udp.Host.SourceOk (sendFactsOf c (sendOf req)) (toAddress a) := by
        rintro (⟨hmem, -⟩ | ⟨hi, -⟩)
        · simp only [sendFactsOf, hostAddressesOf, List.mem_append] at hmem
          cases a with
          | V4 x =>
            simp only [is_unspecified, lift, bind_ok, Result.ok.injEq, decide_eq_true_eq] at hdu
            rcases hmem with h4 | h6
            · by_cases h40 : c.s4 = 0#u32
              · simp [h40] at h4
              · simp only [h40, ↓reduceIte, List.mem_singleton] at h4
                have hx := toAddress_inj h4
                cases hx
                rw [from_to_u32] at hdu
                exact h40 hdu
            · by_cases h60 : c.s6 = 0#u128
              · simp [h60] at h6
              · simp only [h60, ↓reduceIte, List.mem_singleton] at h6
                have := toAddress_inj h6; cases this
          | V6 x =>
            simp only [is_unspecified, lift, bind_ok, Result.ok.injEq, decide_eq_true_eq] at hdu
            rcases hmem with h4 | h6
            · by_cases h40 : c.s4 = 0#u32
              · simp [h40] at h4
              · simp only [h40, ↓reduceIte, List.mem_singleton] at h4
                have := toAddress_inj h4; cases this
            · by_cases h60 : c.s6 = 0#u128
              · simp [h60] at h6
              · simp only [h60, ↓reduceIte, List.mem_singleton] at h6
                have hx := toAddress_inj h6
                cases hx
                rw [from_to_u128] at hdu
                exact h60 hdu
        · simp [sendFactsOf] at hi
      refine ⟨_, _, hcall, hans, Or.inr ⟨rfl, ⟨rfl, rfl⟩,
        ⟨⟨q.sending, [], rfl, by simp⟩, ⟨⟨toAddress a, by simp [sendOf, hs'], hnotok⟩, rfl⟩⟩,
        sim_ups hs hup⟩⟩


/-! ## ICMP error reports -/

theorem to_from_u32 (a : Std.Array U8 4#usize) :
    core.num.U32.to_be_bytes (core.num.U32.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u32_to_be_bytes, CodecMeaning.u32_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

theorem to_from_u128 (a : Std.Array U8 16#usize) :
    core.num.U128.to_be_bytes (core.num.U128.from_be_bytes a) = a := by
  apply Std.Array.ext
  rw [CodecMeaning.u128_to_be_bytes, CodecMeaning.u128_from_be_bytes]
  have h := Wire.beBytes_beNat a.val
  rw [a.property] at h
  exact h

/-- An ICMP error IP hands up, read as `rfc/udp`'s `IcmpError`. -/
def icmpOf (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    Udp.Host.IcmpError Msg where
  control :=
    { ipv6 := match e.control.source with | .V4 _ => false | .V6 _ => true
      source := addrOcts e.control.source
      destination := addrOcts e.control.destination
      hopLimit := e.control.hop_limit.val
      fragmentHeader := e.control.fragment_header
      header := octs e.control.header.val
      specDest := e.control.spec_dest.map addrOcts
      bytes := octs e.control.bytes.val }
  protocol := e.protocol.val
  originalHeader := octs e.original_header.val
  quoted := octs e.quoted.val
  message := e.message

theorem quoted_source_loop_spec (h : Slice U8) (h40 : 40 ≤ h.length) :
    ∀ (k : Nat) (i : Usize) (a : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → a.val[j]? = h.val[8 + j]?) →
      ∃ a', quoted_source_loop h a i = ok a' ∧ a'.val = (h.val.drop 8).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i a hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨a, ?_, ?_⟩
    · rw [quoted_source_loop]; simp [hlt]
    · apply List.ext_getElem
      · simp; simp only [Slice.length] at h40; omega
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj1; exact hj1
        have hp := hprev j (by omega)
        have hlen : 8 + j < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
        simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i a hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := add_ok 8#usize i (by scalar_tac)
    have hi1v' : i1.val = 8 + i.val := by simpa using hi1v
    have hi1lt : i1.val < h.length := by omega
    have hidx := index_ok h i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec a i (h.val[i1.val]'hi1lt)
      (by show i.val < a.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < a.val.length := by simp; omega
        have hlen2 : 8 + i.val < h.val.length := by simp only [Slice.length] at h40; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1
        simp only [hi1v']
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [quoted_source_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem quoted_source_spec (v4 : Bool) (h : Slice U8) :
    ∃ o, quoted_source v4 h = ok o ∧
      match o with
      | none => Udp.Host.quotedAddrs v4 (octs h.val) = none
      | some src => ∃ q, Udp.Host.quotedAddrs v4 (octs h.val) = some q ∧
          q.src = addrOcts src ∧ q.isV6 = !v4 ∧
          (v4 = true → ∃ a, src = .V4 a) ∧ (v4 = false → ∃ a, src = .V6 a) := by
  cases v4
  · by_cases h40 : 40 ≤ h.length
    · have h40v : 40 ≤ h.val.length := h40
      have hlt : ¬ Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      obtain ⟨a', hloop, ha'v⟩ := quoted_source_loop_spec h h40 16 0#usize
        (Std.Array.repeat 16#usize 0#u8) rfl (by simp) (fun j hj => by simp at hj)
      have hlen : 40 ≤ (octs h.val).length := by rw [octs_length]; exact h40
      refine ⟨some (.V6 a'), ?_,
        .v6 (((octs h.val).drop 8).take 16) (((octs h.val).drop 24).take 16)
          (by simp; omega) (by simp; omega), ?_, ?_, rfl, (fun c => by cases c), fun _ => ⟨a', rfl⟩⟩
      · unfold quoted_source; simp [hlt, hloop]
      · simp [Udp.Host.quotedAddrs, h40v]
      · simp only [Udp.IpAddrs.src, addrOcts, ha'v, List.map_take, List.map_drop]
    · have h40v : ¬ 40 ≤ h.val.length := h40
      have hlt : Slice.len h < 40#usize := by
        have := slice_len_val h; scalar_tac
      refine ⟨none, ?_, by simp [Udp.Host.quotedAddrs, h40v]⟩
      unfold quoted_source; simp [hlt]
  · by_cases h20 : 20 ≤ h.length
    · have h20v : 20 ≤ h.val.length := h20
      have hlt : ¬ Slice.len h < 20#usize := by
        have := slice_len_val h; scalar_tac
      have h12 : (12#usize).val < h.length := by show 12 < h.length; omega
      have h13 : (13#usize).val < h.length := by show 13 < h.length; omega
      have h14 : (14#usize).val < h.length := by show 14 < h.length; omega
      have h15 : (15#usize).val < h.length := by show 15 < h.length; omega
      set a4 : Std.Array U8 4#usize :=
        Std.Array.make 4#usize [h.val[12]'h12, h.val[13]'h13, h.val[14]'h14, h.val[15]'h15] (by simp)
      refine ⟨some (.V4 a4), ?_,
        .v4 (((octs h.val).drop 12).take 4) (((octs h.val).drop 16).take 4)
          (by simp; omega) (by simp; omega), ?_, ?_, rfl, fun _ => ⟨a4, rfl⟩, (fun c => by cases c)⟩
      · unfold quoted_source
        simp [hlt, index_ok h 12#usize h12, index_ok h 13#usize h13,
          index_ok h 14#usize h14, index_ok h 15#usize h15, a4]
      · simp [Udp.Host.quotedAddrs, h20v]
      · simp only [Udp.IpAddrs.src, addrOcts, a4, Std.Array.make, List.map_take, List.map_drop]
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          simp only [List.getElem_take, List.getElem_drop]
          have hj4 : j < 4 := by simpa using hj2
          rcases j with _ | _ | _ | _ | j
          · simp
          · simp
          · simp
          · simp
          · omega
    · have h20v : ¬ 20 ≤ h.val.length := h20
      have hlt : Slice.len h < 20#usize := by
        have := slice_len_val h; scalar_tac
      refine ⟨none, ?_, by simp [Udp.Host.quotedAddrs, h20v]⟩
      unfold quoted_source; simp [hlt]

theorem zero_checksum_spec (q : Slice U8) :
    zero_checksum q = ok (match octs q.val with
      | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
      | _ => false) := by
  by_cases h8 : 8 ≤ q.length
  · have h8v : 8 ≤ q.val.length := h8
    have hlt : ¬ Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hq⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, q.val = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
      generalize q.val = l at h8v
      rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at h8v; done)
      exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩
    have h6 : Slice.index_usize q 6#usize = ok b6 := by
      rw [index_ok q 6#usize (by show 6 < q.length; omega)]; simp [hq]
    have h7 : Slice.index_usize q 7#usize = ok b7 := by
      rw [index_ok q 7#usize (by show 7 < q.length; omega)]; simp [hq]
    unfold zero_checksum
    simp only [hlt, ↓reduceIte, h6, bind_ok, h7, hq, List.map_cons, Result.ok.injEq]
    have hz : ∀ b : U8, decide (b = 0#u8) = ((⟨b.bv⟩ : UInt8) == 0) := fun b => by
      by_cases h : b = 0#u8
      · subst h; rfl
      · have hne : (⟨b.bv⟩ : UInt8) ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by
          have := congrArg UInt8.toNat e; simpa [UInt8.toNat] using this))
        simp [h, hne]
    simp [hz]
  · have h8v : ¬ 8 ≤ q.val.length := h8
    have hlt : Slice.len q < 8#usize := by have := slice_len_val q; scalar_tac
    unfold zero_checksum
    simp only [hlt, ↓reduceIte, Result.ok.injEq]
    generalize hl : q.val = l
    rw [hl] at h8v
    rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals try rfl
    simp at h8v

theorem sender_loop_spec {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (t : R) (port : U16) (source : fictionet_core.addresses.Address) (n : Usize)
    (hR : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize), n.val - at'.val = k → at'.val ≤ n.val →
      ∃ r, Udp.sender_loop (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R)
          t port source n at' = ok r ∧
        match r with
        | none => ∀ j : Usize, at'.val ≤ j.val → j.val < n.val → ∀ sj,
            rowsI.row t j = ok (some sj) →
            ¬ (sj.port = port ∧ port ≠ 0#u16 ∧ bound_to sj.address source = ok true)
        | some j => at'.val ≤ j.val ∧ j.val < n.val ∧ ∃ sj,
            rowsI.row t j = ok (some sj) ∧ sj.port = port ∧ port ≠ 0#u16 ∧
            bound_to sj.address source = ok true := by
  intro k
  induction k with
  | zero =>
    intro at' hk hle
    have hlt : ¬ at' < n := by scalar_tac
    refine ⟨none, by rw [Udp.sender_loop]; simp [hlt], fun j hj1 hj2 => by omega⟩
  | succ k ih =>
    intro at' hk hle
    have hlt : at' < n := by scalar_tac
    have hltv : at'.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' n hltv
    obtain ⟨o, hro⟩ := hR at'
    rcases o with _ | s0
    · obtain ⟨r, hr, hrm⟩ := ih at1 (by omega) (by omega)
      refine ⟨r, by rw [Udp.sender_loop]; simp [hlt, hro, hat1, hr], ?_⟩
      rcases r with _ | j
      · intro j hj1 hj2 sj hsj
        by_cases e : j = at'
        · subst e; rw [hro] at hsj; simp at hsj
        · exact hrm j (by have : j.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hj2 sj hsj
      · obtain ⟨h1, h2, h3⟩ := hrm
        exact ⟨by omega, h2, h3⟩
    · obtain ⟨b, hb, -⟩ := bound_to_spec s0.address source
      by_cases hhit : ((s0.port = port) && (port != 0#u16)) && b = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hhit
        obtain ⟨⟨hp, h0⟩, rfl⟩ := hhit
        refine ⟨some at', ?_, le_refl _, hltv, s0, hro, hp, h0, hb⟩
        rw [Udp.sender_loop]
        simp [hlt, hro, hb, hp, h0]
      · have hhitF : (((s0.port = port) && (port != 0#u16)) && b) = false := by simpa using hhit
        obtain ⟨r, hr, hrm⟩ := ih at1 (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · rw [Udp.sender_loop]
          simp only [hlt, ↓reduceIte, hro, bind_ok, hb, hhitF, Bool.false_eq_true, hat1, hr]
        · rcases r with _ | j
          · intro j hj1 hj2 sj hsj hmatch
            by_cases e : j = at'
            · subst e
              rw [hro, Result.ok.injEq, Option.some.injEq] at hsj; subst hsj
              obtain ⟨hp, h0, hbt⟩ := hmatch
              rw [hb, Result.ok.injEq] at hbt; subst hbt
              simp [hp, h0] at hhitF
            · exact hrm j (by have : j.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hj2 sj hsj hmatch
          · obtain ⟨h1, h2, h3⟩ := hrm
            exact ⟨by omega, h2, h3⟩

theorem own6_spec {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    {c : Cfg} {s : Udp X M P R} (hs6 : s.source6 = c.s6) (o : Std.Array U8 16#usize) :
    ∃ b, Udp.own6 (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s (.V6 o) = ok b ∧
      (b = true ↔ addrOcts (.V6 o) ∈ (hostAddressesOf c).map Udp.Host.Address.octets) := by
  refine ⟨(c.s6 != 0#u128) && (core.num.U128.from_be_bytes o = c.s6), ?_, ?_⟩
  · unfold Udp.own6; simp [lift, hs6]
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, hostAddressesOf,
      List.map_append, List.mem_append]
    constructor
    · rintro ⟨hne, heq⟩
      right
      simp only [hne, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton]
      show octs o.val = octs (core.num.U128.to_be_bytes c.s6).val
      rw [← heq, to_from_u128]
    · intro hm
      rcases hm with h4 | h6
      · exfalso
        by_cases h40 : c.s4 = 0#u32
        · simp [h40] at h4
        · simp only [h40, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at h4
          have := congrArg List.length h4
          simp [addrOcts, toAddress, Udp.Host.Address.octets] at this
      · by_cases h60 : c.s6 = 0#u128
        · simp [h60] at h6
        · simp only [h60, ↓reduceIte, List.map_cons, List.map_nil, List.mem_singleton] at h6
          refine ⟨h60, ?_⟩
          have ho : o = core.num.U128.to_be_bytes c.s6 :=
            Std.Array.ext _ _ (octs_inj h6)
          rw [ho, from_to_u128]

/-- An ICMP error IP hands up is `rfc/udp`'s `Step` on `.icmp` and leaves the
layer's state unchanged (`Sim` preserved). -/
theorem report_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n)
    (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    ∃ a, Udp.report (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s e = ok a ∧
      ∃ r, Udp.Host.Step (Message := Msg) q.host (.icmp (hostAddressesOf c) (icmpOf e))
          (.icmp r) q.host ∧
        match a with
        | .Done => r = .discarded false
        | .Up (.Icmp _ rp e') => e' = e ∧ r = .passedUp (portOfRec rp) (icmpOf e)
        | _ => False := by
  set v4 : Bool := match e.control.source with | .V4 _ => true | .V6 _ => false with hv4def
  have hv4_spec : (match e.control.source with
      | .V4 _ => ok (e.control.source, true)
      | .V6 _ => ok (e.control.source, false)) = ok (e.control.source, v4) := by
    cases hsrc : e.control.source <;> simp [hv4def, hsrc]
  have hisv4 : (icmpOf e).isV4 = v4 := by
    cases hsrc : e.control.source <;> simp [hv4def, hsrc, icmpOf, Udp.Host.IcmpError.isV4]
  have hoct := octet0_spec e.control.bytes
  have htype : (icmpOf e).type = ⟨(e.control.bytes.val.headD 0#u8).bv⟩ := by
    simp only [icmpOf, Udp.Host.IcmpError.type]
    cases e.control.bytes.val with
    | nil => rfl
    | cons b _ => rfl
  have hsq : (v4 && (e.control.bytes.val.headD 0#u8 = 4#u8)) =
      Udp.Host.sourceQuench (icmpOf e).isV4 (icmpOf e).type := by
    rw [hisv4, htype, Udp.Host.sourceQuench]
    congr 1
    by_cases h4 : e.control.bytes.val.headD 0#u8 = 4#u8
    · rw [h4]; rfl
    · have hne : (⟨(e.control.bytes.val.headD 0#u8).bv⟩ : UInt8) ≠ 4 := fun eq => h4 (UScalar.eq_of_val_eq (by
        have := congrArg UInt8.toNat eq; simpa [UInt8.toNat] using this))
      rw [decide_eq_false h4, beq_eq_false_iff_ne.2 hne]
  by_cases hq4 : (v4 && (e.control.bytes.val.headD 0#u8 = 4#u8)) = true
  · refine ⟨.Done, ?_, .discarded false, ⟨Or.inl (by rw [← hsq]; exact hq4), rfl⟩, rfl⟩
    unfold Udp.report
    cases hsrc : e.control.source <;> simp [hv4def, hsrc, hoct] at hq4 ⊢; simp [hq4]
  have hq4F : (v4 && (e.control.bytes.val.headD 0#u8 = 4#u8)) = false := by simpa using hq4
  have hsqF : Udp.Host.sourceQuench (icmpOf e).isV4 (icmpOf e).type = false := by rw [← hsq]; exact hq4F
  obtain ⟨osrc, hqsrc, hqsrcm⟩ := quoted_source_spec v4 e.original_header
  rcases osrc with _ | source
  · refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      cases hsrc : e.control.source
      · have hv4e : v4 = true := by simp [hv4def, hsrc]
        rw [hv4e] at hq4F hqsrc; simp [hoct, hq4F, hqsrc]
      · have hv4e : v4 = false := by simp [hv4def, hsrc]
        rw [hv4e] at hq4F hqsrc; simp [hoct, hq4F, hqsrc]
    · rintro p _ ⟨_, _, orig, -, -, horig, -⟩
      rw [Udp.Host.IcmpError.original, hisv4] at horig
      change Udp.Host.quotedAddrs v4 (octs e.original_header.val) = some orig at horig
      rw [hqsrcm] at horig; cases horig
  obtain ⟨orig, horig, hsrcOct, hisv6, hv4src, hv6src⟩ := hqsrcm
  have horig_e : (icmpOf e).original = some orig := by
    rw [Udp.Host.IcmpError.original, hisv4]; exact horig
  by_cases h4 : e.quoted.length < 4
  · have hlt4 : Slice.len e.quoted < 4#usize := by have := slice_len_val e.quoted; scalar_tac
    refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      cases hsrc : e.control.source
      · have hv4e : v4 = true := by simp [hv4def, hsrc]
        rw [hv4e] at hq4F hqsrc; simp [hoct, hq4F, hqsrc, hlt4]
      · have hv4e : v4 = false := by simp [hv4def, hsrc]
        rw [hv4e] at hq4F hqsrc; simp [hoct, hq4F, hqsrc, hlt4]
    · rintro p _ ⟨sp, dp, _, hports, -⟩
      simp only [Udp.Host.IcmpError.ports, icmpOf] at hports
      have h4v : e.quoted.val.length < 4 := h4
      generalize e.quoted.val = l at h4v hports
      rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
      all_goals try (simp at hports; done)
      simp at h4v; omega
  have hge4 : 4 ≤ e.quoted.val.length := by show 4 ≤ e.quoted.length; omega
  have hlt4F : ¬ Slice.len e.quoted < 4#usize := by have := slice_len_val e.quoted; scalar_tac
  obtain ⟨q0, q1, q2, q3, qrest, hqv⟩ : ∃ q0 q1 q2 q3 qrest, e.quoted.val = q0 :: q1 :: q2 :: q3 :: qrest := by
    generalize e.quoted.val = l at hge4
    rcases l with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, qrest⟩⟩⟩⟩
    all_goals try (simp at hge4; done)
    exact ⟨q0, q1, q2, q3, qrest, rfl⟩
  have hi0 : Slice.index_usize e.quoted 0#usize = ok q0 := by
    rw [index_ok e.quoted 0#usize (by show 0 < e.quoted.length; omega)]; simp [hqv]
  have hi1 : Slice.index_usize e.quoted 1#usize = ok q1 := by
    rw [index_ok e.quoted 1#usize (by show 1 < e.quoted.length; omega)]; simp [hqv]
  have hq0b : (core.convert.num.FromU16U8.from q0).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z, hz, hzv⟩ := shift8 _ hq0b
  rw [core.convert.num.FromU16U8.from_val_eq] at hzv
  set port : U16 := z ||| core.convert.num.FromU16U8.from q1 with hportdef
  have hportv : port.val = Udp.be16 ⟨q0.bv⟩ ⟨q1.bv⟩ := by
    rw [hportdef, or_low z q1 q0.val hzv, be16_val]
  have heports : (icmpOf e).ports = some (port.val, Udp.be16 ⟨q2.bv⟩ ⟨q3.bv⟩) := by
    simp [Udp.Host.IcmpError.ports, icmpOf, hqv, hportv]
  have hR : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  obtain ⟨sr, hsr, hsrm⟩ := sender_loop_spec (X := X) refM mutM refP mutP rowsI s.rows port source n hR
    n.val 0#usize (by simp) (by simp)
  have hsender : Udp.sender (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s port source =
      ok sr := by
    unfold Udp.sender; simp [hs.count, hsr]
  rcases sr with _ | at'
  · refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inl ?_), rfl⟩, rfl⟩
    · unfold Udp.report
      cases hsrc : e.control.source
      · have hv4e : v4 = true := by simp [hv4def, hsrc]
        rw [hv4e] at hq4F hqsrc
        simp [hoct, hq4F, hqsrc, hlt4F, hi0, hi1, lift, hz, ← hportdef, hsender]
      · have hv4e : v4 = false := by simp [hv4def, hsrc]
        rw [hv4e] at hq4F hqsrc
        simp [hoct, hq4F, hqsrc, hlt4F, hi0, hi1, lift, hz, ← hportdef, hsender]
    · rintro p hpm ⟨sp, dp, orig', hp', hpp, ho', hpa⟩
      rw [heports, Option.some.injEq, Prod.mk.injEq] at hp'
      obtain ⟨rfl, -⟩ := hp'
      rw [horig_e, Option.some.injEq] at ho'; subst ho'
      obtain ⟨i, si, hin, hsi, hsp0, rfl⟩ := (hs.ports p).1 hpm
      have hp_eq : si.port = port := UScalar.eq_of_val_eq hpp
      have hp_ne : port ≠ 0#u16 := by rw [← hp_eq]; exact hsp0
      obtain ⟨bt, hbt, hbtv⟩ := bound_to_spec si.address source
      have hbtT : bt = true := hbtv.2 (by
        rw [← hsrcOct]
        rcases hpa with hpa | hpa
        · left; cases ha : si.address <;> simp [portOfSock, ha] at hpa ⊢
        · right
          have : localOcts si.address = (portOfSock si).address.map Udp.Host.Address.octets :=
            (toAddress_octets si.address).symm
          rw [this, hpa])
      rw [hbtT] at hbt
      exact hsrm i (by simp) hin si hsi ⟨hp_eq, hp_ne, hbt⟩
  · obtain ⟨-, hatn, s', hs'row, hs'p, hp0, hbt⟩ := hsrm
    obtain ⟨b0, hb0, hb0v⟩ := bound_to_spec s'.address source
    rw [hbt, Result.ok.injEq] at hb0; subst hb0
    have hs'p0 : s'.port ≠ 0#u16 := by rw [hs'p]; exact hp0
    have hpmem : portOfSock s' ∈ q.host.ports :=
      (hs.ports (portOfSock s')).2 ⟨at', s', hatn, hs'row, hs'p0, rfl⟩
    have hsent : (portOfSock s').Sent (icmpOf e) := by
      refine ⟨port.val, Udp.be16 ⟨q2.bv⟩ ⟨q3.bv⟩, orig, heports, by simp [portOfSock, hs'p],
        horig_e, ?_⟩
      rcases hb0v.1 rfl with hnone | hsome
      · left; cases ha : s'.address <;> simp [portOfSock, localOcts, ha] at hnone ⊢
      · right
        rw [hsrcOct]
        have : (portOfSock s').address.map Udp.Host.Address.octets = localOcts s'.address :=
          toAddress_octets s'.address
        rw [this, hsome]
    have hzc := zero_checksum_spec e.quoted
    have hzc_eq : (match octs e.quoted.val with
        | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
        | _ => false) = (icmpOf e).zeroChecksum := rfl
    rw [hzc_eq] at hzc
    -- Case split on `v4` to handle `Udp.own6`.
    cases hv4 : v4
    · -- IPv6
      obtain ⟨o6, rfl⟩ := hv6src hv4
      obtain ⟨bown, hown, hownv⟩ := own6_spec (X := X) refM mutM refP mutP rowsI hs.config.2.1 o6
      by_cases hblock : ((!(false : Bool) && (icmpOf e).zeroChecksum) && !bown) = true
      · simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hblock
        obtain ⟨hzcT, hbownF⟩ := hblock
        refine ⟨.Done, ?_, .discarded false, ⟨Or.inr (Or.inr ?_), rfl⟩, rfl⟩
        · unfold Udp.report
          cases hsrc : e.control.source
          · simp [hv4def, hsrc] at hv4
          · rw [hv4] at hq4F hqsrc
            simp [hoct, hq4F, hqsrc, hlt4F, hi0, hi1, lift, hz, ← hportdef, hsender, hzc, hown,
              hzcT, hbownF]
        · intro hact
          simp only [Udp.Host.IcmpActOk, horig_e, Udp.IcmpActAllowed, hisv6, hv4, hzcT,
            Udp.IcmpQuote.Originated, hsrcOct] at hact
          have hmem := (hact rfl trivial trivial).1
          exact absurd (hownv.2 hmem) (by simp [hbownF])
      · have hblockF : ((!(false : Bool) && (icmpOf e).zeroChecksum) && !bown) = false := by
          simpa using hblock
        have hact : Udp.Host.IcmpActOk q.host.ports (hostAddressesOf c) (icmpOf e) := by
          simp only [Udp.Host.IcmpActOk, horig_e, Udp.IcmpActAllowed, Udp.IcmpQuote.Originated]
          intro _ hzcT _
          have hbownT : bown = true := by
            cases bown
            · simp [hzcT] at hblockF
            · rfl
          refine ⟨by rw [hsrcOct]; exact hownv.1 hbownT, portOfSock s', hpmem, ?_⟩
          simp [heports, portOfSock, hs'p]
        have hrp : Socket.receive_port refM mutM refP mutP s' =
            ok ⟨s'.address, s'.port, s'.remote⟩ := rfl
        refine ⟨.Up (.Icmp at' ⟨s'.address, s'.port, s'.remote⟩ e), ?_,
          .passedUp (portOfSock s') (icmpOf e), ⟨⟨rfl, hsqF, hpmem, hsent, hact⟩, rfl⟩, rfl, rfl⟩
        unfold Udp.report
        cases hsrc : e.control.source
        · simp [hv4def, hsrc] at hv4
        · rw [hv4] at hq4F hqsrc
          have hblockF' : ((icmpOf e).zeroChecksum && !bown) = false := by simpa using hblockF
          have hbf : ¬ ((icmpOf e).zeroChecksum = true ∧ bown = false) := by
            intro ⟨h1, h2⟩; simp [h1, h2] at hblockF'
          simp [hoct, hqsrc, hlt4F, hi0, hi1, lift, hz, ← hportdef, hsender, hzc, hown, hbf,
            hs'row, hrp]
          rcases e with ⟨⟨src, dst, hl, fh, hdr, sd, b⟩, pr, oh, qt, msg⟩
          simp only at hsrc; subst hsrc; rfl
    · -- IPv4: `IcmpActOk` holds vacuously (`orig.isV6 = false`).
      obtain ⟨o4, rfl⟩ := hv4src hv4
      have hown : Udp.own6 (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s (.V4 o4) =
          ok false := rfl
      have hact : Udp.Host.IcmpActOk q.host.ports (hostAddressesOf c) (icmpOf e) := by
        simp only [Udp.Host.IcmpActOk, horig_e, Udp.IcmpActAllowed, hisv6, hv4]
        intro h; cases h
      have hrp : Socket.receive_port refM mutM refP mutP s' =
          ok ⟨s'.address, s'.port, s'.remote⟩ := rfl
      refine ⟨.Up (.Icmp at' ⟨s'.address, s'.port, s'.remote⟩ e), ?_,
        .passedUp (portOfSock s') (icmpOf e), ⟨⟨rfl, hsqF, hpmem, hsent, hact⟩, rfl⟩, rfl, rfl⟩
      unfold Udp.report
      cases hsrc : e.control.source
      · rw [hv4] at hq4F hqsrc
        have hne4 : e.control.bytes.val.head?.getD 0#u8 ≠ 4#u8 := by simpa using hq4F
        simp [hoct, hne4, hqsrc, hlt4F, hi0, hi1, lift, hz, ← hportdef, hsender, hzc, hown,
          hs'row, hrp]
        rcases e with ⟨⟨src, dst, hl, fh, hdr, sd, b⟩, pr, oh, qt, msg⟩
        simp only at hsrc; subst hsrc; rfl
      · simp [hv4def, hsrc] at hv4


/-! ## Datagram arrivals (`take` and `arrive`) -/

theorem four_total (p : Slice U8) (k : Usize) (hk : k.val + 4 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.four p k = ok a ∧
      a.val = if k.val + 4 ≤ p.length then (p.val.drop k.val).take 4 else List.replicate 4 0#u8 := by
  by_cases hle : k.val + 4 ≤ p.length
  · obtain ⟨a, ha, hav⟩ := four_spec p k hle
    exact ⟨a, ha, by simp [hle, hav]⟩
  · obtain ⟨i, hi, hiv⟩ := add_ok k 4#usize hk
    have hgt : p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    refine ⟨Std.Array.repeat 4#usize 0#u8, ?_, by simp [hle, Std.Array.repeat]⟩
    unfold fictionet_interface_datagrams.four
    simp [hi, hgt]

theorem sixteen_loop_spec (p : Slice U8) (at' : Usize) (h16 : at'.val + 16 ≤ p.length) :
    ∀ (k : Nat) (i : Usize) (out : Std.Array U8 16#usize), 16 - i.val = k → i.val ≤ 16 →
      (∀ j, j < i.val → out.val[j]? = p.val[at'.val + j]?) →
      ∃ a, fictionet_interface_datagrams.sixteen_loop p at' out i = ok a ∧
        a.val = (p.val.drop at'.val).take 16 := by
  intro k
  induction k with
  | zero =>
    intro i out hk hle hprev
    have hi16 : i.val = 16 := by omega
    have hlt : ¬ i < 16#usize := by scalar_tac
    refine ⟨out, by rw [fictionet_interface_datagrams.sixteen_loop]; simp [hlt], ?_⟩
    apply List.ext_getElem
    · simp; simp only [Slice.length] at h16; omega
    · intro j hj1 hj2
      have hj : j < 16 := by simp at hj1; exact hj1
      have hp := hprev j (by omega)
      have hlen : at'.val + j < p.val.length := by simp only [Slice.length] at h16; omega
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hlen, Option.some.injEq] at hp
      simpa [List.getElem_take, List.getElem_drop] using hp
  | succ k ih =>
    intro i out hk hle hprev
    have hilt : i.val < 16 := by omega
    have hlt : i < 16#usize := by scalar_tac
    have hpmx := p.property
    obtain ⟨i1, hi1, hi1v⟩ := add_ok at' i (by simp only [Slice.length] at h16; scalar_tac)
    have hi1lt : i1.val < p.length := by omega
    have hidx := index_ok p i1 hi1lt
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Std.Array.update_spec out i (p.val[i1.val]'hi1lt)
      (by show i.val < out.val.length; simp; omega))
    obtain ⟨i3, hi3, hi3v⟩ := add_ok i 1#usize (by scalar_tac)
    have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
    obtain ⟨a', hloop, ha'v⟩ := ih i3 a1 (by omega) (by omega) (fun j hj => by
      rw [ha1v, Std.Array.set_val_eq]
      by_cases e : j = i.val
      · subst e
        have hlen1 : i.val < out.val.length := by simp; omega
        have hlen2 : at'.val + i.val < p.val.length := by simp only [Slice.length] at h16; omega
        rw [List.getElem?_set_self (by omega), List.getElem?_eq_getElem hlen2]
        congr 1; simp only [hi1v]
      · rw [List.getElem?_set_ne (by omega)]
        exact hprev j (by omega))
    refine ⟨a', ?_, ha'v⟩
    rw [fictionet_interface_datagrams.sixteen_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hidx, ha1, hi3]
    exact hloop

theorem sixteen_total (p : Slice U8) (k : Usize) (hk : k.val + 16 ≤ Usize.max) :
    ∃ a, fictionet_interface_datagrams.sixteen p k = ok a ∧
      a.val = if k.val + 16 ≤ p.length then (p.val.drop k.val).take 16 else List.replicate 16 0#u8 := by
  obtain ⟨i, hi, hiv⟩ := add_ok k 16#usize hk
  by_cases hle : k.val + 16 ≤ p.length
  · have hng : ¬ p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    obtain ⟨a, ha, hav⟩ := sixteen_loop_spec p k hle 16 0#usize (Std.Array.repeat 16#usize 0#u8)
      rfl (by simp) (fun j hj => by simp at hj)
    refine ⟨a, ?_, by simp [hle, hav]⟩
    unfold fictionet_interface_datagrams.sixteen
    simp [hi, hng, ha]
  · have hgt : p.val.length < i.val := by
      simp only [Slice.length] at hle; simp at hiv; omega
    refine ⟨Std.Array.repeat 16#usize 0#u8, ?_, by simp [hle, Std.Array.repeat]⟩
    unfold fictionet_interface_datagrams.sixteen
    simp [hi, hgt]

/-- IP's datagram record, read as `rfc/udp`'s `Arrival` for every input `dg`. -/
def arrivalOf (dg : fictionet_interface_datagrams.Datagram (Slice U8)) : Udp.Host.Arrival :=
  let v6 : Bool := decide ((dg.packet.val.headD 0#u8).val / 16 = 6)
  let src : Udp.Bytes :=
    if v6 then
      if 24 ≤ dg.packet.length then octs ((dg.packet.val.drop 8).take 16) else List.replicate 16 0
    else
      if 16 ≤ dg.packet.length then octs ((dg.packet.val.drop 12).take 4) else List.replicate 4 0
  let dst : Udp.Bytes :=
    if v6 then
      if 40 ≤ dg.packet.length then octs ((dg.packet.val.drop 24).take 16) else List.replicate 16 0
    else
      if 20 ≤ dg.packet.length then octs ((dg.packet.val.drop 16).take 4) else List.replicate 4 0
  let isGrp4 : Bool :=
    dg.directed_broadcast || decide (dst = [255, 255, 255, 255]) ||
      (decide (224 ≤ (dst.headD 0).toNat) && decide ((dst.headD 0).toNat < 240))
  let sd : Option Udp.Bytes :=
    if v6 then some dst
    else if isGrp4 then
      match dg.specific with
      | .Destination => some dst
      | .Own4 a => some (octs a.val)
      | .Unknown => none
    else some dst
  let bytes : Udp.Bytes :=
    if dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length then
      octs (dg.packet.val.slice dg.start.val dg.end.val)
    else []
  { source := src
    destination := dst
    specificDestination := sd
    bytes := bytes
    options := optionsOf dg
    tos := 0
    replyAllowed := dg.reply_allowed
    directedBroadcast := dg.directed_broadcast
    interfaceAddresses := match sd with | some s => [s] | none => []
    link := match dg.link with
      | .Unicast => .unicast
      | .Multicast => .multicast
      | .Broadcast => .broadcast
    sourceDirectedBroadcast := dg.source_directed_broadcast
    fromOutside := dg.from_outside
    sourceAnycast := dg.source_anycast }

theorem addresses_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst, fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      FromIp src dst (arrivalOf dg) := by
  have hoct : fictionet_interface_datagrams.octet dg.packet 0#usize = ok (dg.packet.val.headD 0#u8) := by
    unfold fictionet_interface_datagrams.octet
    by_cases h0 : 0 < dg.packet.length
    · have hlt : (0#usize) < Slice.len dg.packet := by have := slice_len_val dg.packet; scalar_tac
      simp only [hlt, ↓reduceIte, index_ok dg.packet 0#usize h0, Result.ok.injEq]
      have h0v : 0 < dg.packet.val.length := h0
      have hhd : ∀ (l : List U8) (h : 0 < l.length), l[0]'h = l.headD 0#u8 := fun l h => by
        cases l with | nil => simp at h | cons _ _ => rfl
      exact hhd dg.packet.val h0v
    · have hlt : ¬ (0#usize) < Slice.len dg.packet := by have := slice_len_val dg.packet; scalar_tac
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      have h0v : ¬ 0 < dg.packet.val.length := h0
      cases h : dg.packet.val with
      | nil => rfl
      | cons b _ => simp [h] at h0v
  obtain ⟨sh, hsh, hshv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec (dg.packet.val.headD 0#u8) 4#i32
    (by decide) (by decide))
  have hsh_eq : sh = 6#u8 ↔ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
    constructor
    · intro e; rw [e] at hshv; rw [show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow] at hshv
      simpa using hshv.symm
    · intro e; apply UScalar.eq_of_val_eq
      rw [hshv, show (4#i32).toNat = 4 from rfl, Nat.shiftRight_eq_div_pow]; exact e
  by_cases hv6 : (dg.packet.val.headD 0#u8).val / 16 = 6
  · have hs6 : sh = 6#u8 := hsh_eq.2 hv6
    obtain ⟨a, ha, hav⟩ := sixteen_total dg.packet 8#usize (by scalar_tac)
    obtain ⟨b, hb, hbv⟩ := sixteen_total dg.packet 24#usize (by scalar_tac)
    refine ⟨.V6 a, .V6 b, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
      simp only [hoct, bind_ok, hsh, hs6, ↓reduceIte, ha, hb]
    · simp only [FromIp, arrivalOf, hv6, decide_true, ↓reduceIte, hav, hbv]
      constructor
      · by_cases h : 24 ≤ dg.packet.length <;> simp [h]
      · by_cases h : 40 ≤ dg.packet.length <;> simp [h]
  · have hns6 : sh ≠ 6#u8 := fun e => hv6 (hsh_eq.1 e)
    obtain ⟨a, ha, hav⟩ := four_total dg.packet 12#usize (by scalar_tac)
    obtain ⟨b, hb, hbv⟩ := four_total dg.packet 16#usize (by scalar_tac)
    refine ⟨.V4 a, .V4 b, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.DatagramSharedASliceU8.addresses
      simp only [hoct, bind_ok, hsh, hns6, ↓reduceIte, ha, hb]
    · simp only [FromIp, arrivalOf, hv6, decide_false, Bool.false_eq_true, ↓reduceIte, hav, hbv]
      constructor
      · by_cases h : 16 ≤ dg.packet.length <;> simp [h]
      · by_cases h : 20 ≤ dg.packet.length <;> simp [h]

theorem datagram_total (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ octets, fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok octets ∧
      (arrivalOf dg).bytes = octs octets.val := by
  by_cases h : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.length
  · obtain ⟨s, hs, hsv⟩ := datagram_spec dg dg.packet rfl h.1 h.2
    exact ⟨s, hs, by simp [arrivalOf, h, hsv]⟩
  · have c1 : (UScalar.cast .Usize dg.start).val = dg.start.val := U32.cast_Usize_val_eq _
    have c2 : (UScalar.cast .Usize dg.end).val = dg.end.val := U32.cast_Usize_val_eq _
    have hor : ((UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end) ||
        (UScalar.cast .Usize dg.end > Slice.len dg.packet)) = true := by
      have := slice_len_val dg.packet
      by_cases h1 : dg.start.val ≤ dg.end.val
      · have h2 : dg.packet.length < dg.end.val := by omega
        have : UScalar.cast .Usize dg.end > Slice.len dg.packet := by scalar_tac
        simp [this]
      · have : UScalar.cast .Usize dg.start > UScalar.cast .Usize dg.end := by scalar_tac
        simp [this]
    obtain ⟨t, ht, htv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := 0#usize } : core.ops.range.RangeTo Usize) dg.packet (by simp))
    refine ⟨t, ?_, ?_⟩
    · unfold fictionet_interface_datagrams.DatagramSharedASliceU8.datagram
        fictionet_interface_datagrams.within
      simp only [lift, bind_ok, hor, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, ht]
    · simp [arrivalOf, h, htv, List.slice]

theorem arrivalOf_ipDelivery (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∀ ctx, (arrivalOf dg).ctx {} = some ctx → Udp.IpDelivery ctx := by
  intro ctx hctx
  obtain ⟨src, dst, -, haddr⟩ := addresses_total dg
  obtain ⟨A, hA, hctx'⟩ := arrival_ctx src dst (arrivalOf dg) haddr
  rw [hctx', Option.some.injEq] at hctx
  subst hctx
  show Udp.SpecificDestinationValid _
  cases hAe : A with
  | v6 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hv6 : (dg.packet.val.headD 0#u8).val / 16 = 6 := by
      by_contra hnv6
      have := congrArg List.length haddr.2
      simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at this
      split at this <;> simp at this
      · omega
    simp only [Udp.SpecificDestinationValid, Udp.Host.Arrival.ctxAt, arrivalOf, hv6, decide_true,
      ↓reduceIte]
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    simp only [arrivalOf, hv6, decide_true, ↓reduceIte] at hd_eq
    exact congrArg some hd_eq
  | v4 s' d' hs' hd' =>
    rw [hAe] at hA
    rcases src with x | x <;> rcases dst with y | y <;> simp only [SameIp] at hA
    have hnv6 : ¬ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
      intro hv6
      have := congrArg List.length haddr.2
      simp only [arrivalOf, hv6, decide_true, ↓reduceIte] at this
      split at this <;> simp at this
      · rename_i h40; simp only [Slice.length] at h40; omega
    have hd_eq : (arrivalOf dg).destination = d' := by rw [haddr.2, hA.2]
    have hdlen : d'.length = 4 := hd'
    have hd_raw : (if 20 ≤ dg.packet.length then octs ((dg.packet.val.drop 16).take 4)
        else List.replicate 4 0) = d' := by
      simpa only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] using hd_eq
    change if ((arrivalOf dg).ctxAt {} (.v4 s' d' hs' hd')).destinationIsBroadcast = true ∨
        d' = [255, 255, 255, 255] ∨ (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240) then
      (∃ sd, (arrivalOf dg).specificDestination = some sd ∧ sd.length = 4 ∧
        sd ∈ (arrivalOf dg).interfaceAddresses) ∨
      ((arrivalOf dg).specificDestination = none ∧ (arrivalOf dg).interfaceAddresses = [])
    else (arrivalOf dg).specificDestination = some d'
    split
    · rename_i hgrp
      dsimp only [Udp.Host.Arrival.ctxAt] at hgrp ⊢
      have hgb : (dg.directed_broadcast || decide (d' = [255, 255, 255, 255]) ||
          (decide (224 ≤ (d'.headD 0).toNat) && decide ((d'.headD 0).toNat < 240))) = true := by
        rcases hgrp with h | h | ⟨h1, h2⟩
        · have : dg.directed_broadcast = true := h; simp [this]
        · simp [h]
        · rw [decide_eq_true h1, decide_eq_true h2]; simp
      have hsd : (arrivalOf dg).specificDestination = match dg.specific with
          | .Destination => some d'
          | .Own4 a => some (octs a.val)
          | .Unknown => none := by
        simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte, hd_raw,
          ite_eq_left hgb]
      have hia : (arrivalOf dg).interfaceAddresses = match (arrivalOf dg).specificDestination with
          | some s => [s]
          | none => [] := rfl
      rw [hia, hsd]
      cases dg.specific with
      | Destination => exact Or.inl ⟨d', rfl, hdlen, List.mem_singleton.2 rfl⟩
      | Own4 a => exact Or.inl ⟨octs a.val, rfl, by simp, List.mem_singleton.2 rfl⟩
      | Unknown => exact Or.inr ⟨rfl, rfl⟩
    · rename_i hgrp
      dsimp only [Udp.Host.Arrival.ctxAt] at hgrp ⊢
      have hgb : (dg.directed_broadcast || decide (d' = [255, 255, 255, 255]) ||
          (decide (224 ≤ (d'.headD 0).toNat) && decide ((d'.headD 0).toNat < 240))) = false := by
        have h1 : dg.directed_broadcast = false := by
          cases hdb : dg.directed_broadcast
          · rfl
          · exact absurd (Or.inl hdb) hgrp
        have h2 : d' ≠ [255, 255, 255, 255] := fun e => hgrp (Or.inr (Or.inl e))
        have h3 : ¬ (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240) :=
          fun e => hgrp (Or.inr (Or.inr e))
        rw [h1, decide_eq_false h2]
        by_cases ha : 224 ≤ (d'.headD 0).toNat
        · have hb : ¬ (d'.headD 0).toNat < 240 := fun hb => h3 ⟨ha, hb⟩
          rw [decide_eq_true ha, decide_eq_false hb]; rfl
        · rw [decide_eq_false ha]; rfl
      simp only [arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte, hd_raw]
      rw [hgb]; rfl

/-- For any accepted UDP datagram inside `dg`, its IP options plus UDP data
fit in 65,527 octets (RFC 791 Total Length / RFC 8200 Payload Length). -/
theorem arrivalOf_options_bound (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (hLen : Nat) (h8 : 8 ≤ hLen) (hmax : hLen ≤ 65535) (hfit : hLen ≤ (arrivalOf dg).bytes.length) :
    (optionsOf dg).length + (hLen - 8) ≤ 65527 := by
  set fixed : Nat := if (dg.packet.val.headD 0#u8).val / 16 = 6 then 40 else 20
  by_cases hcond : fixed ≤ dg.start.val ∧ dg.start.val ≤ dg.end.val ∧
      dg.end.val ≤ dg.packet.length ∧ dg.end.val - fixed ≤ 65535
  · rw [ite_eq_left hcond]
    obtain ⟨h1, h2, h3, h4⟩ := hcond
    have hbl : (arrivalOf dg).bytes.length = dg.end.val - dg.start.val := by
      simp only [arrivalOf, h2, h3, and_self, ↓reduceIte, octs_length, List.slice,
        List.length_take, List.length_drop]
      simp only [Slice.length] at h3
      omega
    simp only [octs_length, List.length_take, List.length_drop]
    simp only [Slice.length] at h3
    omega
  · rw [ite_eq_right hcond]
    simp only [List.length_nil, Nat.zero_add]
    omega

/-- A datagram arrival from IP is `rfc/udp`'s `Step` on `.arrival` and keeps
`Sim` (when each receive queue holds at least one maximum-size datagram,
65,527 octets). -/
theorem take_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcap : 65527 ≤ c.cap) {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ a s', Udp.take (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s dg = ok (a, s') ∧
      (∀ pu, a = .Refused pu → pu.datagram = dg) ∧
      ∃ r host', Udp.Host.Step (Message := Msg) q.host (.arrival {} (arrivalOf dg))
          (.arrival r) host' ∧
        (match a with
          | .Done => r ≠ .unclaimed true
          | .Refused _ => r = .unclaimed true
          | _ => False) ∧
        Sim refM refP rowsI c s' { q with host := host' } ups n := by
  set a := arrivalOf dg with hadef
  obtain ⟨src, dst, hends, haddr⟩ := addresses_total dg
  obtain ⟨octets, hbin, hbytes⟩ := datagram_total dg
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  have hdel' : Udp.IpDelivery (a.ctxAt {} A) := arrivalOf_ipDelivery dg _ hctx
  set ctx := a.ctxAt {} A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = [] := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hrf htp octets
  rw [← hbytes] at hm
  have hqself : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  rcases r with dd | e
  · obtain ⟨hdlen, hp, hlo, hoc, hcheck⟩ := hm
    have hdl := slice_len_val dd.octets
    obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := Slice.len dd.octets } : core.ops.range.RangeTo Usize) octets
        (by show (Slice.len dd.octets).val ≤ _; rw [hdl]; exact hdlen))
    have hHlen : dd.octets.length = (spec dd.header).length := by
      have := congrArg List.length hoc
      rw [octs_length, Udp.datagramBytes, List.length_take, hbytes, octs_length] at this
      have h2 := hlo.2
      rw [hbytes, octs_length] at h2
      show dd.octets.val.length = _
      omega
    have hs0eq : s0.val = dd.octets.val := by
      apply octs_inj
      rw [hoc, hs0v, hbytes, Udp.datagramBytes, ← List.map_take]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
      rw [hdl, hHlen]
    obtain ⟨chk, hchk, hcf, hct⟩ := hcheck s0 hs0eq
    cases chk
    · obtain ⟨-, e, he⟩ := hcf rfl
      refine ⟨.Done, s, ?_, (fun _ h => by cases h), .reject e false false, q.host,
        ⟨⟨ctx, hctx, Udp.rejectWithoutLogs he⟩, rfl⟩, (fun h => by cases h), hs⟩
      unfold Udp.take; simp [hends, hbin, hr, hs0, hchk]
    · obtain ⟨sv, hsv, hsvv⟩ := source_invalid_spec src dst dg ctx.addrs hA a.sourceFacts rfl rfl
      have hsvctx : ctx.sourceInvalid = sv := hsvv.symm
      by_cases hst : sv = true
      · subst hst
        refine ⟨.Done, s, ?_, (fun _ h => by cases h), .reject .invalidSource false false, q.host,
          ⟨⟨ctx, hctx, Udp.rejectWithoutLogs hsvctx⟩, rfl⟩, (fun h => by cases h), hs⟩
        unfold Udp.take; simp [hends, hbin, hr, hs0, hchk, hsv]
      have hsf : sv = false := by simpa using hst
      subst hsf
      obtain ⟨-, hacc⟩ := hct rfl hsvctx
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      have hspc_ex : ∃ sp, specific dst dg = ok sp ∧ ctx.specificDestination = sp.map addrOcts := by
        cases dst with
        | V6 y =>
          refine ⟨some (.V6 y), rfl, ?_⟩
          have hd' : Udp.SpecificDestinationValid ctx := hdel'
          rcases src with x | x <;> simp only [FromIp] at haddr
          cases hca : ctx.addrs with
          | v4 _ _ _ _ => rw [hca] at hA; exact False.elim hA
          | v6 _ _ _ _ =>
            rw [hca] at hA
            simp only [Udp.SpecificDestinationValid, hca] at hd'
            rw [hd', ← hA.2]; rfl
        | V4 y =>
          obtain ⟨gb, hgb, hgbv⟩ := group4_spec (core.num.U32.from_be_bytes y)
          rcases src with x | x <;> simp only [FromIp] at haddr
          have hnv6 : ¬ (dg.packet.val.headD 0#u8).val / 16 = 6 := by
            intro hv6
            have := congrArg List.length haddr.2
            simp only [a, arrivalOf, hv6, decide_true, ↓reduceIte] at this
            split at this <;> simp at this
            · rename_i h40; simp only [Slice.length] at h40; omega
          have hy_dst : a.destination = octs y.val := haddr.2
          have hgrp_iff : (gb || dg.directed_broadcast) = true ↔
              (dg.directed_broadcast = true ∨ a.destination = [255, 255, 255, 255] ∨
                (224 ≤ (a.destination.headD 0).toNat ∧ (a.destination.headD 0).toNat < 240)) := by
            rw [hy_dst]
            obtain ⟨b0, b1, b2, b3, hyl⟩ := v4_list y
            have hnum := v4_num y b0 b1 b2 b3 hyl
            have hb0 : b0.val < 256 := b0.bv.isLt
            have hb1 : b1.val < 256 := b1.bv.isLt
            have hb2 : b2.val < 256 := b2.bv.isLt
            have hb3 : b3.val < 256 := b3.bv.isLt
            simp only [Bool.or_eq_true, hgbv, hyl, List.map_cons, List.map_nil, List.headD_cons,
              List.cons.injEq, and_true, tn]
            constructor
            · rintro ((h1 | h2) | h3)
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨(ueq b0 255).2 (show b0.val = 255 by omega),
                  (ueq b1 255).2 (show b1.val = 255 by omega),
                  (ueq b2 255).2 (show b2.val = 255 by omega),
                  (ueq b3 255).2 (show b3.val = 255 by omega)⟩)
              · exact Or.inl h3
            · rintro (h3 | ⟨c0, c1, c2, c3⟩ | ⟨h1, h2⟩)
              · exact Or.inr h3
              · have d0 : b0.val = 255 := (ueq b0 255).1 c0
                have d1 : b1.val = 255 := (ueq b1 255).1 c1
                have d2 : b2.val = 255 := (ueq b2 255).1 c2
                have d3 : b3.val = 255 := (ueq b3 255).1 c3
                exact Or.inl (Or.inr (by omega))
              · exact Or.inl (Or.inl (by omega))
          by_cases hgrp : (gb || dg.directed_broadcast) = true
          · refine ⟨match dg.specific with
              | .Destination => some (.V4 y)
              | .Own4 z => some (.V4 z)
              | .Unknown => none, ?_, ?_⟩
            · unfold specific; simp only [lift, bind_ok, hgb, hgrp, ↓reduceIte]
              rcases dg.specific <;> rfl
            · show a.specificDestination = _
              have hgb2 : (dg.directed_broadcast || decide (a.destination = [255, 255, 255, 255]) ||
                  (decide (224 ≤ (a.destination.headD 0).toNat) &&
                   decide ((a.destination.headD 0).toNat < 240))) = true := by
                rcases hgrp_iff.1 hgrp with h | h | ⟨h1, h2⟩
                · simp [h]
                · simp [h]
                · rw [decide_eq_true h1, decide_eq_true h2]; simp
              simp only [a, arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hgb2 ⊢
              rw [ite_eq_left hgb2]
              rcases dg.specific with _ | z | _
              · exact congrArg some (by
                  simp only [a, arrivalOf, hnv6, decide_false, Bool.false_eq_true, ↓reduceIte] at hy_dst
                  exact hy_dst)
              · rfl
              · rfl
          · have hgrpF : (gb || dg.directed_broadcast) = false := by simpa using hgrp
            refine ⟨some (.V4 y), ?_, ?_⟩
            · unfold specific; simp only [lift, bind_ok, hgb, hgrpF, Bool.false_eq_true, ↓reduceIte]
            · have hd' : Udp.SpecificDestinationValid ctx := hdel'
              cases hca : ctx.addrs with
              | v6 _ _ _ _ => rw [hca] at hA; exact False.elim hA
              | v4 _ d' _ _ =>
                rw [hca] at hA
                have hd2 : a.destination = d' := by rw [hy_dst, hA.2]
                have hnotg : ¬ (ctx.destinationIsBroadcast = true ∨ d' = [255, 255, 255, 255] ∨
                    (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240)) := fun h =>
                  hgrp (hgrp_iff.2 (by rw [hd2]; exact h))
                simp only [Udp.SpecificDestinationValid, hca, ite_eq_right hnotg] at hd'
                rw [hd', ← hA.2]; rfl
      obtain ⟨sp, hspc, hsd⟩ := hspc_ex
      obtain ⟨fr, hfr, hfm⟩ := find_loop_spec (X := X) refM mutM refP mutP rowsI s.rows port sp src
        sport n hrow n.val 0#usize (by simp)
      have hfind : Udp.find ⟨refM, mutM, refP, mutP, rowsI⟩ s port sp src sport = ok fr := by
        unfold Udp.find; simp [hs.count, hfr]
      let D : Udp.Delivered := ⟨Udp.replyPort H.srcPort, H.dstPort,
        Udp.datagramData a.bytes H, ctx.addrs,
        if H.checksum = 0 then false else true, ctx.specificDestination⟩
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel'
      have hDsrc : D.addrs.src = addrOcts src := sameIp_src hA
      have hDsp : D.srcPort = Udp.replyPort sport.val := rfl
      rcases fr with _ | j
      · have hun : ∀ p ∈ q.host.ports, ¬ p.Receives D := by
          intro p hpm hrc
          obtain ⟨i, si, hin, hsi, hs0', rfl⟩ := (hs.ports p).1 hpm
          have hpa : (portOfSock si).address.map Udp.Host.Address.octets = localOcts si.address :=
            toAddress_octets si.address
          have := (receives_iff ctx si sp hsd src sport (portOfSock si) port D rfl rfl hDsrc hDsp
            rfl rfl hpa hs0').1 hrc
          exact hfm i (by simp) hin si hsi this
        obtain ⟨u, hu, huv⟩ := unanswerable_spec src dst dg ctx.addrs hA a rfl rfl rfl rfl
        by_cases hut : u = true
        · subst hut
          refine ⟨.Done, s, ?_, (fun _ h => by cases h), .unclaimed false, q.host,
            ⟨⟨ctx, hctx, ⟨D, hD, hun⟩, fun h => by cases h⟩, rfl⟩, (fun h => by cases h), hs⟩
          unfold Udp.take
          simp [hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, hu]
        · have huf : u = false := by simpa using hut
          subst huf
          have hnf : ¬ Udp.Host.IcmpErrorForbidden a ctx.addrs := fun h => by
            have := huv.2 h; cases this
          refine ⟨.Refused { datagram := dg }, s, ?_, (fun pu h => by cases h; rfl),
            .unclaimed true, q.host, ⟨⟨ctx, hctx, ⟨D, hD, hun⟩, fun _ => hnf⟩, rfl⟩, rfl, hs⟩
          unfold Udp.take
          simp [hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, hu]
      · -- Matched socket `j`.
        obtain ⟨-, hjn, sj, hsj, hT⟩ := hfm
        obtain ⟨o', back, hrow', hrm⟩ := hRows.1.1 s.rows j
        rw [hsj, Result.ok.injEq] at hrow'; subst hrow'
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        have hrj := hg j sj hjn hsj
        obtain ⟨es, met, pay, hv, hpaycap, hdg, hes0, hheld⟩ := hrj.rx
        have hHmax : (spec dd.header).length ≤ Udp.maxLength := by
          have hlt16 : (core.num.U16.from_be_bytes dd.header.length).val < 65536 :=
            (core.num.U16.from_be_bytes dd.header.length).bv.isLt
          show (core.num.U16.from_be_bytes dd.header.length).val ≤ 65535; omega
        have h8 : Udp.headerLen ≤ (spec dd.header).length := hlo.1
        have hoctl : (spec dd.header).length ≤ octets.length := by
          have := hlo.2; rw [hbytes, octs_length] at this; exact this
        obtain ⟨s2, hs2, hs2v, hs2l⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
            ({ start := HEADER, «end» := Slice.len dd.octets } : core.ops.range.Range Usize) octets
            (by show HEADER.val ≤ (Slice.len dd.octets).val; rw [hdl, hHlen]; simp only [HEADER]; exact h8)
            (by show (Slice.len dd.octets).val ≤ octets.length; rw [hdl, hHlen]; exact hoctl))
        have hs2len : s2.length = (spec dd.header).length - 8 := by
          rw [hs2l]; show (Slice.len dd.octets).val - HEADER.val = _; rw [hdl, hHlen]; simp only [HEADER]; rfl
        have hs2data : octs s2.val = D.data := by
          show _ = Udp.datagramData a.bytes H
          rw [hs2v, hbytes, Udp.datagramData, Udp.datagramBytes]
          simp only [List.slice, ← List.map_take, ← List.map_drop]
          show _ = List.map _ (List.drop 8 (List.take (core.num.U16.from_be_bytes dd.header.length).val
            octets.val))
          congr 1; rw [List.drop_take, hdl, hHlen]; simp only [HEADER]; rfl
        obtain ⟨opts, hopts, hoptsv⟩ := options_in_spec dg
        have hoptl : opts.length = (optionsOf dg).length := by rw [← hoptsv, octs_length]
        have hsum_fit : opts.length + s2.length ≤ pay.length := by
          have hbound := arrivalOf_options_bound dg (spec dd.header).length h8 hHmax
            (by rw [hbytes, octs_length]; exact hoctl)
          omega
        obtain ⟨ch, hcs, hcsv⟩ := checksummed_spec octets H (by rw [← hbytes]; exact hp)
        set m0 : Meta := ⟨dst, src, sport, 0#usize, 0#usize, .Datagram sp ch (Slice.len opts)⟩ with hm0def
        obtain ⟨b, q', hpush, hfalse, htrue⟩ := push_view refM mutM refP mutP hM hP hv m0 opts s2
        have hsj0 : sj.port ≠ 0#u16 := by rw [hT.1]; exact hT.2.1
        set p := portOfSock sj with hpdef
        have hpa : p.address.map Udp.Host.Address.octets = localOcts sj.address :=
          toAddress_octets sj.address
        have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨j, sj, hjn, hsj, hsj0, rfl⟩
        have hrecv : p.Receives D :=
          (receives_iff ctx sj sp hsd src sport p port D rfl rfl hDsrc hDsp rfl rfl hpa hsj0).2 hT
        have htake : Udp.take ⟨refM, mutM, refP, mutP, rowsI⟩ s dg =
            ok (.Done, { s with rows := back (some { sj with rx := q' }) }) := by
          unfold Udp.take
          simp [hends, hbin, hr, hs0, hchk, hsv, fictionet_pz.byteorder.U16.get, ← hportdef,
            ← hsportdef, hspc, hfind, hrm, hs2, hopts, hcs, ← hm0def, hpush]
        cases b
        · -- Receive buffer full: `es ≠ []`, so `q.host.Waiting p` and `lost`.
          obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hes_ne : es ≠ [] := by
            rcases hfull with h1 | h2
            · exact h1
            · omega
          have hwait : q.host.Waiting p := by
            have hf := hheld hsj0
            cases es with
            | nil => exact absurd rfl hes_ne
            | cons e0 _ =>
              have hmem : heldOfEntry sj pay.val e0 ∈
                  q.host.held.filter (fun h => decide (h.port = p)) := by
                rw [hf]; exact List.mem_cons_self
              rw [List.mem_filter] at hmem
              exact ⟨_, hmem.1, of_decide_eq_true hmem.2⟩
          obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows j sj back hrm sj
          have hsame : ∀ i, rowsI.row (back (some sj)) i = rowsI.row s.rows i := by
            intro i; rw [hrow']; by_cases e : i = j <;> simp [e, hsj]
          refine ⟨.Done, _, htake, (fun _ h => by cases h), .lost p D, q.host,
            ⟨⟨ctx, hctx, hD, hpmem, hrecv, hwait⟩, rfl⟩, (fun h => by cases h), ?_⟩
          refine ⟨hs.config, by rw [show ({ s with rows := back (some sj) } : Udp X M P R).rows =
              back (some sj) from rfl, hcnt, hs.count],
            fun p' => by rw [hs.ports p']; simp [hsame], hs.nodup,
            fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2,
            hs.heldPorts,
            ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact hg i si hi hsi,
              fun i hi hsi => by rw [hsame] at hsi; exact hgn i hi hsi, hperm⟩, hs.far⟩
        · -- Delivered into `sj.rx`: `Sim` holds with `q.host.held ++ [⟨p, D, a.options, none⟩]`.
          obtain ⟨at', len, met', pay', hlenv, hpaylen, hv', hkeep, hread⟩ := htrue rfl
          set m1 : Meta := { m0 with offset := at', len := len } with hm1def
          set sj1 : Socket M P := { sj with rx := q' } with hsj1def
          obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows j sj back hrm sj1
          have hDaddrs : ipPair src dst = ctx.addrs := by
            cases hca : ctx.addrs <;> rw [hca] at hA <;>
              rcases src with _ | _ <;> rcases dst with _ | _ <;>
              simp only [SameIp, ipPair] at hA ⊢
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
          have hnew_held : heldOfEntry sj1 pay'.val m1 = ⟨p, D, a.options, none⟩ := by
            have hkl : optLen m1 = opts.length := by
              simp [optLen, m1, m0, slice_len_val]
            simp only [heldOfEntry, hkl, hread, List.drop_left, List.take_left, hs2data, m1, m0]
            have hopt_eq : octs opts.val = a.options := hoptsv
            rw [hopt_eq]
            refine congrArg (fun d' => (⟨p, d', a.options, none⟩ : Udp.Host.Held)) ?_
            dsimp only [D]
            rw [hDaddrs, ← hsd]
            have hdstp : sj.port.val = H.dstPort := congrArg UScalar.val hT.1
            rw [hdstp]
            cases ch <;> by_cases hz : H.checksum = 0
            · exact absurd (hcsv.1 rfl) (by simp [hz])
            · simp [hz]; rfl
            · simp [hz]; rfl
            · exact absurd (hcsv.2 hz) (by simp)
          have hother : ∀ i si, i.val < n.val → rowsI.row s.rows i = ok (some si) →
              si.port ≠ 0#u16 → i ≠ j → portOfSock si ≠ p := by
            intro i si hi hsi hpi e he
            exact hs.apart i j si sj hi hjn hsi hsj hpi hsj0 e (by rw [he]; exact overlaps_refl _)
          refine ⟨.Done, _, htake, (fun _ h => by cases h), .deliver p D a.options none,
            { q.host with held := q.host.held ++ [⟨p, D, a.options, none⟩] },
            ⟨⟨ctx, hctx, hD, hpmem, hrecv, rfl, Or.inl rfl⟩, rfl⟩, (fun h => by cases h), ?_⟩
          refine ⟨hs.config, by rw [show ({ s with rows := back (some sj1) } : Udp X M P R).rows =
              back (some sj1) from rfl, hcnt, hs.count], ?_, hs.nodup, ?_, ?_, ?_, hs.far⟩
          · intro p'
            rw [hs.ports p']
            constructor
            · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
              by_cases e : i = j
              · subst e; rw [hsj, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj1, hjn, by rw [hrow']; simp, hpi, rfl⟩
              · exact ⟨i, si, hi, by rw [hrow', ite_eq_right e]; exact hsi, hpi, rfl⟩
            · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
              rw [hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj, hjn, hsj, hpi, rfl⟩
              · rw [ite_eq_right e] at hsi; exact ⟨i, si, hi, hsi, hpi, rfl⟩
          · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
            rw [hrow'] at hs1 hs2
            by_cases e1 : i1 = j
            · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
              rw [ite_eq_right (Ne.symm hne)] at hs2
              exact hs.apart i1 i2 sj s2 hi1 hi2 hsj hs2 hp1 hp2 hne
            · rw [ite_eq_right e1] at hs1
              by_cases e2 : i2 = j
              · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
                exact hs.apart i1 i2 s1 sj hi1 hi2 hs1 hsj hp1 hp2 hne
              · rw [ite_eq_right e2] at hs2
                exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
          · intro h hm
            rcases List.mem_append.1 hm with h1 | h2
            · exact hs.heldPorts h h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpmem
          · refine ⟨g, fun i si hi hsi => ?_, fun i hi hsi => ?_, hperm⟩
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                refine ⟨hrj.handle, ⟨es ++ [m1], met', pay', hv', by rw [hpaylen]; exact hpaycap,
                  ?_, fun h => absurd h hsj0, fun _ => ?_⟩, hrj.tx⟩
                · intro m' hm'
                  rcases List.mem_append.1 hm' with h1 | h2
                  · exact hdg m' h1
                  · rw [List.mem_singleton] at h2; subst h2
                    exact ⟨sp, ch, Slice.len opts, rfl, by rw [slice_len_val, hlenv]; omega⟩
                · show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                    (fun h => decide (h.port = p)) = (es ++ [m1]).map (heldOfEntry sj1 pay'.val)
                  rw [List.filter_append, List.map_append, List.map_singleton, hnew_held,
                    hheld hsj0]
                  simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
                  congr 1
                  apply List.map_congr_left
                  intro e' he'
                  simp only [heldOfEntry, sj1, portOfSock, hkeep e' he']
              · rw [ite_eq_right e] at hsi
                have hri := hg i si hi hsi
                refine ⟨hri.handle, ?_, hri.tx⟩
                obtain ⟨es', met'', pay'', hv'', hcap'', hdg'', hes0'', hheld''⟩ := hri.rx
                refine ⟨es', met'', pay'', hv'', hcap'', hdg'', hes0'', fun hpi => ?_⟩
                show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                  (fun h => decide (h.port = portOfSock si)) = _
                rw [List.filter_append, hheld'' hpi]
                have hne := hother i si hi hsi hpi e
                simp [Ne.symm hne]
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · rw [ite_eq_left e] at hsi; simp at hsi
              · rw [ite_eq_right e] at hsi; exact hgn i hi hsi
  · obtain ⟨-, e', he'⟩ := hm
    refine ⟨.Done, s, ?_, (fun _ h => by cases h), .reject e' false false, q.host,
      ⟨⟨ctx, hctx, Udp.rejectWithoutLogs he'⟩, rfl⟩, (fun h => by cases h), hs⟩
    unfold Udp.take; simp [hends, hbin, hr]

/-- A path MTU notice IP hands up, read as `rfc/udp`'s `PathNotice`. -/
def pathNoticeOf (n : fictionet_interface_datagrams.PathNotice) : Udp.Host.PathNotice :=
  ⟨toAddress n.source, toAddress n.destination, n.tos.val, n.mtu.val⟩

/-- What IP hands UDP, read as `rfc/udp`'s `FromIp`. -/
def belowOf : Took Bl Nr → Udp.Host.FromIp Msg
  | .never _ => .sendError
  | .record (.Upward (.Transport _ dg)) => .arrival (arrivalOf dg)
  | .record (.Upward (.Error _ e)) => .icmp (icmpOf e)
  | .record (.PathMtu _ n) => .pathMtu (pathNoticeOf n)
  | .record (.ProbeDue _ n) => .probeDue (pathNoticeOf n)
  | .record _ => .sendError

/-- What UDP hands up stands for this `rfc/udp` `Up`. -/
def upRel : Up' → Udp.Host.Up Msg → Prop
  | .record (.Icmp _ rp e), u => u = .result (.icmp (.passedUp (portOfRec rp) (icmpOf e)))
  | .answer a, u => answerUp a u
  | _, _ => False

/-- What UDP hands down stands for this `rfc/udp` `ToIp`. -/
def downRel : Item Rd Rf → Udp.Host.ToIp → Prop
  | .unit rq octets, .send o =>
      o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
      o.source = addrOcts rq.source ∧
      o.destination = addrOcts rq.destination ∧
      o.protocol = rq.protocol.val ∧
      o.tos = rq.tos.val ∧
      o.hopLimit = rq.hop_limit.map (·.val) ∧
      o.dontFragment = rq.dont_fragment ∧
      o.options = [] ∧
      o.payload = octs octets ∧
      rq.payload.val = octets.length
  | .request rq, .send o =>
      o.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
      o.source = addrOcts rq.source ∧
      o.destination = addrOcts rq.destination ∧
      o.protocol = rq.protocol.val ∧
      o.tos = rq.tos.val ∧
      o.hopLimit = rq.hop_limit.map (·.val) ∧
      o.dontFragment = rq.dont_fragment ∧
      o.options = [] ∧
      rq.payload.val = o.payload.length
  | .refusal pu, .portUnreachable a => a = arrivalOf pu.datagram
  | _, _ => False

/-- A refusal from UDP holds the datagram IP handed it. -/
def backRel (pu : Rf) (b : Bl) : Prop :=
  ∃ proto, b = .Upward (.Transport proto pu.datagram)

/-- Any arrival from below (`Takes.arrive`) is one `rfc/udp` step, preserves
`Sim`, and hands back its datagram on refusal. -/
theorem arrive_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hM : Lawful refM mutM) (hP : Lawful refP mutP) (hRows : RowsOk rowsI)
    {c : Cfg} (hcap : 65527 ≤ c.cap) {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) (now : U64) (b : Bl)
    (facts : Udp.Host.Facts) (hset : facts.settings = {})
    (hhosts : facts.hostAddresses = hostAddressesOf c) :
    ∃ a s',
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8TransportErrorSharedASliceU8IcmpMessageFromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨refM, mutM, refP, mutP, rowsI⟩).arrive s now b = ok (a, s') ∧
      Hands backRel b a ∧
      ∃ ev q', ev.Factual facts ∧ Udp.Host.RunStep (Message := Msg) q ev q' ∧
        ev.below = [belowOf (.record b)] ∧ ev.above = [] ∧
        List.Forall₂ upRel (match a with | .Up x => [.record x] | _ => []) ev.up ∧
        List.Forall₂ downRel (match a with | .Refused f => [.refusal f] | _ => []) ev.down ∧
        Sim refM refP rowsI c s' q' (ups ++ (match a with | .Up x => [.record x] | _ => [])) n := by
  cases b with
  | Upward u =>
    cases u with
    | Transport proto dg =>
      obtain ⟨a, s', htake, hpu, r, host', hstep, hmatch, hsim⟩ :=
        take_sim refM mutM refP mutP rowsI hM hP hRows hcap hs dg
      refine ⟨a, s', htake, ?_, .step (.arrival {} (arrivalOf dg)) (.arrival r),
        { q with host := host' }, hset.symm, ⟨trivial, hstep, rfl⟩, rfl, rfl, ?_, ?_, ?_⟩
      · cases a with
        | Refused pu => exact ⟨proto, by rw [hpu pu rfl]⟩
        | _ => trivial
      · cases a <;> first | exact .nil | exact False.elim hmatch
      · cases a with
        | Done =>
          cases r with
          | unclaimed b => cases b with
            | true => exact absurd rfl hmatch
            | false => exact .nil
          | _ => exact .nil
        | Refused pu =>
          rw [hmatch]
          exact .cons (show arrivalOf dg = arrivalOf pu.datagram by rw [hpu pu rfl]) .nil
        | Up _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
      · cases a with
        | Done => simpa using hsim
        | Refused _ => simpa using hsim
        | Up _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
    | Error proto te =>
      obtain ⟨a, hrep, r, hstep, hmatch⟩ := report_sim refM mutM refP mutP rowsI hRows hs te
      refine ⟨a, s, by dsimp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8TransportErrorSharedASliceU8IcmpMessageFromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple, Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8TransportErrorSharedASliceU8IcmpMessageFromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive]; simp [hrep],
        ?_, .step (.icmp (hostAddressesOf c) (icmpOf te)) (.icmp r), q, hhosts.symm,
        ⟨trivial, hstep, rfl⟩, rfl, rfl, ?_, ?_, ?_⟩
      · cases a with
        | Done => trivial
        | Up x => trivial
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => rw [hmatch]; exact .nil
        | Up x =>
          cases x with
          | Icmp _ rp e' =>
            obtain ⟨rfl, rfl⟩ := hmatch
            exact .cons rfl .nil
          | _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => rw [hmatch]; exact .nil
        | Up x =>
          cases x with
          | Icmp _ rp e' => obtain ⟨-, rfl⟩ := hmatch; exact .nil
          | _ => exact False.elim hmatch
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
      · cases a with
        | Done => simpa using hs
        | Up x => exact sim_ups hs (fun hd => by rw [handlePort_append])
        | Held => exact False.elim hmatch
        | Refused _ => exact False.elim hmatch
    | None =>
      refine ⟨.Done, s, rfl, trivial, .step .sendError (.sendError .dropped), q, trivial,
        ⟨trivial, rfl, rfl⟩, rfl, rfl, .nil, .nil, by simpa using hs⟩
  | Done _ _ =>
    refine ⟨.Done, s, rfl, trivial, .step .sendError (.sendError .dropped), q, trivial,
      ⟨trivial, rfl, rfl⟩, rfl, rfl, .nil, .nil, by simpa using hs⟩
  | Answer _ _ =>
    refine ⟨.Done, s, rfl, trivial, .step .sendError (.sendError .dropped), q, trivial,
      ⟨trivial, rfl, rfl⟩, rfl, rfl, .nil, .nil, by simpa using hs⟩
  | PathMtu _ pn =>
    refine ⟨.Done, s, rfl, trivial, .step (.pathMtu (pathNoticeOf pn)) (.path .postponed), q,
      trivial, ⟨trivial, rfl, rfl⟩, rfl, rfl, .nil, .nil, by simpa using hs⟩
  | ProbeDue _ pn =>
    refine ⟨.Done, s, rfl, trivial, .step (.probeDue (pathNoticeOf pn)) (.probe .declined), q,
      trivial, ⟨trivial, rfl, rfl⟩, rfl, rfl, .nil, .nil, by simpa using hs⟩
  | RefusedSetting _ _ =>
    refine ⟨.Done, s, rfl, trivial, .step .sendError (.sendError .dropped), q, trivial,
      ⟨trivial, rfl, rfl⟩, rfl, rfl, .nil, .nil, by simpa using hs⟩

/-! ## Prepare, emit, unsent, wake, and recoverability -/

/-- Valid configuration of the UDP layer: each receive queue holds at least
65527 octets (maximum UDP payload), and any configured interface address is
not a group address (RFC 1122 3.2.1.3). -/
def CfgOk (c : Cfg) : Prop :=
  65527 ≤ c.cap ∧
  (c.s4 ≠ 0#u32 → group4 c.s4 = ok false) ∧
  (c.s6 ≠ 0#u128 → group6 c.s6 = ok false)

theorem hostAddr4_not_group {s4 : U32} (h : group4 s4 = ok false) :
    (toAddress (.V4 (core.num.U32.to_be_bytes s4))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V4 (core.num.U32.to_be_bytes s4))
  simp only [lift, bind_ok, from_to_u32] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

theorem hostAddr6_not_group {s6 : U128} (h : group6 s6 = ok false) :
    (toAddress (.V6 (core.num.U128.to_be_bytes s6))).groupAddress = false := by
  obtain ⟨g, hg, hgv⟩ := group_spec (.V6 (core.num.U128.to_be_bytes s6))
  simp only [lift, bind_ok, from_to_u128] at hg
  rw [h, Result.ok.injEq] at hg
  rw [← hgv, ← hg]

/-- `View` determines its entry list and slices uniquely. -/
theorem view_det {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {q : Queue M P}
    {es1 es2 : List Meta} {met1 met2 : Slice Meta} {pay1 pay2 : Slice U8}
    (v1 : View refM refP q es1 met1 pay1) (v2 : View refM refP q es2 met2 pay2) :
    es1 = es2 ∧ met1 = met2 ∧ pay1 = pay2 := by
  have hm : met1 = met2 := by
    have := v1.hmeta.symm.trans v2.hmeta; rwa [Result.ok.injEq] at this
  have hp : pay1 = pay2 := by
    have := v1.hpay.symm.trans v2.hpay; rwa [Result.ok.injEq] at this
  subst hm hp
  refine ⟨List.ext_getElem (by have := v1.len; have := v2.len; omega) fun k hk1 hk2 => ?_, rfl, rfl⟩
  have s1 := v1.slots k hk1
  have s2 := v2.slots k hk2
  rw [s1, Option.some.injEq] at s2
  exact s2

/-- Removing the head of row `k`'s list from `(List.range n).flatMap g`
matches removing that element from any permutation `L`. -/
theorem perm_flatMap_tail {α : Type} (g : Nat → List α) (n k : Nat) (x : α) (rest L : List α)
    (hk : k < n) (hgk : g k = x :: rest) (hperm : ((List.range n).flatMap g).Perm L) :
    ∃ pre post, L = pre ++ x :: post ∧
      ((List.range n).flatMap (fun i => if i = k then rest else g i)).Perm (pre ++ post) := by
  have hstep : ∀ m, k < m →
      ((List.range m).flatMap g).Perm
        (x :: (List.range m).flatMap (fun i => if i = k then rest else g i)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton]
      by_cases e : k = m
      · subst e
        have hpre : (List.range k).flatMap (fun i => if i = k then rest else g i) =
            (List.range k).flatMap g := by
          apply List.flatMap_congr
          intro i hi
          rw [List.mem_range] at hi
          simp [show i ≠ k by omega]
        rw [hpre, hgk]
        simp only [↓reduceIte]
        exact List.perm_middle
      · have hlt : k < m := by omega
        have hne : m ≠ k := fun h => e h.symm
        simp only [hne, ↓reduceIte]
        exact ((ih hlt).append_right (g m)).trans (by simp only [List.cons_append]; exact .refl _)
  have h1 : L.Perm (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)) :=
    hperm.symm.trans (hstep n hk)
  obtain ⟨pre, post, hL⟩ := List.append_of_mem (h1.mem_iff.2 List.mem_cons_self)
  refine ⟨pre, post, hL, ?_⟩
  have h2 : (x :: (List.range n).flatMap (fun i => if i = k then rest else g i)).Perm
      (x :: (pre ++ post)) := by
    rw [hL] at h1
    exact h1.symm.trans List.perm_middle
  exact (List.perm_cons x).1 h2

/-- Popping the oldest send from socket `at'` preserves `Sim` and removes its
`SendRequest` from `q.sending` (for any new `turn'` and `chosen'`). -/
theorem sim_tx_pop {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n)
    {at' : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8} {q' : Queue M P}
    (hatn : at'.val < n.val) (hrow : rowsI.row s.rows at' = ok (some sock))
    (hrm : rowsI.row_mut s.rows at' = ok (some sock, back))
    (hv : View refM refP sock.tx (m :: rest) met pay)
    (hv' : View refM refP q' rest met pay) (turn' chosen' : Usize) :
    ∃ req pre post, SendOf pay.val m req ∧ q.sending = pre ++ req :: post ∧
      Sim refM refP rowsI c
        ({ s with rows := back (some { sock with tx := q' }), turn := turn', chosen := chosen' } :
          Udp X M P R)
        { q with sending := pre ++ post } ups n := by
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hr0 := hg at' sock hatn hrow
  obtain ⟨es0, met0, pay0, hv0, hfa0⟩ := hr0.tx
  obtain ⟨hes, hmet, hpay⟩ := view_det hv0 hv
  rcases hes with rfl; rcases hmet with rfl; rcases hpay with rfl
  generalize hgk : g at'.val = g0 at hfa0
  cases hfa0 with
  | cons hsend hrest =>
    rename_i req grest
    obtain ⟨pre, post, hsplit, hperm'⟩ :=
      perm_flatMap_tail g n.val at'.val req grest q.sending hatn hgk hperm
    set sock1 : Socket M P := { sock with tx := q' } with hsock1
    obtain ⟨hcnt, hrow'⟩ := hRows.1.2 s.rows at' sock back hrm sock1
    refine ⟨req, pre, post, hsend, hsplit, hs.config,
      by show rowsI.count (back (some sock1)) = ok n; rw [hcnt, hs.count],
      ?_, hs.nodup, ?_, hs.heldPorts, ?_, hs.far⟩
    · intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        by_cases e : i = at'
        · subst e; rw [hrow, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, sock1, hatn, (by show rowsI.row (back (some sock1)) i = _; rw [hrow']; simp),
            hpi, rfl⟩
        · exact ⟨i, si, hi, (by show rowsI.row (back (some sock1)) i = _; rw [hrow', ite_eq_right e]; exact hsi), hpi, rfl⟩
      · rintro ⟨i, si, hi, hsi, hpi, rfl⟩
        rw [show ({ s with rows := back (some sock1), turn := turn', chosen := chosen' } :
            Udp X M P R).rows = back (some sock1) from rfl, hrow'] at hsi
        by_cases e : i = at'
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, sock, hatn, hrow, hpi, rfl⟩
        · rw [ite_eq_right e] at hsi; exact ⟨i, si, hi, hsi, hpi, rfl⟩
    · intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      rw [show ({ s with rows := back (some sock1), turn := turn', chosen := chosen' } :
          Udp X M P R).rows = back (some sock1) from rfl, hrow'] at hs1 hs2
      by_cases e1 : i1 = at'
      · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
        rw [ite_eq_right (Ne.symm hne)] at hs2
        exact hs.apart i1 i2 sock s2 hi1 hi2 hrow hs2 hp1 hp2 hne
      · rw [ite_eq_right e1] at hs1
        by_cases e2 : i2 = at'
        · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
          exact hs.apart i1 i2 s1 sock hi1 hi2 hs1 hrow hp1 hp2 hne
        · rw [ite_eq_right e2] at hs2
          exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
    · refine ⟨fun i => if i = at'.val then grest else g i, fun i si hi hsi => ?_,
        fun i hi hsi => ?_, hperm'⟩
      · rw [show ({ s with rows := back (some sock1), turn := turn', chosen := chosen' } :
            Udp X M P R).rows = back (some sock1) from rfl, hrow'] at hsi
        by_cases e : i = at'
        · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          simp only [↓reduceIte]
          exact ⟨hr0.handle, hr0.rx, rest, met0, pay0, hv', hrest⟩
        · have hev : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact row_congr (hg i si hi hsi) rfl rfl
      · rw [show ({ s with rows := back (some sock1), turn := turn', chosen := chosen' } :
            Udp X M P R).rows = back (some sock1) from rfl, hrow'] at hsi
        by_cases e : i = at'
        · rw [ite_eq_left e] at hsi; simp at hsi
        · have hev : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e] at hsi
          simp only [hev, ↓reduceIte]
          exact hgn i hi hsi

/-- An entry `Udp.sendable` rejects has a refusal reason `rfc/udp`'s
`RefusalAllowed` allows under `sendFactsOf c req`. -/
theorem send_unsendable_refusal {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R}
    (hconf : s.source4 = c.s4 ∧ s.source6 = c.s6 ∧ s.size4_max = c.z4 ∧ s.size6_max = c.z6)
    {pay : List U8} {m : Meta} {req : Udp.Host.SendRequest}
    (hsend : SendOf pay m req) (hfit : m.offset.val + m.len.val ≤ pay.length)
    (hfalse : Udp.sendable ⟨refM, mutM, refP, mutP, rowsI⟩ s m = ok false) :
    ∃ reason, Udp.Host.RefusalAllowed (sendFactsOf c req) req reason := by
  obtain ⟨⟨sp, tos, hl, hent, hsp, htos, hhl⟩, hdest, hdp, hdata, hopt, hnone, hsome⟩ := hsend
  obtain ⟨hs4, hs6, hz4, hz6⟩ := hconf
  have hdatalen : req.data.length = m.len.val := by
    rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]
    omega
  have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hdest]; cases m.remote <;> rfl
  rcases unsendable_rfc refM mutM refP mutP rowsI s m hfalse with hsok | hnofit
  · rw [hs4, hs6] at hsok
    cases hsrc : req.source with
    | none =>
      have hunsp := hnone hsrc
      cases hmrem : m.remote with
      | V4 y =>
        cases hmloc : m.local with
        | V6 _ => rw [hmloc, hmrem] at hunsp; exact False.elim hunsp
        | V4 x =>
          rw [hmloc, hmrem] at hunsp hsok
          have hx0 : core.num.U32.from_be_bytes x = 0#u32 := by
            apply UScalar.eq_of_val_eq
            rw [CodecMeaning.u32_from_be_bytes, hunsp]; rfl
          obtain ⟨g, hg, -⟩ := group4_spec c.s4
          unfold source_ok at hsok
          simp only [lift, bind_ok, hg, hx0, decide_true, Bool.true_or, Bool.and_true,
            Result.ok.injEq, Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hsok
          have hc4 : c.s4 = 0#u32 := by
            by_contra hne
            have hg0 := hcfg.2.1 hne
            rw [hg, Result.ok.injEq] at hg0
            rcases hsok with h1 | h2
            · exact hne h1
            · rw [hg0] at h2; cases h2
          exact ⟨.noSourceAddress, hsrc, by simp [sendFactsOf, hfam_dst, hmrem, hc4]⟩
      | V6 y =>
        cases hmloc : m.local with
        | V4 _ => rw [hmloc, hmrem] at hunsp; exact False.elim hunsp
        | V6 x =>
          rw [hmloc, hmrem] at hunsp hsok
          have hx0 : core.num.U128.from_be_bytes x = 0#u128 := by
            apply UScalar.eq_of_val_eq
            rw [CodecMeaning.u128_from_be_bytes, hunsp]; rfl
          obtain ⟨g, hg, -⟩ := group6_spec c.s6
          unfold source_ok at hsok
          simp only [lift, bind_ok, hg, hx0, decide_true, Bool.true_or, Bool.and_true,
            Result.ok.injEq, Bool.and_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at hsok
          have hc6 : c.s6 = 0#u128 := by
            by_contra hne
            have hg0 := hcfg.2.2 hne
            rw [hg, Result.ok.injEq] at hg0
            rcases hsok with h1 | h2
            · exact hne h1
            · rw [hg0] at h2; cases h2
          exact ⟨.noSourceAddress, hsrc, by simp [sendFactsOf, hfam_dst, hmrem, hc6]⟩
    | some a =>
      obtain ⟨hloca, hnotunsp⟩ := hsome a hsrc
      cases hmloc : m.local with
      | V4 x =>
        cases hmrem : m.remote with
        | V6 y =>
          refine ⟨.familyMismatch, a, by simp [Udp.Host.sendSource, hsrc], ?_⟩
          rw [← hloca, ← hdest, hmloc, hmrem]; rfl
        | V4 y =>
          rw [hmloc] at hnotunsp
          rw [hmloc, hmrem] at hsok
          simp only [is_unspecified, lift, bind_ok, Result.ok.injEq, decide_eq_false_iff_not] at hnotunsp
          obtain ⟨g, hg, -⟩ := group4_spec c.s4
          unfold source_ok at hsok
          simp only [lift, bind_ok, hg, Result.ok.injEq, Bool.and_eq_false_iff,
            bne_eq_false_iff_eq, Bool.not_eq_false', Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hsok
          refine ⟨.sourceNotLocal, a, hsrc, ?_⟩
          rintro (⟨hmem, -⟩ | ⟨hi, -⟩)
          · simp only [sendFactsOf, hostAddressesOf, List.mem_append] at hmem
            rcases hmem with h4 | h6
            · by_cases hc4 : c.s4 = 0#u32
              · simp [hc4] at h4
              · simp only [hc4, ↓reduceIte, List.mem_singleton] at h4
                rw [← hloca, hmloc] at h4
                have hx := toAddress_inj h4
                cases hx
                rw [from_to_u32] at hnotunsp hsok
                have hg0 := hcfg.2.1 hc4
                rw [hg, Result.ok.injEq] at hg0
                rcases hsok with (h1 | h2) | ⟨-, h3⟩
                · exact hc4 h1
                · simp [hg0] at h2
                · exact h3 rfl
            · by_cases hc6 : c.s6 = 0#u128
              · simp [hc6] at h6
              · simp only [hc6, ↓reduceIte, List.mem_singleton] at h6
                rw [← hloca, hmloc] at h6
                have := toAddress_inj h6; cases this
          · simp [sendFactsOf] at hi
      | V6 x =>
        cases hmrem : m.remote with
        | V4 y =>
          refine ⟨.familyMismatch, a, by simp [Udp.Host.sendSource, hsrc], ?_⟩
          rw [← hloca, ← hdest, hmloc, hmrem]; rfl
        | V6 y =>
          rw [hmloc] at hnotunsp
          rw [hmloc, hmrem] at hsok
          simp only [is_unspecified, lift, bind_ok, Result.ok.injEq, decide_eq_false_iff_not] at hnotunsp
          obtain ⟨g, hg, -⟩ := group6_spec c.s6
          unfold source_ok at hsok
          simp only [lift, bind_ok, hg, Result.ok.injEq, Bool.and_eq_false_iff,
            bne_eq_false_iff_eq, Bool.not_eq_false', Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hsok
          refine ⟨.sourceNotLocal, a, hsrc, ?_⟩
          rintro (⟨hmem, -⟩ | ⟨hi, -⟩)
          · simp only [sendFactsOf, hostAddressesOf, List.mem_append] at hmem
            rcases hmem with h4 | h6
            · by_cases hc4 : c.s4 = 0#u32
              · simp [hc4] at h4
              · simp only [hc4, ↓reduceIte, List.mem_singleton] at h4
                rw [← hloca, hmloc] at h4
                have := toAddress_inj h4; cases this
            · by_cases hc6 : c.s6 = 0#u128
              · simp [hc6] at h6
              · simp only [hc6, ↓reduceIte, List.mem_singleton] at h6
                rw [← hloca, hmloc] at h6
                have hx := toAddress_inj h6
                cases hx
                rw [from_to_u128] at hnotunsp hsok
                have hg0 := hcfg.2.2 hc6
                rw [hg, Result.ok.injEq] at hg0
                rcases hsok with (h1 | h2) | ⟨-, h3⟩
                · exact hc6 h1
                · simp [hg0] at h2
                · exact h3 rfl
          · simp [sendFactsOf] at hi
  · refine ⟨.doesNotFit, hnofit (sendFactsOf c req) req hfam_dst hdatalen hopt
      (by rw [← hsp]; scalar_tac) (by rw [← hdp]; scalar_tac) rfl ?_⟩
    simp only [sendFactsOf, hfam_dst, hz4, hz6]
    cases m.remote <;> rfl

/-- A chain of factual `rfc/udp` steps from `q` to `q'`. -/
inductive RunSteps (facts : Udp.Host.Facts) :
    Udp.Host.Run → List (Udp.Host.Ev Msg) → Udp.Host.Run → Prop
  | nil {q : Udp.Host.Run} : RunSteps facts q [] q
  | cons {q q1 q2 : Udp.Host.Run} {e : Udp.Host.Ev Msg} {es : List (Udp.Host.Ev Msg)} :
      e.Factual facts → Udp.Host.RunStep q e q1 → RunSteps facts q1 es q2 →
      RunSteps facts q (e :: es) q2

theorem runs_of_runSteps {facts : Udp.Host.Facts} {l es : List (Udp.Host.Ev Msg)}
    {q q' : Udp.Host.Run}
    (hr : Rfc.Runs (fun q : Udp.Host.Run => q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (hs : RunSteps facts q es q') :
    Rfc.Runs (fun q : Udp.Host.Run => q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ es) q' := by
  induction hs generalizing l with
  | nil => simpa using hr
  | @cons _ _ _ e es hf hstep _ ih =>
    rw [show l ++ (e :: es) = (l ++ [e]) ++ es by simp]
    exact ih (Rfc.Runs.snoc hr ⟨hf, hstep⟩)

/-- The state `prepare = ok (some hd, s1)` leaves behind for `emit` or `unsent`. -/
def Ready {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (s : Udp X M P R) (n : Usize) (hd : fictionet_core.layer.Header Rd) : Prop :=
  ∃ at' sock met pay m rest addrR,
    s.chosen = at' ∧ at'.val < n.val ∧ rowsI.row s.rows at' = ok (some sock) ∧
    View refM refP sock.tx (m :: rest) met pay ∧
    source_ok m.local m.remote s.source4 s.source6 = ok true ∧
    fits_family m.remote m.len s.size4_max s.size6_max = ok true ∧
    HEADER + m.len = ok hd.len ∧
    resolved m.local s.source4 s.source6 = ok addrR ∧
    send_of addrR m.remote m.entry hd.len = ok hd.requested ∧
    hd.least = 0#usize

/-- `Layer.prepare` drops every unsendable front datagram under `rfc/udp`'s
refusal rule, preserves `Sim`, leaves `sending = []` when it returns `none`,
and leaves `Ready` with `hd.len ≤ 65535` when it returns `some hd`. -/
theorem prepare_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} (hcfg : CfgOk c)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    {n : Usize} :
    ∀ (N : Nat) (s : Udp X M P R) (q : Udp.Host.Run) (ups : List Up'),
      total rowsI s.rows n.val = N →
      Sim refM refP rowsI c s q ups n →
      ∃ o s1 es q1,
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare_loop
          ⟨refM, mutM, refP, mutP, rowsI⟩ s = ok (o, s1) ∧
        RunSteps facts q es q1 ∧
        es.flatMap Udp.Host.Ev.below = [] ∧ es.flatMap Udp.Host.Ev.above = [] ∧
        es.flatMap Udp.Host.Ev.up = [] ∧ es.flatMap Udp.Host.Ev.down = [] ∧
        Sim refM refP rowsI c s1 q1 ups n ∧
        (o = none → q1.sending = []) ∧
        (∀ hd, o = some hd → hd.len.val ≤ 65535 ∧ Ready refM refP rowsI s1 n hd) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro s q ups hN hs
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) refM mutM refP mutP rowsI s.rows n a0.val
    hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]
      rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  have hns : Udp.next_sender ⟨refM, mutM, refP, mutP, rowsI⟩ s = ok r := by
    unfold Udp.next_sender
    simp only [hs.count, bind_ok]
    rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok, hr]
  rcases r with _ | at'
  · have hall0 : ∀ i sock, i.val < n.val → rowsI.row s.rows i = ok (some sock) →
        sock.tx.len = 0#usize := by
      intro i sock hi hsi
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm sock hsi
    have hqnil : q.sending = [] := by
      obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
      have hflat : (List.range n.val).flatMap g = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro j hj
        rw [List.mem_range] at hj
        have hjb : j < 2 ^ UScalarTy.Usize.numBits := by
          have := n.hBounds; scalar_tac
        let ji : Usize := UScalar.ofNatCore j hjb
        have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
        obtain ⟨o, ho⟩ := hrow ji
        rcases o with _ | sock
        · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
        · have htx0 := hall0 ji sock (by omega) ho
          obtain ⟨es, met, pay, hv, hfa⟩ := (hg ji sock (by omega) ho).tx
          have hes0 : es = [] := List.eq_nil_of_length_eq_zero (by have := hv.len; rw [htx0] at this; simpa using this.symm)
          subst hes0
          rw [List.forall₂_nil_left_iff] at hfa
          rwa [hjv] at hfa
      rw [hflat] at hperm
      exact (List.perm_nil.1 hperm.symm)
    refine ⟨none, { s with chosen := core.num.Usize.MAX }, [], q, ?_, .nil, rfl, rfl, rfl, rfl,
      ⟨hs.config, hs.count, hs.ports, hs.nodup, hs.apart, hs.heldPorts, hs.rows, hs.far⟩,
      fun _ => hqnil, fun _ h => by cases h⟩
    rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare_loop]
    simp [hns]
  · obtain ⟨hatn, sock, hsock, hne⟩ := hm
    obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    obtain ⟨es, met, pay, hv, hfa⟩ := (hg at' sock hatn hsock).tx
    cases es with
    | nil =>
      exfalso; apply hne; apply UScalar.eq_of_val_eq; simpa using hv.len
    | cons m rest =>
      have hfr := front_view refM mutM refP mutP hv
      have hfirst : Udp.first ⟨refM, mutM, refP, mutP, rowsI⟩ s at' = ok (some m) := by
        unfold Udp.first; simp [hsock, hfr]
      obtain ⟨b, hb, hbv⟩ := sendable_spec refM mutM refP mutP rowsI s m
      cases b
      · obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s.rows at'
        rw [hsock, Result.ok.injEq] at hr'; subst hr'
        obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
        have href := refuse_spec refM mutM refP mutP rowsI s at' sock back hrm q' hpop
        obtain ⟨req, pre, post, hsendOf, hsplit, hsim'⟩ :=
          sim_tx_pop refM refP rowsI hRows hs hatn hsock hrm hv hv' s.turn s.chosen
        have hfit : m.offset.val + m.len.val ≤ pay.length :=
          UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
        obtain ⟨reason, hreason⟩ :=
          send_unsendable_refusal refM mutM refP mutP rowsI hcfg hs.config hsendOf hfit hb
        have hql : q'.len.val + 1 = sock.tx.len.val := by
          have := hv.len; have := hv'.len; simp at *; omega
        have hdrop := total_drop rowsI hRows.1 s.rows at' sock back hrm { sock with tx := q' }
          hql n.val hatn
        set s' : Udp X M P R := { s with rows := back (some { sock with tx := q' }) } with hs'def
        have hlt : total rowsI s'.rows n.val < N := by
          show total rowsI (back (some { sock with tx := q' })) n.val < N; omega
        obtain ⟨o, s1, es1, q1, hloop, hsteps, hb1, ha1, hu1, hd1, hsim1, hnone1, hsome1⟩ :=
          ih _ hlt s' { q with sending := pre ++ post } ups rfl hsim'
        refine ⟨o, s1, .send (sendFactsOf c req) req (.refused reason) :: es1, q1, ?_,
          RunSteps.cons (q1 := { q with sending := pre ++ post })
            (by show sendFactsOf c req = facts.sendFacts req; rw [hsendFacts])
            ⟨⟨pre, post, hsplit, rfl⟩, ⟨hreason, rfl⟩⟩ hsteps,
          by simpa [Udp.Host.Ev.below] using hb1, by simpa [Udp.Host.Ev.above] using ha1,
          by simpa [Udp.Host.Ev.up] using hu1, by simpa [Udp.Host.Ev.down] using hd1,
          hsim1, hnone1, hsome1⟩
        rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare_loop]
        simp only [hns, bind_ok, hfirst, hb, Bool.false_eq_true, ↓reduceIte, href]
        exact hloop
      · obtain ⟨hsok, hfam⟩ := hbv.1 rfl
        have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
          obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
          rw [hfam, Result.ok.injEq] at hb2
          exact hb2v hb2.symm
        obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
          simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
        obtain ⟨addrR, haddrR⟩ := resolved_spec m.local s.source4 s.source6
        obtain ⟨l, hl⟩ : ∃ l, fictionet_interface_datagrams.length i = ok l := by
          unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
        obtain ⟨rq, hrq⟩ : ∃ rq, send_of addrR m.remote m.entry i = ok rq := by
          unfold send_of; split <;> simp [hl]
        have hile : i.val ≤ 65535 := by
          have := UdpLayerSend.header_val
          simp only [Udp.maxLength] at hsmall; omega
        refine ⟨some ⟨i, rq, 0#usize⟩, { s with chosen := at' }, [], q, ?_, .nil,
          rfl, rfl, rfl, rfl,
          ⟨hs.config, hs.count, hs.ports, hs.nodup, hs.apart, hs.heldPorts, hs.rows, hs.far⟩,
          (fun h => by cases h), fun hd hhd => ?_⟩
        · rw [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare_loop]
          simp [hns, hfirst, hb, hi, haddrR, hrq]
        · rw [Option.some.injEq] at hhd; subst hhd
          exact ⟨hile, at', sock, met, pay, m, rest, addrR, rfl, hatn, hsock, hv, hsok, hfam, hi,
            haddrR, hrq, rfl⟩

/-- `fictionet_interface_datagrams.length` preserves any length up to 65535. -/
theorem datagrams_length_val {len : Usize} {l : U32} (h : len.val ≤ 65535)
    (hl : fictionet_interface_datagrams.length len = ok l) : l.val = len.val := by
  unfold fictionet_interface_datagrams.length at hl
  simp only [lift, bind_ok] at hl
  have hmax : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [U32.cast_Usize_val_eq]; rfl
  have hng : ¬ (len > UScalar.cast .Usize core.num.U32.MAX) := by
    show ¬ (UScalar.cast .Usize core.num.U32.MAX).val < len.val; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hng), Result.ok.injEq] at hl
  rw [← hl]
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

/-- A sendable entry, given any valid computed-checksum UDP encoding of its
datagram, satisfies `rfc/udp`'s `SendAllowed` and matches `downRel` both for
`.unit` (`emit`) and `.request` (`unsent`). -/
theorem sendable_ipSend {c : Cfg} {pay : List U8} {m : Meta} {req : Udp.Host.SendRequest}
    {addrR : fictionet_core.addresses.Address} {hdLen : Usize} {rq : Rd}
    (hsok : source_ok m.local m.remote c.s4 c.s6 = ok true)
    (hfam : fits_family m.remote m.len c.z4 c.z6 = ok true)
    (hres : resolved m.local c.s4 c.s6 = ok addrR)
    (hadd : HEADER + m.len = ok hdLen)
    (hrq : send_of addrR m.remote m.entry hdLen = ok rq)
    (hsend : SendOf pay m req) (hfit : m.offset.val + m.len.val ≤ pay.length) :
    ∃ (A : Udp.IpAddrs) (sp : U16),
      SameIp addrR m.remote A ∧ sp.val = req.srcPort ∧
      hdLen.val = 8 + req.data.length ∧
      Udp.Host.SendFits (sendFactsOf c req) req ∧
      ∀ outBytes : Udp.Bytes,
        outBytes = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
          (Udp.transmittedChecksum (Udp.computedChecksum A
            (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) →
        ∃ o : Udp.Host.IpSend,
          Udp.Host.SendAllowed (sendFactsOf c req) req (.sent o none) ∧
          downRel (.request rq) (.send o) ∧
          (∀ raw : List U8, octs raw = outBytes → downRel (.unit rq raw) (.send o)) := by
  obtain ⟨⟨sp, tos, hl, hent, hsp, htos, hhl⟩, hdest, hdp, hdata, hopt, -, hsome⟩ := hsend
  have hdatalen : req.data.length = m.len.val := by
    rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len c.z4 c.z6
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdLen_val : hdLen.val = 8 + m.len.val := by
    obtain ⟨i', hi', hiv'⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
      simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
    rw [hadd, Result.ok.injEq] at hi'; subst hi'; rw [hiv', hHv]
  have hdLe : hdLen.val ≤ 65535 := by simp only [Udp.maxLength] at hsmall; omega
  obtain ⟨l, hl_ok⟩ : ∃ l, fictionet_interface_datagrams.length hdLen = ok l := by
    unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
  have hl_val : l.val = hdLen.val := datagrams_length_val hdLe hl_ok
  rw [hent] at hrq; simp [send_of, hl_ok] at hrq; subst hrq
  obtain ⟨⟨A, hA⟩, hnum, hgrp⟩ := source_facts m.local m.remote c.s4 c.s6 hsok addrR hres
  have hsrcOk : Udp.Host.SourceOk (sendFactsOf c req) (toAddress addrR) := by
    left
    refine ⟨?_, hgrp⟩
    simp only [sendFactsOf, hostAddressesOf, List.mem_append]
    cases addrR with
    | V4 u =>
      obtain ⟨hu, hs40⟩ := hnum
      left; simp only [hs40, ↓reduceIte, List.mem_singleton]
      rw [← hu, to_from_u32]
    | V6 u =>
      obtain ⟨hu, hs60⟩ := hnum
      right; simp only [hs60, ↓reduceIte, List.mem_singleton]
      rw [← hu, to_from_u128]
  have hnamed : ∀ a, req.source = some a → toAddress addrR = a := by
    intro a ha
    obtain ⟨hloca, hnotunsp⟩ := hsome a ha
    have heq : addrR = m.local := by
      cases hml : m.local with
      | V4 x =>
        rw [hml] at hres hnotunsp
        simp only [is_unspecified, lift, bind_ok, Result.ok.injEq, decide_eq_false_iff_not] at hnotunsp
        unfold resolved at hres
        simp only [lift, bind_ok, hnotunsp, ↓reduceIte, Result.ok.injEq] at hres
        exact hres.symm
      | V6 x =>
        rw [hml] at hres hnotunsp
        simp only [is_unspecified, lift, bind_ok, Result.ok.injEq, decide_eq_false_iff_not] at hnotunsp
        unfold resolved at hres
        simp only [lift, bind_ok, hnotunsp, ↓reduceIte, Result.ok.injEq] at hres
        exact hres.symm
    rw [heq]; exact hloca
  have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hdest]; cases m.remote <;> rfl
  have hsfits : Udp.Host.SendFits (sendFactsOf c req) req := by
    have hmms : (sendFactsOf c req).mmsS = (match m.remote with | .V4 _ => c.z4.val | .V6 _ => c.z6.val) := by
      simp only [sendFactsOf, hfam_dst]; cases m.remote <;> rfl
    revert hfam_dst hmms hfam
    cases m.remote with
    | V4 a =>
      intro hfam hfam_dst hmms
      obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V4 a) m.len c.z4 c.z6
        (sendFactsOf c req) req hfam_dst hdatalen hopt (by rw [← hsp]; scalar_tac)
        (by rw [← hdp]; scalar_tac) rfl hmms
      rw [hfam, Result.ok.injEq] at hb3
      exact hb3v.1 hb3.symm
    | V6 a =>
      intro hfam hfam_dst hmms
      obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V6 a) m.len c.z4 c.z6
        (sendFactsOf c req) req hfam_dst hdatalen hopt (by rw [← hsp]; scalar_tac)
        (by rw [← hdp]; scalar_tac) rfl hmms
      rw [hfam, Result.ok.injEq] at hb3
      exact hb3v.1 hb3.symm
  have hipA : Udp.Host.ipAddrs (toAddress addrR) req.destination = some A := by
    rw [← hdest]
    match addrR, m.remote, A, hA with
    | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
    | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
  have hhl_map : req.ttl.map UInt8.toNat = hl.map (·.val) := by
    rw [← hhl]; cases hl <;> rfl
  refine ⟨A, sp, hA, hsp, by omega, hsfits, fun outBytes hout => ?_⟩
  set o : Udp.Host.IpSend :=
    { ipv6 := !req.destination.isV4
      source := (toAddress addrR).octets
      destination := req.destination.octets
      protocol := Udp.protocolNumber.toNat
      tos := Udp.Host.sendTos req.tos
      hopLimit := req.ttl.map UInt8.toNat
      dontFragment := false
      options := []
      payload := outBytes } with hodef
  have hout_len : outBytes.length = hdLen.val := by
    rw [hout, Udp.layout_eq, List.length_append, Udp.length_headerBytes]
    simp only [Udp.headerLen]; omega
  have hchkAddrs : (Udp.Host.sendCtx (sendFactsOf c req) req A).checksumAddrs = A := by
    cases A <;> rfl
  have hproto : Udp.protocolNumber.toNat = PROTOCOL.val := by simp only [PROTOCOL]; rfl
  have hipv6 : (!req.destination.isV4) = (match m.remote with | .V4 _ => false | .V6 _ => true) := by
    rw [hfam_dst]; cases m.remote <;> rfl
  refine ⟨o, ?_, ?_, ?_⟩
  · refine ⟨toAddress addrR, ⟨rfl, rfl, rfl⟩, rfl, hopt.symm, rfl, rfl, hnamed, hsrcOk, rfl,
      hsfits, A, hipA, hsfits.1.1, hsfits.1.2.1, hsfits.1.2.2, _, hout, Or.inl (by rw [hchkAddrs])⟩
  · refine ⟨hipv6, toAddress_octets' addrR, by simp only [o]; rw [← hdest, toAddress_octets'],
      hproto, htos.symm, hhl_map, rfl, rfl, by show l.val = outBytes.length; omega⟩
  · intro raw hraw
    refine ⟨hipv6, toAddress_octets' addrR, by simp only [o]; rw [← hdest, toAddress_octets'],
      hproto, htos.symm, hhl_map, rfl, rfl, hraw.symm,
      by show l.val = raw.length; rw [← octs_length, hraw]; omega⟩

/-- `Layer.emit` writes the prepared datagram, pops its entry, logs one
`rfc/udp` `.send` event, and preserves `Sim`. -/
theorem emit_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s1 : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim refM refP rowsI c s1 q ups n) (hready : Ready refM refP rowsI s1 n hd)
    (now : U64) (out : Slice U8) (hout : out.length = hd.len.val)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 out' ev q2,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
        ⟨refM, mutM, refP, mutP, rowsI⟩ s1 now out = ok (s2, out') ∧
      out'.length = hd.len.val ∧
      ev.Factual facts ∧ Udp.Host.RunStep (Message := Msg) q ev q2 ∧
      ev.below = [] ∧ ev.above = [] ∧ ev.up = [] ∧
      List.Forall₂ downRel [.unit hd.requested out'.val] ev.down ∧
      Sim refM refP rowsI c s2 q2 ups n := by
  obtain ⟨at', sock, met, pay, m, rest, addrR, hch, hatn, hsock, hv, hsok, hfam, hadd, hres, hrq, -⟩ :=
    hready
  obtain ⟨hs4, hs6, hz4, hz6⟩ := hs.config
  obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s1.rows at'
  rw [hsock, Result.ok.injEq] at hr'; subst hr'
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
  obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
    have := n.hBounds; scalar_tac))
  obtain ⟨req, pre, post, hsendOf, hsplit, hsim2⟩ :=
    sim_tx_pop refM refP rowsI hRows hs hatn hsock hrm hv hv' t1 core.num.Usize.MAX
  have hfit : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  rw [hs4, hs6] at hsok hres
  rw [hz4, hz6] at hfam
  obtain ⟨A, sp, hA, hsp, hdlen_eq, -, hmk⟩ :=
    sendable_ipSend hsok hfam hres hadd hrq hsendOf hfit
  obtain ⟨⟨sp', tos, hl, hent, hsp', -, -⟩, -, hdp, hdata, -⟩ := hsendOf
  have hsp_eq : sp' = sp := UScalar.eq_of_val_eq (by omega)
  rcases hsp_eq with rfl
  have hne : sock.tx.len ≠ 0#usize := by intro h; have := hv.len; rw [h] at this; simp at this
  have hst' : sock.tx.start.val < met.length := hv.start
  have hfr := front_view refM mutM refP mutP hv
  have h0 := hv.slots 0 (by simp)
  rw [Nat.add_zero, Nat.mod_eq_of_lt hst', List.getElem?_eq_getElem hst', Option.some.injEq] at h0
  have hmeq : met.val[sock.tx.start.val]'hst' = m := h0
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
    have hfit' : m.offset.val + m.len.val ≤ pay.val.length := hfit
    simp only [List.length_take, List.length_drop]; omega
  have hdlen_m : hd.len.val = 8 + m.len.val := by
    rw [hdlen_eq, ← hdata, octs_length, octetsOf]; exact congrArg (8 + ·) hdatalen
  have hout' : out.length = 8 + m.len.val := by rw [hout, hdlen_m]
  obtain ⟨⟨s1', imb⟩, hs1', hs1'v, hs1'l, himb⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      ({ start := HEADER } : core.ops.range.RangeFrom Usize) out
      (by show HEADER.val ≤ out.length; rw [hHv]; omega))
  obtain ⟨d, hd_ok, hdv⟩ := front_data_spec refM mutM refP mutP sock.tx met pay hv.hmeta hv.hpay
    hne hst' (by rw [hmeq]; exact hfit) (by rw [hmeq]; simp [Meta.options, hent])
  rw [hmeq] at hdv
  have hdl : d.length = m.len.val := by show d.val.length = _; rw [hdv]; exact hdatalen
  obtain ⟨s3, hs3, hs3e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s1' d (by rw [hs1'l, hdl]; show out.length - HEADER.val = _; rw [hHv]; omega))
  rw [hs3e] at hs3
  have hAc : SameIp addrR m.remote ({ addrs := A } : Udp.SendCtx).checksumAddrs := by
    rw [checksumAddrs_eq]; exact hA
  obtain ⟨x, hx, hsame⟩ := udp_addresses_spec addrR m.remote _ hAc
  obtain ⟨w, out2, hw, hwiff, hwenc, -⟩ := UdpDatagram.write_rfc x { addrs := A } hsame sp'
    m.port .Computed (fun h => by cases h) (imb d)
  have hout1 : (imb d).val = out.val.take 8 ++ d.val := by
    rw [himb]; simp only [List.setSlice!]
    have hl' : out.val.length = 8 + d.val.length := by
      rw [show d.val.length = d.length from rfl, hdl]; exact hout'
    rw [hHv]; simp [hl']
  have hdrop : (imb d).val.drop Udp.headerLen = d.val := by
    rw [hout1]
    have : (out.val.take 8).length = 8 := by
      simp only [List.length_take]; have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
      omega
    exact List.drop_left' this
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len c.z4 c.z6
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  have hwt : w = true := by
    rw [hwiff, hdrop]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Udp.headerLen ≤ (imb d).val.length
      rw [hout1]; simp only [List.length_append, List.length_take, Udp.headerLen]
      have : 8 ≤ out.val.length := by show 8 ≤ out.length; omega
      omega
    · have := sp'.hBounds; simp only [UScalar.max, UScalarTy.numBits] at this; omega
    · have := m.port.hBounds; simp only [UScalar.max, UScalarTy.numBits] at this; omega
    · rw [octs_length]; show Udp.headerLen + d.length ≤ _
      rw [hdl]; simp only [Udp.headerLen] at hsmall ⊢; omega
  have henc := hwenc hwt
  rw [hdrop, hdv] at henc
  have hout2_eq : octs out2.val = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) := by
    obtain ⟨y, hy, hyc⟩ := henc.2.2.2
    have hdgram : (⟨sp'.val, m.port.val, octs ((pay.val.drop m.offset.val).take m.len.val)⟩ :
        Udp.Datagram) = ⟨req.srcPort, req.dstPort, req.data⟩ := by
      rw [hsp', hdp]; exact congrArg (Udp.Datagram.mk _ _) hdata
    rw [hy, hdgram]
    rw [checksumAddrs_eq, hdgram] at hyc
    rcases hyc with hyc | ⟨-, -, hmo⟩
    · rw [hyc]
    · exfalso; rcases hmo with ⟨-, h⟩ | ⟨-, h, -⟩
      · cases h
      · exact no_tunnel _ h
  obtain ⟨ipO, hallow, -, hdown⟩ := hmk (octs out2.val) hout2_eq
  set s2 : Udp X M P R :=
    { s1 with rows := back (some { sock with tx := q' }), turn := t1, chosen := core.num.Usize.MAX }
  have hemit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
      ⟨refM, mutM, refP, mutP, rowsI⟩ s1 now out = ok (s2, out2) := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
    have hlenout : Slice.len out = hd.len := UScalar.eq_of_val_eq (by rw [slice_len_val, hout])
    rw [← hs4, ← hs6] at hres
    rw [hch]
    simp [s2, hrm, hfr, hadd, hlenout, hs1', hd_ok, hs3, hent, hres, hx, hw, hpop, ht1]
  have hout2_len : out2.length = hd.len.val := by
    show out2.val.length = _
    rw [← octs_length, hout2_eq, Udp.layout_eq, List.length_append, Udp.length_headerBytes, hdlen_eq]
    rfl
  exact ⟨_, out2, .send (sendFactsOf c req) req (.sent ipO none), { q with sending := pre ++ post },
    hemit, hout2_len, by show sendFactsOf c req = facts.sendFacts req; rw [hsendFacts],
    ⟨⟨pre, post, hsplit, rfl⟩, ⟨hallow, rfl⟩⟩, rfl, rfl, rfl,
    .cons (hdown out2.val rfl) .nil, hsim2⟩

/-- `Layer.unsent` drops the prepared datagram, logs `.send` (handing the SEND
request down) followed by `.sendError` (taking IP's SEND error), and preserves
`Sim`. -/
theorem unsent_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s1 : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} {hd : fictionet_core.layer.Header Rd}
    (hs : Sim refM refP rowsI c s1 q ups n) (hready : Ready refM refP rowsI s1 n hd)
    (now : U64) (f : Nr)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ s2 es q2,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
        ⟨refM, mutM, refP, mutP, rowsI⟩ s1 now f = ok s2 ∧
      RunSteps facts q es q2 ∧
      es.flatMap Udp.Host.Ev.below = [belowOf (.never f)] ∧
      es.flatMap Udp.Host.Ev.above = [] ∧
      es.flatMap Udp.Host.Ev.up = [] ∧
      List.Forall₂ downRel [.request hd.requested] (es.flatMap Udp.Host.Ev.down) ∧
      Sim refM refP rowsI c s2 q2 ups n := by
  obtain ⟨at', sock, met, pay, m, rest, addrR, hch, hatn, hsock, hv, hsok, hfam, hadd, hres, hrq, -⟩ :=
    hready
  obtain ⟨hs4, hs6, hz4, hz6⟩ := hs.config
  obtain ⟨o', back, hr', hrm⟩ := hRows.1.1 s1.rows at'
  rw [hsock, Result.ok.injEq] at hr'; subst hr'
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP hv
  obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
    have := n.hBounds; scalar_tac))
  obtain ⟨req, pre, post, hsendOf, hsplit, hsim2⟩ :=
    sim_tx_pop refM refP rowsI hRows hs hatn hsock hrm hv hv' t1 core.num.Usize.MAX
  have hfit : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  rw [hs4, hs6] at hsok hres
  rw [hz4, hz6] at hfam
  obtain ⟨A, sp, -, -, -, -, hmk⟩ := sendable_ipSend hsok hfam hres hadd hrq hsendOf hfit
  set outBytes : Udp.Bytes := Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
    (Udp.transmittedChecksum (Udp.computedChecksum A
      (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) with houtBytes
  obtain ⟨ipO, hallow, hdown, -⟩ := hmk outBytes rfl
  set s2 : Udp X M P R :=
    { s1 with rows := back (some { sock with tx := q' }), turn := t1, chosen := core.num.Usize.MAX }
  have href := refuse_spec refM mutM refP mutP rowsI
    ({ s1 with chosen := core.num.Usize.MAX } : Udp X M P R) at' sock back hrm q' hpop
  have hunsent : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      ⟨refM, mutM, refP, mutP, rowsI⟩ s1 now f = ok s2 := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
    rw [hch]
    simp [s2, href, ht1]
  refine ⟨_, [.send (sendFactsOf c req) req (.sent ipO none),
      .step .sendError (.sendError .dropped)], { q with sending := pre ++ post },
    hunsent,
    RunSteps.cons (q1 := { q with sending := pre ++ post })
      (by show sendFactsOf c req = facts.sendFacts req; rw [hsendFacts])
      ⟨⟨pre, post, hsplit, rfl⟩, ⟨hallow, rfl⟩⟩
      (RunSteps.cons (q1 := { q with sending := pre ++ post }) trivial ⟨trivial, rfl, rfl⟩ .nil),
    rfl, rfl, rfl, .cons hdown .nil, hsim2⟩

/-- `Layer.wake` always returns in any `Sim` state. -/
theorem wake_sim {X M P R : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI c s q ups n) :
    ∃ w : U64,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        ⟨refM, mutM, refP, mutP, rowsI⟩ s = ok w := by
  have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
  set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
  obtain ⟨r, hr, -⟩ := next_sender_loop_spec (X := X) refM mutM refP mutP rowsI s.rows n a0.val
    hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]
      rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  have hns : Udp.next_sender ⟨refM, mutM, refP, mutP, rowsI⟩ s = ok r := by
    unfold Udp.next_sender
    simp only [hs.count, bind_ok]
    rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok, hr]
  cases r with
  | none => exact ⟨core.num.U64.MAX, by
      unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake; simp [hns]⟩
  | some _ => exact ⟨0#u64, by
      unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake; simp [hns]⟩

/-- Every send request has some outcome allowed by `rfc/udp` under a valid
configuration `CfgOk c`. -/
theorem send_outcome_exists {c : Cfg} (hcfg : CfgOk c) (req : Udp.Host.SendRequest) :
    ∃ r, Udp.Host.SendAllowed (sendFactsOf c req) req r := by
  by_cases hfits : Udp.Host.SendFits (sendFactsOf c req) req
  · have mkSent : ∀ (src : Udp.Host.Address) (A : Udp.IpAddrs),
        Udp.Host.ipAddrs src req.destination = some A →
        (∀ a, req.source = some a → src = a) →
        Udp.Host.SourceOk (sendFactsOf c req) src →
        ∃ r, Udp.Host.SendAllowed (sendFactsOf c req) req r := by
      intro src A hA hnamed hok
      set pay : Udp.Bytes := Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
        (Udp.transmittedChecksum (Udp.computedChecksum A
          (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0)))
      set o : Udp.Host.IpSend :=
        { ipv6 := !req.destination.isV4
          source := src.octets
          destination := req.destination.octets
          protocol := Udp.protocolNumber.toNat
          tos := Udp.Host.sendTos req.tos
          hopLimit := req.ttl.map UInt8.toNat
          dontFragment := false
          options := req.options
          payload := pay }
      have hchk : (Udp.Host.sendCtx (sendFactsOf c req) req A).checksumAddrs = A := by
        cases A <;> rfl
      exact ⟨.sent o none, src, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, hnamed, hok, rfl, hfits,
        A, hA, hfits.1.1, hfits.1.2.1, hfits.1.2.2, _, rfl, Or.inl (by rw [hchk])⟩
    cases hsrc : req.source with
    | none =>
      cases hd : req.destination with
      | v4 d hd4 =>
        by_cases hc4 : c.s4 = 0#u32
        · exact ⟨.refused .noSourceAddress, hsrc, by simp [sendFactsOf, hd, Udp.Host.Address.isV4, hc4]⟩
        · let src := toAddress (.V4 (core.num.U32.to_be_bytes c.s4))
          have hmem : src ∈ hostAddressesOf c := by simp [hostAddressesOf, src, hc4]
          have hng := hostAddr4_not_group (hcfg.2.1 hc4)
          exact mkSent src (.v4 src.octets d (by simp [src, toAddress, Udp.Host.Address.octets]) hd4)
            (by simp [Udp.Host.ipAddrs, hd, src, toAddress, Udp.Host.Address.octets])
            (fun _ h => by rw [hsrc] at h; cases h) (Or.inl ⟨hmem, hng⟩)
      | v6 d hd6 =>
        by_cases hc6 : c.s6 = 0#u128
        · exact ⟨.refused .noSourceAddress, hsrc, by simp [sendFactsOf, hd, Udp.Host.Address.isV4, hc6]⟩
        · let src := toAddress (.V6 (core.num.U128.to_be_bytes c.s6))
          have hmem : src ∈ hostAddressesOf c := by simp [hostAddressesOf, src, hc6]
          have hng := hostAddr6_not_group (hcfg.2.2 hc6)
          exact mkSent src (.v6 src.octets d (by simp [src, toAddress, Udp.Host.Address.octets]) hd6)
            (by simp [Udp.Host.ipAddrs, hd, src, toAddress, Udp.Host.Address.octets])
            (fun _ h => by rw [hsrc] at h; cases h) (Or.inl ⟨hmem, hng⟩)
    | some a =>
      by_cases hfam : a.sameFamily req.destination = true
      · by_cases hok : Udp.Host.SourceOk (sendFactsOf c req) a
        · cases a with
          | v4 s hs4 => cases hd : req.destination with
            | v4 d hd4 =>
              exact mkSent (.v4 s hs4) (.v4 s d hs4 hd4) (by simp [Udp.Host.ipAddrs, hd])
                (fun _ h => by rw [hsrc, Option.some.injEq] at h; exact h) hok
            | v6 _ _ => simp [Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hd] at hfam
          | v6 s hs6 => cases hd : req.destination with
            | v4 _ _ => simp [Udp.Host.Address.sameFamily, Udp.Host.Address.isV4, hd] at hfam
            | v6 d hd6 =>
              exact mkSent (.v6 s hs6) (.v6 s d hs6 hd6) (by simp [Udp.Host.ipAddrs, hd])
                (fun _ h => by rw [hsrc, Option.some.injEq] at h; exact h) hok
        · exact ⟨.refused .sourceNotLocal, a, hsrc, hok⟩
      · refine ⟨.refused .familyMismatch, a, by simp [Udp.Host.sendSource, hsrc], ?_⟩
        cases h : a.sameFamily req.destination <;> simp_all
  · exact ⟨.refused .doesNotFit, hfits⟩

/-- Every reachable log in `Udp.Host.form Msg facts` (under a valid
configuration `CfgOk c`) is `Recoverable` from any time `t`: every held send
can be drained by UDP's own untimed `.send` events. -/
theorem recoverable_udp {c : Cfg} (hcfg : CfgOk c) (facts : Udp.Host.Facts)
    (hsendFacts : facts.sendFacts = sendFactsOf c)
    {l : List (Udp.Host.Ev Msg)} {q : Udp.Host.Run}
    (hrun : Rfc.Runs (fun q : Udp.Host.Run => q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (t : Nat) :
    (Udp.Host.form Msg facts).Recoverable l t := by
  have hdrain : ∀ (ss : List Udp.Host.SendRequest) (l : List (Udp.Host.Ev Msg)) (q : Udp.Host.Run),
      q.sending = ss →
      Rfc.Runs (fun q : Udp.Host.Run => q = { host := { ports := [] } })
        (fun q e q' => e.Factual facts ∧ Udp.Host.RunStep (Message := Msg) q e q') l q →
      (Udp.Host.form Msg facts).Recoverable l t := by
    intro ss
    induction ss with
    | nil =>
      intro l q hq hr
      exact ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), q, by simpa using hr, hq⟩
    | cons req rest ih =>
      intro l q hq hr
      obtain ⟨r, hr_ok⟩ := send_outcome_exists hcfg req
      set e : Udp.Host.Ev Msg := .send (sendFactsOf c req) req r
      have hf : e.Factual facts := by show sendFactsOf c req = facts.sendFacts req; rw [hsendFacts]
      have hstep : Udp.Host.RunStep (Message := Msg) q e { q with sending := rest } :=
        ⟨⟨[], rest, hq, rfl⟩, ⟨hr_ok, rfl⟩⟩
      obtain ⟨ext, hown, hfrom, hfin⟩ :=
        ih (l ++ [e]) { q with sending := rest } rfl (Rfc.Runs.snoc hr ⟨hf, hstep⟩)
      refine ⟨e :: ext, ?_, ?_, by simpa [List.append_assoc] using hfin⟩
      · intro e' he'
        rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨rfl, rfl⟩
        · exact hown e' he'
      · intro e' he' t' ht'
        rcases List.mem_cons.1 he' with rfl | he'
        · cases ht'
        · exact hfrom e' he' t' ht'
  exact hdrain q.sending l q rfl hrun

end UdpLayerSim
