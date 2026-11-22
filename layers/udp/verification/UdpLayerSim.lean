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
room) is `rfc/udp`'s `take` event and keeps `Sim`. -/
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
      Udp.Host.RunStep (Message := Msg) q (.take (sendOf req))
        { q with sending := q.sending ++ [sendOf req] } ∧
      answerUp (x, out) (.taken (sendOf req)) ∧
      Sim refM refP rowsI c s' { q with sending := q.sending ++ [sendOf req] }
        (ups ++ [.answer (x, out)]) n := by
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
  have hsend : Udp.send (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s req =
      ok (.Sent o req.source, { s with rows := t' }) := by
    unfold Udp.send
    have hunsp : req.source = none → unspecified req.destination = ok loc := fun h => by
      cases hd' : req.destination <;> simp [hlocdef, h, hd', unspecified]
    have hloc1 : ∀ a, req.source = some a → a = loc := fun a h => by simp [hlocdef, h]
    have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
    have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
    cases hs' : req.source with
    | none =>
      cases ht' : req.tos with
      | none => simp [hunsp hs', htos0 ht', hs.count, hloop, hodef]
      | some t => simp [hunsp hs', htos1 t ht', hs.count, hloop, hodef]
    | some a =>
      cases ht' : req.tos with
      | none => simp [hloc1 a hs', htos0 ht', hs.count, hloop, hodef]
      | some t => simp [hloc1 a hs', htos1 t ht', hs.count, hloop, hodef]
  have hcall : Udp.call (⟨refM, mutM, refP, mutP, rowsI⟩ : memory.Memory X M P R) s now
      (.Send req) out = ok (some (.Sent (.Sent o req.source)), { s with rows := t' }, out) := by
    simp [Udp.call, hsend]
  have hup : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Sent o req.source)), out)]) i =
      handlePort ups i := fun i => by rw [handlePort_append]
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
        simp [hlocdef, hs, hsome]
  refine ⟨_, _, hcall, ⟨rfl, rfl⟩, ⟨sendOf req, rfl, rfl, ?_, ?_⟩, ?_⟩
  · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
  · cases h : req.ttl <;> simp [hodef, h, sendOf]
  · refine ⟨hs.config, by rw [show ({ s with rows := t' } : Udp X M P R).rows = t' from rfl, hcnt'],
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

end UdpLayerSim
